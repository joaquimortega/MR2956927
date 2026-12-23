/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import Lean

/-!
Which definitions of the project and of its libraries do the statements of some theorems need?

`lake env lean --run ChallengeDeps.lean ROOT PREFIX,PREFIX,… THEOREM…` loads the module `ROOT` and
follows the statements of the theorems through the types and values of the definitions that live in
modules with one of the prefixes, and through the proofs that these definitions contain. It prints, separated by tabs:

* `need KIND NAME MODULE FIRST LAST`: a declaration that is needed, with its lines;
* `decl NAME MODULE FIRST LAST`: every declaration of the modules that appear above;
* `order MODULE`: these modules, in the order of the imports.

`lake env lean --run ChallengeDeps.lean --where ROOT THEOREM…` prints the lines of the theorems
(`where NAME MODULE FIRST LAST`), and `decl` and `order` for their modules.

`make_challenge.py` uses this output.
-/

open Lean

/-- The declaration with a position in the source from which `n` was generated. -/
partial def sourceOf (n : Name) : CoreM (Option (Name × DeclarationRanges)) := do
  if let some r ← findDeclarationRanges? n then return some (n, r)
  if n.isAtomic || n.isAnonymous then return none
  sourceOf (privateToUserName n).getPrefix

/-- The constants in the type and the value of `c`. The proofs count: a definition can contain one, for
instance the closure properties of a submodule, and the lemmas used there are then needed too. -/
def usedBy (c : ConstantInfo) : Array Name :=
  let v := match c with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]
  c.type.getUsedConstants ++ v

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .defnInfo _ => "def" | _ => "other"

unsafe def main (args : List String) : IO UInt32 := do
  let (locate, args) := if args.head? == some "--where" then (true, args.tail) else (false, args)
  let root :: rest := args | throw <| IO.userError "usage: [--where] ROOT [PREFIXES] THEOREM…"
  let (prefixes, thms) := if locate then ([], rest) else
    (((rest.headD "").splitOn ",").map String.toName, rest.tail)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := root.toName, importAll := true }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "", fileMap := default }
  let go : CoreM Unit := do
    let env ← getEnv
    let mine (n : Name) : Option Name := do
      let i ← env.getModuleIdxFor? n
      let m := env.header.moduleNames[i.toNat]!
      if prefixes.any (·.isPrefixOf m) then some m else none
    let mut todo : Array Name := #[]
    let mut seen : NameSet := {}
    let mut needed : NameSet := {}
    let mut mods : NameSet := {}
    for t in thms do
      let some c := env.find? t.toName | throwError "unknown theorem {t}"
      if locate then
        let some r ← findDeclarationRanges? t.toName | throwError "no position for {t}"
        let some i := env.getModuleIdxFor? t.toName | throwError "no module for {t}"
        let m := env.header.moduleNames[i.toNat]!
        mods := mods.insert m
        IO.println s!"where\t{t}\t{m}\t{r.range.pos.line}\t{r.range.endPos.line}"
      else
        todo := todo ++ c.type.getUsedConstants
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some m := mine n | continue
      let some c := env.find? n | continue
      todo := todo ++ usedBy c
      let some (src, r) ← sourceOf n | throwError "no source position for {n}: restate the definition that uses it"
      if needed.contains src then continue
      needed := needed.insert src
      mods := mods.insert m
      let k := (env.find? src).elim "other" kindOf
      IO.println s!"need\t{k}\t{src}\t{m}\t{r.range.pos.line}\t{r.range.endPos.line}"
    for m in env.header.moduleNames do
      if mods.contains m then IO.println s!"order\t{m}"
    for m in env.header.moduleNames, d in env.header.moduleData do
      unless mods.contains m do continue
      for n in d.constNames do
        if let some r ← findDeclarationRanges? n then
          IO.println s!"decl\t{n}\t{m}\t{r.range.pos.line}\t{r.range.endPos.line}"
  let _ ← go.toIO ctx { env }
  return 0

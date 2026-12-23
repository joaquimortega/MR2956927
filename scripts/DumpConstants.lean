/-
The constants of a module, one line for each: used by `check_constants.sh`. One environment for each
process, so that it fits in the memory cap of a build.

  lake env lean --run scripts/DumpConstants.lean MODULE [FILE]

prints the constants declared in `MODULE` or, if a `FILE` with the output of another run is given, the
constants with the names of that file, as they are in the environment of `MODULE`. The columns are: hash
of the name, name, kind (with the height of a definition), hash of the type, hash of the value or proof.

First version by the project MR2418285.
-/
import Lean
open Lean

/-- Kind of a constant, with the height of the definitions. -/
def kindOf : ConstantInfo → String
  | .defnInfo d => match d.hints with
    | .opaque => "def opaque" | .abbrev => "def abbrev" | .regular n => s!"def {n}"
  | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | _ => "other"

/-- Hash of the value of a definition or of the proof of a theorem. -/
def valueHash : ConstantInfo → String
  | .defnInfo d => toString d.value.hash
  | .thmInfo d => toString d.value.hash
  | .opaqueInfo d => toString d.value.hash
  | _ => "-"

def main (args : List String) : IO UInt32 := do
  let m :: rest := args | throw <| IO.userError "usage: DumpConstants MODULE [FILE]"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := m.toName, importAll := true }] {} (loadExts := false)
  let wanted : Std.HashSet String ← match rest with
    | f :: _ => pure <| (← IO.FS.lines f).foldl (fun s l ↦ s.insert ((l.splitOn "\t").head!)) {}
    | [] => do
      let some k := env.getModuleIdx? m.toName | throw <| IO.userError s!"no module {m}"
      pure <| env.header.moduleData[k.toNat]!.constNames.foldl (fun s n ↦ s.insert s!"{n.hash}") {}
  let out ← IO.mkRef #[]
  env.constants.forM fun n c ↦ do
    let h := toString n.hash
    if wanted.contains h then
      out.modify (·.push s!"{h}\t{n}\t{kindOf c}\t{c.type.hash}\t{valueHash c}")
  for l in (← out.get).qsort (· < ·) do IO.println l
  return 0

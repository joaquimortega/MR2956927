/-
Finds the proofs that are expensive for the kernel when the bodies of all the definitions are visible,
as in comparator. (In a build the module system hides the bodies that are not exposed, so an
expensive proof can go unnoticed.) It checks one by one the constants on which the theorems of
`comparator/config.json` depend, in the modules with the given prefixes, and prints those that need more
than 0.7 s or 100 MB. The error output names the constant in progress. Run it with a memory cap.

  lake env lean --run scripts/KernelProfile.lean WeightedFekete FockHypersurfaces AnalysisToolkit TauCeti
-/
import Lean
open Lean

def rss : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/statm"
  return ((s.splitOn " ")[1]!.toNat!) * 4 / 1024

partial def closure (env : Environment) (todo : Array Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut out := #[]
  let mut st := todo
  while !st.isEmpty do
    let n := st.back!
    st := st.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | continue
    out := out.push n
    for m in c.type.getUsedConstants do unless seen.contains m do st := st.push m
    if let some v := c.value? (allowOpaque := true) then
      for m in v.getUsedConstants do unless seen.contains m do st := st.push m
    if let .inductInfo i := c then for m in i.ctors do st := st.push m
  return out

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let pre := args.map String.toName   -- module prefixes to check
  let env ← importModules #[{module := `WeightedFekete.Main, importAll := true}] {} (level := .private)
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator/config.json"))
  let thms ← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")
  let cl := closure env (thms.map String.toName)
  let modOf (n : Name) := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!) |>.getD .anonymous
  let mut cnt : Std.HashMap Name Nat := {}
  for n in cl do cnt := cnt.insert (modOf n).getRoot (cnt.getD (modOf n).getRoot 0 + 1)
  IO.println s!"closure {cl.size}: {cnt.toList}; rss {← rss} MB"
  let kenv := env.toKernelEnv
  let sel := cl.filter fun n => pre.any (·.isPrefixOf (modOf n))
  IO.println s!"checking {sel.size}"; (← IO.getStdout).flush
  let mut total := 0
  for n in sel do
    let some c := kenv.find? n | continue
    let some v := c.value? (allowOpaque := true) | continue
    let r0 ← rss; IO.eprintln s!"at {n}"
    let t0 ← IO.monoMsNow
    let d : Declaration := .opaqueDecl { name := n ++ `_profile, levelParams := c.levelParams, type := c.type, value := v, isUnsafe := false, all := [n ++ `_profile] }
    let task ← IO.asTask (prio := .dedicated) (do return kenv.addDeclCore 0 10000 d none)
    let res ← IO.ofExcept (← IO.wait task)
    let msg := match res with | .ok _ => "" | .error .deterministicTimeout => " TIMEOUT" | .error e => " ERROR " ++ (match e with | .other s => s | .deepRecursion => "deep recursion" | .excessiveMemory => "memory" | _ => "other")
    unless msg.length > 100 do
      let t1 ← IO.monoMsNow
      let r1 ← rss
      total := total + (t1 - t0)
      if t1 - t0 > 700 || r1 > r0 + 100 || msg != "" then
        IO.println s!"{t1-t0} ms  rss {r0}->{r1}  {modOf n}  {n}{msg}"; (← IO.getStdout).flush
  IO.println s!"total {total} ms, rss {← rss}"
  return 0

# Guide for implementers
Replace the `sorry`s of your file by proofs, following `blueprint/{A,B,C,D,E}_*.md`. Statements are frozen at tag `scaffold-reviewed`
(`python3 scripts/check_statements.py scaffold-reviewed .` must report no change in your files; other files may differ if your branch is older than the tag). You may add non-public imports, and helper lemmas (private, or with a docstring) and
split files. If a frozen statement is false, unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it.
**Follow the argument written in the module document: it is the argument of the paper** (instruction of the owner). Small technical changes are fine; a different proof is not, unless the written one fails.
No sorry left in what you report as done, no axiom, admit, native_decide, `maxHeartbeats` above 800000, no linter suppression
(`set_option linter…`, `have _ := h`, `_h`): fix the code. Before proving a lemma look in `/data/lean/papers-lean/toolkit-releases/v0.3.0/INDEX.md`, then search Mathlib and
`.lake/packages/TauCeti`. Sibling projects (`/data/lean/papers-lean/MR*`, read only) may be copied with a provenance line.
Tau Ceti modules that are not compiled cannot be imported (the store is read-only): do not try to build them; say what is missing.
Record deviations in "Implementation notes" at the end of the module document; mistakes of the *paper* there too, tagged NOTEBOOK.
Mechanics: work only in your own worktree and branch; build single modules with `scripts/lbuild WeightedFekete.Name`, or one file with `scripts/lbuild --file F.lean`
(memory-capped, waits for a free slot; never plain `lake build` or `lean`, never `lake update/clean/cache`); never modify `.lake/packages`, `Defs.lean` or sibling
projects. Scratch files in `scratch/` (gitignored). Stage files by name, commit often (a usage limit may interrupt you), do not push. Commit messages end with
`Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.
Files ≤ 1500 lines, lines ≤ 100, declarations ≤ 100 lines. Every public declaration has a docstring.
Final report: per declaration proved / not proved (why), statement problems, last build lines, check_statements output.
The table in `blueprint/README.md` says which document belongs to which file. While you work use `scripts/lbuild --file F.lean` on your file only; build a module once at the end. The linter `unusedSectionVars` may ask for `omit [...] in` before a theorem: add it (it is not a change of statement).

# Formalization of Ameur and Ortega-Cerdà, *Beurling–Landau densities of weighted Fekete sets and correlation kernel estimates* (2012)

A Lean 4 / Mathlib formalization of

> Y. Ameur, J. Ortega-Cerdà, *Beurling–Landau densities of weighted Fekete sets and correlation kernel estimates*, J. Funct. Anal. **263** (2012), 1825–1861. [doi:10.1016/j.jfa.2012.06.011](https://doi.org/10.1016/j.jfa.2012.06.011). MR2956927.

Page numbers are those of the journal. The formalization was directed by one of the authors.

Let `Q` be a potential on `ℂ` that grows faster than every multiple of `log|z|²`. An `n`-Fekete set maximizes `∏_{i<j} |zᵢ - zⱼ|² ∏ e^{-nQ(zᵢ)}`. These sets are contained in the droplet `S`, a compact set that depends on `Q`. The paper proves that they are
equidistributed at the scale `1/√n`: their Beurling–Landau density with respect to `ΔQ` is `1` in the bulk of `S`, and for the Ginibre potential `Q = |z|²` it is `1/2` at the boundary.

## What is proved

All the numbered results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The results that the paper quotes and uses are proved too: Theorem 1.1, the decay of the correlation kernel (Lemma 2.10 (ii)), Lemma 8.2, the properties of the equilibrium potential in the Appendix, and Hörmander's estimate (from the library AnalysisToolkit).

Not formalized: Remark 1.4, which has no precise statement, and part (ii) of the conjecture of Section 1.4, which is open in the paper.

| Paper | Lean (namespace `WeightedFekete`) | File |
|---|---|---|
| Theorem 1.1: Fekete sets are in the droplet; convergence to the equilibrium measure | `IsAdmissible.theorem1_1_subset`, `IsAdmissible.theorem1_1_tendsto` | `Droplet.lean`, `Equilibrium.lean` |
| Theorem 1.3: density `1` in the bulk | `IsAdmissible.theorem1_3` | `FeketeBulk.lean` |
| Conjecture of Section 1.4, part (i), for potentials of class `C³` | `IsAdmissible.theorem1_3_strong` | `FeketeBulk.lean` |
| Theorem 1.5: the Ginibre case, densities `1` and `1/2` | `theorem1_5_top`, `theorem1_5` | `FeketeGinibre.lean` |
| Remark 1.6 | `remark1_6` | `FeketeGinibre.lean` |
| Lemma 2.4: densities of `M` families and of interpolating families | `IsAdmissible.lemma2_4_i`, `IsAdmissible.lemma2_4_ii` | `Density.lean` |
| Lemma 2.10: estimates of the correlation kernel | `IsAdmissible.lemma2_10_i`, `IsAdmissible.lemma2_10_ii` | `Local.lean`, `Damping.lean` |
| Lemma 7.4: bulk asymptotics of the kernel | `IsAdmissible.lemma7_4` | `Asymptotics.lean` |
| Lemma 8.1: universality in the bulk | `IsAdmissible.lemma8_1` | `Asymptotics.lean` |
| Lemmas 8.2, 8.5, 8.6: the Ginibre kernel at the boundary | `lemma8_2`, `lemma8_5`, `lemma8_6` | `Boundary.lean` |
| Proposition 8.7 | `proposition8_7` | `Ginibre.lean` |
| Remark 2.11: `nρ` in place of `n` | included in the statements, which have a real parameter | all |
| Lemmas 2.1, 2.5–2.9, 3.1, 4.1–4.4, 6.1–6.6, 7.1–7.3, 8.8, 8.10, 8.11, Remarks 8.3, 8.4 | see the docstrings, which give the numbers | see `blueprint/README.md` |

## Statements

- The definitions are in [`WeightedFekete/Defs.lean`](WeightedFekete/Defs.lean).
- `Q : ℂ → WithTop ℝ` is lower semicontinuous, and of class `C³` with `ΔQ > 0` in a neighbourhood of the droplet (`IsAdmissible`). `ΔQ = ∂∂̄Q` and `dA = dx dy/π`, as in the paper.
- The space of weighted polynomials is defined for a real parameter `t = nρ`: the polynomials have degree `< t` and the weight is `e^{-tQ/2}`. The paper uses another convention for non-integer `nρ`, with which the products in Section 6 are not in the right space (NOTEBOOK 6).
- In Theorem 1.3 and Lemma 2.4 the condition `dist(zₙ, ∂S) ≥ 3δₙ` is required for all large `n`: for all `n` it can be impossible (NOTEBOOK 5).
- **Lemma 4.1 has an additional hypothesis**, `‖f‖² ≤ C ∫_S |f|²`, since the proof in the paper has a gap for discs that are not contained in `S⁺` (NOTEBOOK 1). It holds in the Ginibre case, the only one where the paper uses the lemma.
- In Lemma 8.1 the scale contains `ΔQ(zₙ)` (NOTEBOOK 9), and class `C³` is enough.
- The densities take values in `[0, ∞]`.

## Repository

| Path | Content |
|---|---|
| `WeightedFekete/` | the formalization |
| `WFChallenge.lean`, `WFSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator): it accepts the 16 main theorems ("Your solution is okay!", one run with 12 GB). `WFChallenge.lean` states the main theorems with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `WeightedFekete/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of the 189 public theorems and lemmas of the project are `propext`, `Classical.choice` and `Quot.sound`.
- `WeightedFekete/` has 20 files and about 16700 lines.

## Building

Lean `v4.37.0-rc2`; Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) come through AnalysisToolkit `v0.3.0`, a private library of the same author. Some lemmas of `Space.lean` and `Landau.lean` are adapted from the formalization of [MR3459956](https://github.com/joaquimortega/MR3459956).

```sh
lake exe cache get
lake build WeightedFekete
```

# Quality pass (Tau Ceti filters)

2026-12-23, by three agents that had not written the proofs, one for each group of modules, and a last step by the coordinator for the lemmas shared between groups. The definitions and the reviewed statements were not edited.

## Mechanical checks on the final tree
* `scripts/lbuild WeightedFekete WFSolution`: success, no warning (Mathlib standard linter set).
* `#lint in WeightedFekete` (14 linters): 690 declarations plus 557 generated ones, no error.
* Axioms of the 189 public theorems and lemmas: `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py scaffold-reviewed .`: no statement has changed since the reviews.
* `scripts/make_challenge.py` regenerates `WFChallenge.lean` with no change, and `scripts/check_constants.sh` finds its 76 constants equal to those of the project.
* `NatBinders.lean` (a script that lists the variables of type `ℕ` in the statements): only levels, indices and the size of the determinants.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in `WeightedFekete/`. 20 files, 16737 lines; no proof has more than 100 lines, no file more than 1500.

## Q1–Q6
* **Q1, library duplicates: changed.** Lemmas of Mathlib and Tau Ceti replace hand proofs: second derivative and Laplacian at a local maximum, integrals of `e^{-b|z|}`, the distribution function of the normal law, bounds of `log⁺`, continuity of circle averages, Jensen's inequality on circles. Kept: facts on the incomplete gamma, error and Dawson functions, because the
  modules of Tau Ceti were not compiled in the store; the Schur test `setIntegral_norm_sq_sum_le`, because the one of Tau Ceti is for `lintegral` (the replacement was judged, not tried). The search was by name and keyword.
* **Q2, project duplicates: changed.** One copy of the lemmas on `areaMeasure`, `gapWeight`, `H_z`, radial weights, the symmetry of the kernel, the sub-mean value inequality and the scales. Left: `exists_log_max_le` (`Damping`) and `isSubharmonic_log_max_and_growth` (`Droplet`), which are close but different.
* **Q3, hypotheses and imports: changed.** Unused `have`s, private lemmas and imports removed. It was not checked systematically whether hypotheses can be weakened.
* **Q4, proofs: changed.** Non-terminal `simp`s replaced. No argument was replaced by another one.
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included.
* **Q6, blueprint.** The documents are the original plans; the notes on the final proofs are in the module docstrings.

Lemmas 7.2 and 7.3 are for fixed `R` and `n → ∞`, so the terms with `εₙ` add nothing to `O(R)`. This is the statement of the paper.

## Candidates for the library
General lemmas that could go to a common library; (p) marks private ones. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was only checked by name and keyword.

| Name | File | Statement |
|---|---|---|
| `upperSemicontinuous_mul` (p) | `Droplet` | products of nonnegative upper semicontinuous functions are upper semicontinuous |
| `exists_forall_le_of_upperSemicontinuous` (p) | `Droplet` | an upper semicontinuous function that is at most one of its values off a compact set attains its maximum |
| `eventually_circleAverage_le` (p) | `Droplet` | circle averages of an upper semicontinuous function are upper semicontinuous in the centre |
| `exists_norm_eval_le` (p) | `Droplet` | `‖p(z)‖ ≤ K(1 + ‖z‖)^deg p` |
| `le_circleAverage_of_subharmonicOn_ball` | `Subharmonic` | sub-mean value inequality on the boundary circle for a function continuous on the closed disc |
| `integral_mul_radial` | `Projection` | mean value property of entire functions for radial weights with compact support |
| `sq_coeff_le_circleAverage` (p) | `Projection` | `‖a_k‖² s^{2k}` is at most the circle average of `‖f‖²` |
| `exists_abs_deriv_smoothTransition_le` (p) | `ApproxKernel` | the derivative of `Real.smoothTransition` is bounded |
| `abs_mul_exp_sub_le` (p) | `Asymptotics` | `a ↦ a e^{-ax}` is Lipschitz on bounded sets |
| `setIntegral_ball_radial` (p) | `Trace` | integral of a radial function on a disc |
| `integral_exp_neg_mul_dist` | `Local` | `∫ e^{-b‖w-z‖} dA(w) = 2/b²` |
| `setIntegral_norm_sq_sum_le` | `FeketeBulk` | Schur test for finite sums of functions |
| `hasDerivAt_exp_neg_mul_sum_range` | `Ginibre` | derivative of `e^{-z} ∑_{k≤m} z^k/k!` |
| `norm_one_sub_mul_sum_le` (p) | `Ginibre` | `‖(1-x)∑a_k x^k‖ ≤ 2a₀` for antitone `a ≥ 0`, `‖x‖ ≤ 1` |
| `norm_sum_exp_le` (p) | `Ginibre` | a partial sum of `e^{tx}` has norm at most `e^{t‖x‖}` |
| `liminf_le_liminf_of_scaled` (p) | `Boundary` | `c(R)f(R-M) ≤ g(R)`, `c → 1`: comparison of lower limits |
| `dawson_le` (p) | `BoundaryKernel` | `F(x) ≤ 2/(1+x)` for Dawson's function (perhaps in Tau Ceti, not compiled) |
| `opNorm_le_of_diagonal` (p) | `EquilibriumMeasure` | norm of a symmetric bilinear form on `ℂ` from its diagonal |
| `eq_zero_of_hasFDerivAt_of_density` (p) | `EquilibriumMeasure` | a map that vanishes on `S` has derivative zero at the density points of `S` |
| `differentiable_of_tendsto_of_lipschitzWith_fderiv` (p) | `EquilibriumMeasure` | limits of functions with uniformly Lipschitz derivatives are of class `C^{1,1}` |
| `norm_fderiv_fderiv_le` (p) | `EquilibriumMeasure` | `ddbar f ≥ 0` and second differences bounded above imply a bounded Hessian |

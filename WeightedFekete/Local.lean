/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Droplet

/-!
# Local estimates

Second order Taylor expansion of `Q`, Lemma 2.9, the inequalities of Bernstein type of Lemma 3.1,
and the separation of interpolating families (Lemma 2.1) and of Fekete sets (Lemma 6.1).
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped ComplexConjugate Topology

namespace WeightedFekete

/-- The holomorphic polynomial `H_z(w) = ∂Q(z)(w - z) + ½ ∂²Q(z)(w - z)²` of the Appendix. -/
noncomputable def holPart (Q : ℂ → WithTop ℝ) (z w : ℂ) : ℂ :=
  dz (cplx (finitePart Q)) z * (w - z) + dz (dz (cplx (finitePart Q))) z / 2 * (w - z) ^ 2

variable {Q : ℂ → WithTop ℝ}

/-- **Lemma 2.9**, formula (2.1), for a weight `q` with `Δq ≤ K` on the disc `D(z; r)`. -/
theorem norm_sq_mul_exp_le_setIntegral {q : ℂ → ℝ} {z : ℂ} {r K t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hK0 : 0 ≤ K) (hq : ContDiffOn ℝ 2 q (ball z r)) (hK : ∀ w ∈ ball z r, ddbar q w ≤ K)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball z r))
    (hint : IntegrableOn (fun w ↦ ‖u w‖ ^ 2 * Real.exp (-(t * q w))) (ball z r) areaMeasure) :
    ‖u z‖ ^ 2 * Real.exp (-(t * q z)) ≤ Real.exp (t * K * r ^ 2) / r ^ 2 *
      ∫ w in ball z r, ‖u w‖ ^ 2 * Real.exp (-(t * q w)) ∂areaMeasure := by sorry

namespace IsAdmissible

/-- Uniform bounds of `Q` and of its Laplacian, and Taylor's formula for `Q` and its derivatives,
near the droplet. -/
theorem exists_local_bounds (hQ : IsAdmissible Q) : ∃ r₀ c₀ K : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < c₀ ∧
    0 < K ∧ ContDiffOn ℝ 3 (finitePart Q) (thickening (4 * r₀) (droplet Q)) ∧
    (∀ z ∈ thickening (4 * r₀) (droplet Q), Q z ≠ ⊤ ∧ |finitePart Q z| ≤ K ∧ c₀ ≤ lap Q z ∧
      lap Q z ≤ K) ∧
    ∀ z ∈ cthickening (2 * r₀) (droplet Q), ∀ w ∈ closedBall z r₀,
      |lap Q w - lap Q z| ≤ K * dist w z ∧ ‖holPart Q z w‖ ≤ K * dist w z ∧
      |finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re - lap Q z * dist w z ^ 2| ≤
        K * dist w z ^ 3 ∧
      ‖dz (cplx (finitePart Q)) w - dz (cplx (finitePart Q)) z -
        dz (dz (cplx (finitePart Q))) z * (w - z) - lap Q z * conj (w - z)‖ ≤ K * dist w z ^ 2 ∧
      ‖dz (dz (cplx (finitePart Q))) w - dz (dz (cplx (finitePart Q))) z‖ ≤ K * dist w z := by
  sorry

/-- Lemma 2.9 for weighted polynomials, near the droplet. -/
theorem exists_norm_sq_le_setIntegral_ball (hQ : IsAdmissible Q) : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ t > 0, ∀ f ∈ weightedPoly Q t, ∀ z ∈ cthickening r₀ (droplet Q), ∀ r > 0, r ≤ r₀ →
      t * r ^ 2 ≤ 1 →
        ‖f z‖ ^ 2 ≤ C / r ^ 2 * ∫ w in ball z r, ‖f w‖ ^ 2 ∂areaMeasure := by sorry

/-- **Lemma 2.9**, formula (2.2): the sum over a set of points of the droplet with mutual distances
`≥ 2r` is controlled by the integral over the discs of radius `r`. -/
theorem exists_sum_norm_sq_le (hQ : IsAdmissible Q) : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ t > 0, ∀ f ∈ weightedPoly Q t, ∀ r > 0, r ≤ r₀ → t * r ^ 2 ≤ 1 → ∀ Z : Finset ℂ,
      (Z : Set ℂ) ⊆ droplet Q → (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 2 * r ≤ dist z w) →
      ∀ U : Set ℂ, (∀ z ∈ Z, ball z r ⊆ U) →
        ∑ z ∈ Z, ‖f z‖ ^ 2 ≤ C / r ^ 2 * ∫ w in U, ‖f w‖ ^ 2 ∂areaMeasure := by sorry

/-- **Lemma 3.1**, formula (3.1), near the droplet. -/
theorem exists_norm_fderiv_le_sup (hQ : IsAdmissible Q) : ∃ r₀ > (0 : ℝ), ∀ t₀ > (0 : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ t₀, ∀ f ∈ weightedPoly Q t, ∀ M : ℝ, (∀ w, ‖f w‖ ≤ M) →
      ∀ z ∈ cthickening r₀ (droplet Q), f z ≠ 0 →
        DifferentiableAt ℝ (fun w ↦ ‖f w‖) z ∧ ‖fderiv ℝ (fun w ↦ ‖f w‖) z‖ ≤ C * √t * M := by
  sorry

/-- **Lemma 3.1**, formula (3.2), near the droplet. -/
theorem exists_norm_fderiv_le_L2 (hQ : IsAdmissible Q) : ∃ r₀ > (0 : ℝ), ∀ t₀ > (0 : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ t₀, ∀ f ∈ weightedPoly Q t,
      ∀ z ∈ cthickening r₀ (droplet Q), f z ≠ 0 →
        DifferentiableAt ℝ (fun w ↦ ‖f w‖) z ∧
        ‖fderiv ℝ (fun w ↦ ‖f w‖) z‖ ≤ C * t * √(∫ w, ‖f w‖ ^ 2 ∂areaMeasure) := by sorry

/-- **Lemma 2.1**: an interpolating family contained in the droplet is uniformly separated. -/
theorem lemma2_1 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) {Z : ℕ → Finset ℂ}
    (hZ : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (h : IsInterpolating Q ρ Z) :
    IsUniformlySeparated Z := by sorry

/-- **Lemma 2.5 (1)** and Lemma 6.1: a family of Fekete sets is uniformly separated. -/
theorem lemma2_5_separated (hQ : IsAdmissible Q) {F : ℕ → Finset ℂ}
    (hF : ∀ n, IsFekete Q n (F n)) : IsUniformlySeparated F := by sorry

/-- The uniform bound `𝐊ₜ(z, w) ≤ C t e^{-t(Q-Q̂)(z)/2} e^{-t(Q-Q̂)(w)/2}`: **Lemma 2.10 (i)**. -/
theorem lemma2_10_i (hQ : IsAdmissible Q) {t₀ : ℝ} (ht₀ : 0 < t₀) : ∃ C : ℝ, 0 < C ∧
    ∀ t ≥ t₀, ∀ z w, ‖corrKernel Q t z w‖ ≤
      C * t * gapWeight Q (t / 2) z * gapWeight Q (t / 2) w := by sorry

end IsAdmissible

end WeightedFekete

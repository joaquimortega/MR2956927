/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Local
public import AnalysisToolkit.Dbar.Approximation

/-!
# Weights for Hörmander's theorem and the weighted estimate for the projection

`exists_weight` replaces the potential `tQ` by a smooth subharmonic function of logarithmic growth
which is comparable to `tQ` on a disc contained in the droplet. With it, Hörmander's theorem gives
an estimate for `g - Pₜg`, where `Pₜ` is the orthogonal projection on the weighted polynomials,
with an additional weight `e^ψ` (the "well-known version of Hörmander's estimate" of the Appendix).
-/

public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped ComplexConjugate Topology ContDiff

namespace WeightedFekete

/-- An entire function with `∫_{|z| > R} |f|² (1 + |z|²)^{-t-1} < ∞` is a polynomial of degree
`< t`; if `t ≤ 0` it is `0`. -/
theorem exists_polynomial_of_integrableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t R : ℝ}
    (h : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-t - 1)) (closedBall 0 R)ᶜ) :
    ∃ p ∈ Polynomial.degreeLT ℂ ⌈t⌉₊, ∀ z, f z = p.eval z := by sorry

variable {Q : ℂ → WithTop ℝ}

namespace IsAdmissible

/-- A weight for Hörmander's theorem adapted to a disc contained in the droplet. At one more point
`w` it is not much smaller than `t Q̂`. -/
theorem exists_weight (hQ : IsAdmissible Q) : ∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ z₀ δ, 0 < δ → closedBall z₀ δ ⊆ droplet Q → A ≤ t * δ ^ 2 →
      ∀ w : ℂ, ∃ φ : ℂ → ℝ, ContDiff ℝ 2 φ ∧ (∀ z, 0 < ddbar φ z) ∧
        (∀ z, Q z ≠ ⊤ → φ z ≤ t * finitePart Q z + C) ∧
        (∀ z ∈ closedBall z₀ δ, t * finitePart Q z - C ≤ φ z) ∧
        t * equilibriumPotential Q w - C ≤ φ w ∧
        (∀ z ∈ closedBall z₀ (3 / 4 * δ), c * t ≤ ddbar φ z) ∧
        ∃ C' : ℝ, ∀ z, φ z ≤ t * Real.posLog (‖z‖ ^ 2) + C' := by sorry

/-- **Weighted estimate for the projection.** Let `g` have its support in the disc `D(z₀; 3δ/4)`,
where `D(z₀; δ)` is contained in the droplet, and let `ψ` be constant off that disc, with
`|∂̄ψ|² ≤ κt` and `|∂∂̄ψ| ≤ κt`. Then `∫ |g - Pₜg|² e^{ψ-tQ} ≤ (C/t) ∫ |∂̄g|² e^{ψ-tQ}`. -/
theorem exists_projection_estimate (hQ : IsAdmissible Q) : ∃ A κ C : ℝ, 0 < A ∧ 0 < κ ∧ 0 < C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ z₀ δ, 0 < δ → closedBall z₀ δ ⊆ droplet Q → A ≤ t * δ ^ 2 →
      ∀ g : ℂ → ℂ, ContDiff ℝ 1 g → tsupport g ⊆ closedBall z₀ (3 / 4 * δ) →
      ∀ (ψ : ℂ → ℝ) (m : ℝ), ContDiff ℝ 2 ψ → (∀ z ∉ closedBall z₀ (3 / 4 * δ), ψ z = m) →
        (∀ z, ‖dbar (cplx ψ) z‖ ^ 2 ≤ κ * t) → (∀ z, |ddbar ψ z| ≤ κ * t) →
        let f : ℂ → ℂ := fun z ↦ g z * (expWeight Q (t / 2) z : ℂ)
        Integrable (fun z ↦ ‖f z - ip areaMeasure f fun w ↦ corrKernel Q t w z‖ ^ 2 *
            Real.exp (ψ z)) areaMeasure ∧
          ∫ z, ‖f z - ip areaMeasure f fun w ↦ corrKernel Q t w z‖ ^ 2 * Real.exp (ψ z)
              ∂areaMeasure ≤
            C / t * ∫ z, ‖dbar g z‖ ^ 2 * expWeight Q t z * Real.exp (ψ z) ∂areaMeasure := by
  sorry

end IsAdmissible

end WeightedFekete

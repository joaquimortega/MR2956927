/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Projection

/-!
# Asymptotics of the correlation kernel in the bulk

Lemma 7.4 (proved in the Appendix of the paper) and its consequences (7.2) and Lemma 8.1.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ComplexConjugate Topology

namespace WeightedFekete

/-- The approximate kernel `𝐊#ₜ(z, w) = t ΔQ(z) exp (t conj ψ(z, w) - t (Q(z) + Q(w))/2)`, where
`ψ(z, w) = Q(z) + ∂Q(z)(w - z) + ½ ∂²Q(z)(w - z)²`. -/
noncomputable def approxKernel (Q : ℂ → WithTop ℝ) (t : ℝ) (z w : ℂ) : ℂ :=
  t * lap Q z * Complex.exp (t * conj ((finitePart Q z : ℂ) + holPart Q z w) -
    t * (finitePart Q z + finitePart Q w) / 2)

variable {Q : ℂ → WithTop ℝ}

namespace IsAdmissible

/-- **Lemma 7.4** with an arbitrary scale `δ`. -/
theorem exists_norm_corrKernel_sub_approxKernel_le (hQ : IsAdmissible Q) : ∃ A c C : ℝ, 0 < A ∧
    0 < c ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ δ > 0, A ≤ t * δ ^ 2 → t * δ ^ 3 ≤ 1 →
      ∀ z ∈ droplet Q, 2 * δ ≤ infDist z (droplet Q)ᶜ → ∀ w ∈ closedBall z δ,
        ‖corrKernel Q t z w - approxKernel Q t z w‖ ≤
          C * (t ^ 2 * δ ^ 3 + t * Real.exp (-(c * t * δ ^ 2))) := by sorry

/-- **Lemma 7.4**. -/
theorem lemma7_4 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ z ∈ innerDroplet Q n, ∀ w ∈ ball z (logScale n),
      ‖corrKernel Q (n * ρ) z w - approxKernel Q (n * ρ) z w‖ ≤
        C * (n * ρ) ^ 2 * logScale n ^ 3 := by sorry

/-- The kernel on the diagonal and its size off the diagonal, if `√t dist(z, ℂ ∖ S)` is large. -/
theorem exists_asymptotics (hQ : IsAdmissible Q) {R η : ℝ} (hη : 0 < η) : ∃ M t₀ : ℝ,
    ∀ t ≥ t₀, ∀ z ∈ droplet Q, M ≤ √t * infDist z (droplet Q)ᶜ →
      ∀ w₁ ∈ closedBall z (R / √t), ∀ w₂ ∈ closedBall z (R / √t),
        |‖corrKernel Q t w₁ w₂‖ -
          t * lap Q z * Real.exp (-(t * lap Q z * dist w₁ w₂ ^ 2 / 2))| ≤ η * t := by sorry

/-- The lower bound (7.2), if `√t dist(z, ℂ ∖ S)` is large. -/
theorem exists_le_norm_corrKernel_self (hQ : IsAdmissible Q) : ∃ c M t₀ : ℝ, 0 < c ∧
    ∀ t ≥ t₀, ∀ z ∈ droplet Q, M ≤ √t * infDist z (droplet Q)ᶜ →
      c * t ≤ ‖corrKernel Q t z z‖ := by sorry

/-- **Lemma 8.1** for potentials of class `C³`: the rescaled kernels, up to factors of modulus
one that cancel in the determinants, converge to the kernel `e^{ζη̄ - |ζ|²/2 - |η|²/2}`. The scale
contains the factor `ΔQ(zₙ)`, which is `1` for the Ginibre potential. -/
theorem lemma8_1 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℕ → ℂ}
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) (k : ℕ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (a : Fin k → ℂ) ↦ ((n * ρ * lap Q (ζ n) : ℝ) : ℂ)⁻¹ ^ k *
        (Matrix.of fun i j ↦ corrKernel Q (n * ρ) (ζ n + a i / √(n * ρ * lap Q (ζ n)))
          (ζ n + a j / √(n * ρ * lap Q (ζ n)))).det)
      (fun a ↦ (Matrix.of fun i j ↦
        Complex.exp (a i * conj (a j) - ‖a i‖ ^ 2 / 2 - ‖a j‖ ^ 2 / 2)).det) atTop := by sorry

end IsAdmissible

end WeightedFekete

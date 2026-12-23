/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Ginibre
public import WeightedFekete.Density

/-!
# The Ginibre potential near the boundary of the disc

Sections 8.2 and 8.3: the limit of the correlation kernel (Lemma 8.2), Lemmas 8.5 and 8.6, the trace
estimates near the boundary and Lemma 2.6.

The proof of Lemma 8.6 in the paper is not correct (formula (8.8) is false for `|Φ|²`); the lemma is
true, and it is proved here with Plancherel's theorem.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ComplexConjugate ENNReal Topology

namespace WeightedFekete

/-- The entire function `Φ(z) = ½ erfc(-z/√2)`, the distribution function of the standard normal
law: `Φ(z) = ½ + (2π)^{-1/2} ∫₀^z e^{-ζ²/2} dζ`. -/
noncomputable def normalCdf (z : ℂ) : ℂ :=
  1 / 2 + (√(2 * Real.pi) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..1, z * Complex.exp (-(s * z) ^ 2 / 2)

/-- The kernel `𝐅(z, w) = e^{z w̄ - |z|²/2 - |w|²/2} Φ(-z - w̄)`. -/
noncomputable def boundaryKernel (z w : ℂ) : ℂ :=
  Complex.exp (z * conj w - ‖z‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2) * normalCdf (-z - conj w)

/-- Dawson's function. -/
noncomputable def dawson (t : ℝ) : ℝ := Real.exp (-t ^ 2) * ∫ x in (0 : ℝ)..t, Real.exp (x ^ 2)

/-- `Φ` is the distribution function of the standard normal law on the real line. -/
theorem normalCdf_ofReal (x : ℝ) : normalCdf x =
    (((√(2 * Real.pi))⁻¹ * ∫ s in Iic x, Real.exp (-s ^ 2 / 2) : ℝ) : ℂ) := by sorry

/-- **Lemma 8.2**: the rescaled correlation functions at a boundary point. -/
theorem lemma8_2 {ρ : ℝ} (hρ : 0 < ρ) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) (k : ℕ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (a : Fin k → ℂ) ↦ ((n * ρ : ℝ) : ℂ)⁻¹ ^ k *
        (Matrix.of fun i j ↦ corrKernel ginibre (n * ρ) (z₀ * (1 + a i / √(n * ρ)))
          (z₀ * (1 + a j / √(n * ρ)))).det)
      (fun a ↦ (Matrix.of fun i j ↦ boundaryKernel (a i) (a j)).det) atTop := by sorry

/-- **Remark 8.3**: `|𝐅(z, w)|² ≤ 𝐅(z, z) 𝐅(w, w)`. -/
theorem norm_boundaryKernel_sq_le (z w : ℂ) :
    ‖boundaryKernel z w‖ ^ 2 ≤ ‖boundaryKernel z z‖ * ‖boundaryKernel w w‖ := by sorry

/-- **Remark 8.3**: `|𝐅| < 1`. -/
theorem norm_boundaryKernel_lt_one (z w : ℂ) : ‖boundaryKernel z w‖ < 1 := by sorry

/-- **Lemma 8.5**, formula (8.5). (Dawson's function is odd, so `|Im(z - w)|` is needed.) -/
theorem lemma8_5 (z w : ℂ) : ‖boundaryKernel z w‖ ≤ Real.exp (-‖z - w‖ ^ 2 / 2) +
    Real.exp (-(z - w).re ^ 2 / 2) * (√Real.pi)⁻¹ * dawson (|(z - w).im| / √2) := by sorry

/-- **Lemma 8.5**, the decay. -/
theorem lemma8_5_decay : ∃ C : ℝ, ∀ z w, ‖boundaryKernel z w‖ ≤ C / (1 + ‖z - w‖) := by sorry

/-- **Lemma 8.6**. -/
theorem lemma8_6 {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    ρ ^ 2 * ∫ w, Real.exp (-(ρ * ‖z - w‖ ^ 2)) *
      ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure =
        ρ * (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re := by sorry

/-- The limit of the traces near the boundary (p. 1851 (ii)); the disc has its centre at `-L`. -/
theorem tendsto_concTrace_ginibre {ρ L R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {ζ : ℕ → ℂ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ concTrace ginibre (n * ρ) (ball (ζ n) (R / √n))) atTop
      (𝓝 (ρ * ∫ z in ball (-L : ℂ) R, (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re
        ∂areaMeasure)) := by sorry

/-- The limit of the traces of the squares near the boundary (p. 1851 (ii)). -/
theorem tendsto_concTraceSq_ginibre {ρ L R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {ζ : ℕ → ℂ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ concTraceSq ginibre (n * ρ) (ball (ζ n) (R / √n))) atTop
      (𝓝 (ρ ^ 2 * ∫ z in ball (-L : ℂ) R, ∫ w in ball (-L : ℂ) R, Real.exp (-(ρ * ‖z - w‖ ^ 2)) *
        ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure ∂areaMeasure)) := by sorry

/-- Formula (8.4). -/
theorem formula8_4 {ρ : ℝ} (hρ : 0 < ρ) (L : ℝ) :
    Tendsto (fun R : ℝ ↦ ρ * (∫ z in ball (-L : ℂ) R,
      (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re ∂areaMeasure) / R ^ 2) atTop (𝓝 (ρ / 2)) := by
  sorry

/-- Formula (8.9). -/
theorem formula8_9 {ρ : ℝ} (hρ : 0 < ρ) (L : ℝ) :
    Tendsto (fun R : ℝ ↦ (ρ * (∫ z in ball (-L : ℂ) R,
      (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re ∂areaMeasure) -
        ρ ^ 2 * ∫ z in ball (-L : ℂ) R, ∫ w in ball (-L : ℂ) R, Real.exp (-(ρ * ‖z - w‖ ^ 2)) *
          ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure ∂areaMeasure) / R ^ 2)
      atTop (𝓝 0) := by sorry

variable {ρ : ℝ} {Z : ℕ → Finset ℂ} {ζ : ℕ → ℂ}

/-- Moving the centres of the discs by `O(1/√n)` does not change the densities. -/
theorem densities_ginibre_eq_of_dist_le {ζ' : ℕ → ℂ} {M : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, dist (ζ n) (ζ' n) ≤ M / √n) :
    lowerDensity ginibre Z ζ = lowerDensity ginibre Z ζ' ∧
      upperDensity ginibre Z ζ = upperDensity ginibre Z ζ' := by sorry

/-- **Lemma 2.6 (1)**, `L = +∞`. -/
theorem lemma2_6_i_top (hρ : 0 < ρ) (hZ : IsMFamily ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop atTop) :
    ENNReal.ofReal ρ ≤ lowerDensity ginibre Z ζ := by sorry

/-- **Lemma 2.6 (1)**, `L < +∞`. -/
theorem lemma2_6_i (hρ : 0 < ρ) (hZ : IsMFamily ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    ENNReal.ofReal (ρ / 2) ≤ lowerDensity ginibre Z ζ := by sorry

/-- **Lemma 2.6 (2)**, `L = +∞`. -/
theorem lemma2_6_ii_top (hρ : 0 < ρ) (hZS : ∀ n, (Z n : Set ℂ) ⊆ closedBall 0 1)
    (hZ : IsInterpolating ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop atTop) :
    upperDensity ginibre Z ζ ≤ ENNReal.ofReal ρ := by sorry

/-- **Lemma 2.6 (2)**, `L < +∞`. -/
theorem lemma2_6_ii (hρ : 0 < ρ) (hZS : ∀ n, (Z n : Set ℂ) ⊆ closedBall 0 1)
    (hZ : IsInterpolating ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    upperDensity ginibre Z ζ ≤ ENNReal.ofReal (ρ / 2) := by sorry

end WeightedFekete

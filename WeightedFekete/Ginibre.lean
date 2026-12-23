/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Local

/-!
# The Ginibre potential: droplet, correlation kernel and off-diagonal damping

`Q(z) = |z|²` (Sections 1.3, 8.2 and 8.4). The asymptotic formulas of Szegő and of Bleher and
Mallison, which the paper quotes for Proposition 8.7, are not needed: summation by parts is enough.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ComplexConjugate Topology

namespace WeightedFekete

/-- The droplet of the Ginibre potential is the closed unit disc. -/
theorem droplet_ginibre : droplet ginibre = closedBall 0 1 := by sorry

/-- `Δ|z|² = 1`. -/
theorem lap_ginibre (z : ℂ) : lap ginibre z = 1 := by sorry

/-- The Ginibre potential satisfies the standing assumptions. -/
theorem isAdmissible_ginibre : IsAdmissible ginibre := by sorry

/-- `𝐊ₜ(z, w) = t s(t z w̄) e^{-t(|z|² + |w|²)/2}`, where `s` is the partial sum of the exponential
series with the powers `< t`. -/
theorem corrKernel_ginibre {t : ℝ} (ht : 0 < t) (z w : ℂ) : corrKernel ginibre t z w =
    t * (∑ k ∈ Finset.range ⌈t⌉₊, (t * (z * conj w)) ^ k / (k.factorial : ℂ)) *
      Complex.exp (-(t * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) := by sorry

/-- **Remark 8.4**. -/
theorem exists_le_norm_corrKernel_ginibre_self (s : ℝ) : ∃ c > (0 : ℝ), ∀ t : ℝ, 1 ≤ t →
    ∀ z ∈ closedBall (0 : ℂ) (1 + s / √t), c * t ≤ ‖corrKernel ginibre t z z‖ := by sorry

/-- A fixed part of the norm of a weighted polynomial is on the disc: the monomials are orthogonal
on discs. This is the hypothesis `hmass` of Lemma 4.1. -/
theorem exists_integral_le_setIntegral_ginibre {t₀ : ℝ} (ht₀ : 0 < t₀) : ∃ C : ℝ, ∀ t ≥ t₀,
    ∀ f ∈ weightedPoly ginibre t, ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤
      C * ∫ z in closedBall 0 1, ‖f z‖ ^ 2 ∂areaMeasure := by sorry

/-- **Lemma 8.8**, with better constants. -/
theorem lemma8_8 {a : ℝ} (ha : 0 ≤ a) {z w : ℂ} (hz : ‖z‖ ≤ 1 + a) (hw : ‖w‖ ≤ 1 + a) :
    ‖z - w‖ ≤ ‖z * conj w - 1‖ + 2 * a := by sorry

/-- **Lemmas 8.10 and 8.11** in one estimate. -/
theorem lemma8_10 : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ z ∈ closedBall (0 : ℂ) 2,
    ∀ w ∈ closedBall (0 : ℂ) 2, z * conj w ≠ 1 → ‖corrKernel ginibre t z w‖ ≤
      t * Real.exp (-(t * ‖z - w‖ ^ 2 / 2)) + C * √t / ‖z * conj w - 1‖ := by sorry

/-- **Proposition 8.7**. -/
theorem proposition8_7 (s : ℝ) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    ∀ z ∈ closedBall (0 : ℂ) (1 + s / √t), ∀ w ∈ closedBall (0 : ℂ) (1 + s / √t),
      ‖corrKernel ginibre t z w‖ ≤ C * t / (1 + √t * ‖z - w‖) := by sorry

end WeightedFekete

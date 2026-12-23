/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Boundary
public import WeightedFekete.FeketeBulk

/-!
# Fekete sets for the Ginibre potential

Section 8.5: Lemma 2.7, and Theorem 1.5.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace WeightedFekete

variable {F : ℕ → Finset ℂ}

/-- **Lemma 2.7**, sampling part. -/
theorem lemma2_7_mFamily (hF : ∀ n, IsFekete ginibre n (F n)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    IsMFamily ginibre ρ F := by sorry

/-- **Lemma 2.7**, interpolation part. -/
theorem lemma2_7_interpolating (hF : ∀ n, IsFekete ginibre n (F n)) {ρ : ℝ} (hρ : 1 < ρ) :
    IsInterpolating ginibre ρ F := by sorry

/-- **Theorem 1.5 (1)**. -/
theorem theorem1_5_top (hF : ∀ n, IsFekete ginibre n (F n)) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop atTop) :
    lowerDensity ginibre F ζ = 1 ∧ upperDensity ginibre F ζ = 1 := by sorry

/-- **Theorem 1.5 (2)**. -/
theorem theorem1_5 (hF : ∀ n, IsFekete ginibre n (F n)) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    {L : ℝ} (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    lowerDensity ginibre F ζ = 1 / 2 ∧ upperDensity ginibre F ζ = 1 / 2 := by sorry

/-- **Remark 1.6**: Theorem 1.5 (2) with a bounded sequence instead of a convergent one. (The other
case of the remark, `lim inf = +∞`, is `theorem1_5_top`.) -/
theorem remark1_6 (hF : ∀ n, IsFekete ginibre n (F n)) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    {M : ℝ} (hM : ∀ᶠ n : ℕ in atTop, √n * (1 - ‖ζ n‖) ≤ M) :
    lowerDensity ginibre F ζ = 1 / 2 ∧ upperDensity ginibre F ζ = 1 / 2 := by sorry

end WeightedFekete

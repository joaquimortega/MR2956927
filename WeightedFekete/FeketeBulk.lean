/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Density

/-!
# Equidistribution of the bulk part of a Fekete set

Section 6: Lemmas 6.2–6.6 and the parts (2) and (3) of Lemma 2.5.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace WeightedFekete

open Classical in
/-- The part `F'ₙ = Fₙ ∩ Sₙ` of a family. -/
noncomputable def innerPart (Q : ℂ → WithTop ℝ) (F : ℕ → Finset ℂ) (n : ℕ) : Finset ℂ :=
  (F n).filter (· ∈ innerDroplet Q n)

/-- Interpolation of operators for a finite family of functions `L a`: if `∫_U |L a| ≤ A` and
`∑ |L a| ≤ B` on `U`, then `∫_U |∑ c a L a|² ≤ A B ∑ |c a|²` (Riesz–Thorin theorem). -/
theorem setIntegral_norm_sq_sum_le {Z : Finset ℂ} {L : ℂ → ℂ → ℂ} {U : Set ℂ} {A B : ℝ}
    (hU : MeasurableSet U) (hL : ∀ a ∈ Z, IntegrableOn (L a) U areaMeasure) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h1 : ∀ a ∈ Z, ∫ z in U, ‖L a z‖ ∂areaMeasure ≤ A)
    (h2 : ∀ z ∈ U, ∑ a ∈ Z, ‖L a z‖ ≤ B) (c : ℂ → ℂ) :
    ∫ z in U, ‖∑ a ∈ Z, c a * L a z‖ ^ 2 ∂areaMeasure ≤ A * B * ∑ a ∈ Z, ‖c a‖ ^ 2 := by sorry

namespace IsAdmissible

variable {Q : ℂ → WithTop ℝ} {ε : ℝ} {F : ℕ → Finset ℂ}

/-- **Lemma 6.2**, for the factor `(𝐊_{εn}(z, a) / 𝐊_{εn}(a, a))²` of `Lⱼ`. -/
theorem lemma6_2 (hQ : IsAdmissible Q) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ a ∈ innerDroplet Q n,
      ∫ z, ‖corrKernel Q (n * ε) z a / corrKernel Q (n * ε) a a‖ ^ 2 ∂areaMeasure ≤ C / n := by
  sorry

/-- **Lemma 6.3**. -/
theorem lemma6_3 (hQ : IsAdmissible Q) (hε : 0 < ε) (hF : IsUniformlySeparated F) : ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ z, ∑ a ∈ innerPart Q F n,
      ‖corrKernel Q (n * ε) z a / corrKernel Q (n * ε) a a‖ ^ 2 ≤ C := by sorry

/-- **Lemma 2.5 (2)** and Lemma 6.4. -/
theorem lemma2_5_interpolating (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) {ρ : ℝ}
    (hρ : 1 < ρ) : IsInterpolating Q ρ (innerPart Q F) := by sorry

/-- **Lemma 6.5**. -/
theorem lemma6_5 (hQ : IsAdmissible Q) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ a ∈ droplet Q, ∫ z in innerDroplet Q n,
      ‖corrKernel Q (n * ε) a z / corrKernel Q (n * ε) z z‖ ^ 2 ∂areaMeasure ≤ C / n := by sorry

/-- **Lemma 6.6**. -/
theorem lemma6_6 (hQ : IsAdmissible Q) (hε : 0 < ε) (hF : IsUniformlySeparated F)
    (hFS : ∀ n, (F n : Set ℂ) ⊆ droplet Q) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ innerDroplet Q n, ∑ a ∈ F n,
        ‖corrKernel Q (n * ε) a z / corrKernel Q (n * ε) z z‖ ^ 2 ≤ C := by sorry

/-- **Lemma 2.5 (3)**. -/
theorem lemma2_5_innerMFamily (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) : IsInnerMFamily Q ρ F := by sorry

/-- **Theorem 1.3**. The hypothesis is only needed for large `n` (for all `n` it can be impossible,
because `3δₙ > 6` for `n = 55`). -/
theorem theorem1_3 (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) {ζ : ℕ → ℂ}
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : ∀ᶠ n in atTop, 3 * logScale n ≤ infDist (ζ n) (droplet Q)ᶜ) :
    lowerDensity Q F ζ = 1 ∧ upperDensity Q F ζ = 1 := by sorry

/-- Theorem 1.3 under the weaker hypothesis `√n dist(zₙ, ℂ ∖ S) → ∞`. This is the part (i) of the
conjecture of Section 1.4, for potentials of class `C³`. -/
theorem theorem1_3_strong (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) {ζ : ℕ → ℂ}
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) :
    lowerDensity Q F ζ = 1 ∧ upperDensity Q F ζ = 1 := by sorry

end IsAdmissible

end WeightedFekete

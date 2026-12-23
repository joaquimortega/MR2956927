/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Space
public import WeightedFekete.Subharmonic

/-!
# The droplet, weighted polynomials and Fekete sets

Lemma 2.8 (the maximum principle for weighted polynomials), Theorem 1.1 (1), and the estimate (6.3)
of the Lagrange functions of a Fekete set.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Bornology
open scoped ComplexConjugate Topology

namespace WeightedFekete

/-- The factor `e^{-t(Q - Q̂)}`, equal to `0` where `Q = +∞`. -/
noncomputable def gapWeight (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) : ℝ :=
  if Q z = ⊤ then 0 else Real.exp (-(t * (finitePart Q z - equilibriumPotential Q z)))

variable {Q : ℂ → WithTop ℝ}

/-- `e^{-sQ} e^{-tQ} = e^{-(s+t)Q}`. -/
theorem expWeight_mul (Q : ℂ → WithTop ℝ) (s t : ℝ) (z : ℂ) :
    expWeight Q s z * expWeight Q t z = expWeight Q (s + t) z := by sorry

/-- Products of weighted polynomials: the degrees and the weights add. -/
theorem mul_mem_weightedPoly {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {f g : ℂ → ℂ}
    (hf : f ∈ weightedPoly Q s) (hg : g ∈ weightedPoly Q t) :
    f * g ∈ weightedPoly Q (s + t) := by sorry

namespace IsAdmissible

/-- `SH_Q` is not empty. -/
theorem subharmonicMinorants_nonempty (hQ : IsAdmissible Q) :
    (subharmonicMinorants Q).Nonempty := by sorry

/-- The members of `SH_Q` are below `Q̂`. -/
theorem le_equilibriumPotential (hQ : IsAdmissible Q) {u : ℂ → ℝ}
    (hu : u ∈ subharmonicMinorants Q) (z : ℂ) : u z ≤ equilibriumPotential Q z := by sorry

/-- `Q̂ ≤ Q`. -/
theorem equilibriumPotential_le (hQ : IsAdmissible Q) (z : ℂ) :
    (equilibriumPotential Q z : WithTop ℝ) ≤ Q z := by sorry

/-- A point where a member of `SH_Q` touches `Q` belongs to the droplet. -/
theorem mem_droplet_of_eq (hQ : IsAdmissible Q) {u : ℂ → ℝ} (hu : u ∈ subharmonicMinorants Q)
    {z : ℂ} (hz : Q z = (u z : WithTop ℝ)) : z ∈ droplet Q := by sorry

/-- The droplet is not empty. -/
theorem droplet_nonempty (hQ : IsAdmissible Q) : (droplet Q).Nonempty := by sorry

/-- `Q̂(z) ≤ log⁺ |z|² + C`. -/
theorem exists_equilibriumPotential_le (hQ : IsAdmissible Q) :
    ∃ C : ℝ, ∀ z, equilibriumPotential Q z ≤ Real.posLog (‖z‖ ^ 2) + C := by sorry

/-- The droplet is bounded. -/
theorem isBounded_droplet (hQ : IsAdmissible Q) : IsBounded (droplet Q) := by sorry

/-- `Q̂` is lower semicontinuous, as a supremum of continuous functions. -/
theorem lowerSemicontinuous_equilibriumPotential (hQ : IsAdmissible Q) :
    LowerSemicontinuous (equilibriumPotential Q) := by sorry

/-- On a compact part of the droplet, and at one more point, the potential `Q̂` is approximated by
one continuous member of `SH_Q`. -/
theorem exists_minorant_near (hQ : IsAdmissible Q) {K : Set ℂ} (hK : IsCompact K)
    (hKS : K ⊆ droplet Q) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ subharmonicMinorants Q, Continuous u ∧ (∀ z ∈ K, finitePart Q z - ε ≤ u z) ∧
      equilibriumPotential Q w - ε ≤ u w := by sorry

/-- The weighted polynomials form a space of square integrable functions. -/
theorem isL2Space_weightedPoly (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) :
    IsL2Space areaMeasure (weightedPoly Q t) := by sorry

/-- **Lemma 2.8**, the maximum principle: a weighted polynomial which is bounded by `M` on the
droplet is bounded by `M e^{-t(Q - Q̂)/2}` on the plane. -/
theorem lemma2_8 (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ}
    (hf : f ∈ weightedPoly Q t) {M : ℝ} (hM : ∀ z ∈ droplet Q, ‖f z‖ ≤ M) (z : ℂ) :
    ‖f z‖ ≤ M * gapWeight Q (t / 2) z := by sorry

/-- `∫ e^{-t(Q - Q̂)} dA` is bounded for `t ≥ 1`. -/
theorem exists_integral_gapWeight_le (hQ : IsAdmissible Q) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    Integrable (gapWeight Q t) areaMeasure ∧ ∫ z, gapWeight Q t z ∂areaMeasure ≤ C := by sorry

/-- Fekete sets exist. -/
theorem exists_isFekete (hQ : IsAdmissible Q) (n : ℕ) : ∃ F, IsFekete Q n F := by sorry

/-- An `n`-Fekete set has `n` points. -/
theorem card_fekete (hQ : IsAdmissible Q) {n : ℕ} {F : Finset ℂ} (hF : IsFekete Q n F) :
    F.card = n := by sorry

/-- The weighted Lagrange functions `ℓⱼ` of a Fekete set, formula (6.2), with the estimate (6.3)
and Lagrange's interpolation formula. -/
theorem exists_lagrange (hQ : IsAdmissible Q) {n : ℕ} {F : Finset ℂ} (hF : IsFekete Q n F) :
    ∃ l : ℂ → ℂ → ℂ, (∀ a ∈ F, l a ∈ weightedPoly Q n) ∧
      (∀ a ∈ F, ∀ b ∈ F, l a b = if a = b then 1 else 0) ∧
      (∀ a ∈ F, ∀ z, ‖l a z‖ ≤ gapWeight Q ((n : ℝ) / 2) z) ∧
      ∀ f ∈ weightedPoly Q n, ∀ z, f z = ∑ a ∈ F, f a * l a z := by sorry

/-- **Theorem 1.1 (1)**: Fekete sets are contained in the droplet. -/
theorem theorem1_1_subset (hQ : IsAdmissible Q) {n : ℕ} {F : Finset ℂ} (hF : IsFekete Q n F) :
    (F : Set ℂ) ⊆ droplet Q := by sorry

end IsAdmissible

end WeightedFekete

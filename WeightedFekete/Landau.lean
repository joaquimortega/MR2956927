/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Damping
public import WeightedFekete.Trace

/-!
# The spectrum of the concentration operator and families of points

Section 4: Lemmas 4.1, 4.2, 4.3 and 4.4, and the number of points in a shell.

In Section 4.3 of the paper the constant in `‖f‖² ≤ C n⁻¹ ∑ |f(zⱼ)|²` depends on `R`, which is not
enough for Section 5.2. Here interpolation is done by a linear operator with a bound that does not
depend on `R` (see `NOTEBOOK.md`).

The proof of Lemma 4.1 in the paper uses that the disc `Aₙ(z)` is contained in `S⁺`, which is false
near the boundary of the droplet. The hypothesis `hmass` of `lemma4_1` replaces it; it holds for the
Ginibre potential, the only case in which the lemma is applied.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Module
open scoped Topology

namespace WeightedFekete

/-- The number of eigenvalues `≥ γ` of the concentration operator `𝐊ₜ^Ω`. -/
noncomputable def eigenCount (Q : ℂ → WithTop ℝ) (t : ℝ) (Ω : Set ℂ) (γ : ℝ) : ℕ :=
  Nat.card {i // γ ≤ concentrationEigenvalue areaMeasure (weightedPoly Q t) Ω i}

/-- The number of points of a separated family in a shell of width `s/√n` is `O(R)`. -/
theorem IsUniformlySeparated.exists_ncard_shell_le {Z : ℕ → Finset ℂ}
    (hZ : IsUniformlySeparated Z) (s : ℝ) : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ n : ℕ, 1 ≤ n → ∀ z,
      (((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard : ℝ) ≤
        ((Z n : Set ℂ) ∩ ball z (R / √n)).ncard + C * R := by sorry

namespace IsAdmissible

variable {Q : ℂ → WithTop ℝ} {ρ : ℝ} {Z : ℕ → Finset ℂ}

/-- **Lemma 4.1**: for a family of class `M_{S,ρ}`, `λ_{N⁺+1} < γ`, if the weighted polynomials have
a fixed part of their norm on the droplet. -/
theorem lemma4_1 (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZ : IsMFamily Q ρ Z) {C₀ : ℝ}
    (hmass : ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤ C₀ * ∫ z in droplet Q, ‖f z‖ ^ 2 ∂areaMeasure) :
    ∃ s > (0 : ℝ), ∃ γ < (1 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q, ∀ R > (0 : ℝ),
      eigenCount Q (n * ρ) (ball z (R / √n)) γ ≤
        ((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard := by sorry

/-- **Lemma 4.2**: the eigenfunctions are small off `Sₙ`. -/
theorem lemma4_2 (hQ : IsAdmissible Q) (hρ : 0 < ρ) (K : ℕ) : ∃ C : ℝ, ∀ R > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q, 3 * logScale n ≤ infDist z (droplet Q)ᶜ →
      ∀ b, IsONB areaMeasure (weightedPoly Q (n * ρ)) b →
        (∀ i j, ip (areaMeasure.restrict (ball z (R / √n))) (b i) (b j) = if i = j then
          (concentrationEigenvalue areaMeasure (weightedPoly Q (n * ρ)) (ball z (R / √n)) i : ℂ)
            else 0) →
        ∀ i, concentrationEigenvalue areaMeasure (weightedPoly Q (n * ρ)) (ball z (R / √n)) i *
          ∫ w in (innerDroplet Q n)ᶜ, ‖(b i : ℂ → ℂ) w‖ ^ 2 ∂areaMeasure ≤ C / (n : ℝ) ^ K := by
  sorry

/-- **Lemma 4.3**: for a family of class `M_{Sₙ,ρ}`, `λ_{N⁺+1} < γ`. -/
theorem lemma4_3 (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZ : IsInnerMFamily Q ρ Z) :
    ∃ s > (0 : ℝ), ∃ γ < (1 : ℝ), ∀ R > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q,
      3 * logScale n ≤ infDist z (droplet Q)ᶜ →
        eigenCount Q (n * ρ) (ball z (R / √n)) γ ≤
          ((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard := by sorry

/-- Lemma 4.3 for discs with `√n dist(z, ℂ ∖ S)` large. -/
theorem lemma4_3_strong (hQ : IsAdmissible Q) (hρ : 0 < ρ)
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (hs : IsUniformlySeparated Z) {C M : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z in {z ∈ droplet Q | M ≤ √n * infDist z (droplet Q)ᶜ}, ‖f z‖ ^ 2 ∂areaMeasure ≤
        C * (1 / (n * ρ)) * ∑ z ∈ Z n, ‖f z‖ ^ 2) :
    ∃ s > (0 : ℝ), ∃ γ < (1 : ℝ), ∀ R > (0 : ℝ), ∃ M' : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q,
      M' ≤ √n * infDist z (droplet Q)ᶜ →
        eigenCount Q (n * ρ) (ball z (R / √n)) γ ≤
          ((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard := by sorry

/-- **Lemma 4.4**, with `δ` independent also of `R`. -/
theorem lemma4_4 (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q)
    (hZ : IsInterpolating Q ρ Z) : ∃ s > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ z,
      ∀ R : ℝ, ((Z n : Set ℂ) ∩ ball z ((R - s) / √n)).ncard ≤
        eigenCount Q (n * ρ) (ball z (R / √n)) δ := by sorry

end IsAdmissible

end WeightedFekete

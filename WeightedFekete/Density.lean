/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Landau

/-!
# Beurling–Landau densities of `M`-families and of interpolating families

Section 5: the two parts of Lemma 2.4.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace WeightedFekete

variable {Q : ℂ → WithTop ℝ} {Z : ℕ → Finset ℂ} {ζ : ℕ → ℂ}

/-- `D⁻ ≤ D⁺`. -/
theorem lowerDensity_le_upperDensity (Q : ℂ → WithTop ℝ) (Z : ℕ → Finset ℂ) (ζ : ℕ → ℂ) :
    lowerDensity Q Z ζ ≤ upperDensity Q Z ζ := by sorry

/-- A lower bound of the counting function gives a lower bound of the density. -/
theorem le_lowerDensity {a : ℝ} {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ᶠ n in atTop, c₀ ≤ lap Q (ζ n))
    (h : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop, a * (R ^ 2 * lap Q (ζ n)) - E R ≤
      ((Z n : Set ℂ) ∩ ball (ζ n) (R / √n)).ncard) :
    ENNReal.ofReal a ≤ lowerDensity Q Z ζ := by sorry

/-- An upper bound of the counting function gives an upper bound of the density. -/
theorem upperDensity_le {a : ℝ} {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ᶠ n in atTop, c₀ ≤ lap Q (ζ n))
    (h : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      (((Z n : Set ℂ) ∩ ball (ζ n) (R / √n)).ncard : ℝ) ≤ a * (R ^ 2 * lap Q (ζ n)) + E R) :
    upperDensity Q Z ζ ≤ ENNReal.ofReal a := by sorry

/-- Section 5.1: the trace estimates and Lemma 4.1 or 4.3 give a lower bound of the density. -/
theorem le_lowerDensity_of_trace {t : ℕ → ℝ} (hQ : IsAdmissible Q) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hZ : IsUniformlySeparated Z) (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q) {a s γ : ℝ} (hγ : γ < 1)
    (hcount : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop, eigenCount Q (t n) (ball (ζ n) (R / √n)) γ ≤
      ((Z n : Set ℂ) ∩ ball (ζ n) ((R + s) / √n)).ncard)
    {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    (htr : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      a * (R ^ 2 * lap Q (ζ n)) - E R ≤ concTrace Q (t n) (ball (ζ n) (R / √n)) ∧
      concTrace Q (t n) (ball (ζ n) (R / √n)) - concTraceSq Q (t n) (ball (ζ n) (R / √n)) ≤ E R) :
    ENNReal.ofReal a ≤ lowerDensity Q Z ζ := by sorry

/-- Section 5.2: the trace estimates and Lemma 4.4 give an upper bound of the density. -/
theorem upperDensity_le_of_trace {t : ℕ → ℝ} (hQ : IsAdmissible Q) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hZ : IsUniformlySeparated Z) (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q) {a s δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ((Z n : Set ℂ) ∩ ball (ζ n) ((R - s) / √n)).ncard ≤
        eigenCount Q (t n) (ball (ζ n) (R / √n)) δ)
    {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    (htr : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      concTrace Q (t n) (ball (ζ n) (R / √n)) ≤ a * (R ^ 2 * lap Q (ζ n)) + E R ∧
      concTrace Q (t n) (ball (ζ n) (R / √n)) - concTraceSq Q (t n) (ball (ζ n) (R / √n)) ≤ E R) :
    upperDensity Q Z ζ ≤ ENNReal.ofReal a := by sorry

namespace IsAdmissible

variable {ρ : ℝ}

/-- **Lemma 2.4 (i)**. -/
theorem lemma2_4_i (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZ : IsInnerMFamily Q ρ Z)
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : ∀ᶠ n in atTop, 3 * logScale n ≤ infDist (ζ n) (droplet Q)ᶜ) :
    ENNReal.ofReal ρ ≤ lowerDensity Q Z ζ := by sorry

/-- **Lemma 2.4 (ii)**. -/
theorem lemma2_4_ii (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q)
    (hZ : IsInterpolating Q ρ Z) (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : ∀ᶠ n in atTop, 3 * logScale n ≤ infDist (ζ n) (droplet Q)ᶜ) :
    upperDensity Q Z ζ ≤ ENNReal.ofReal ρ := by sorry

/-- Lemma 2.4 (i) when only `√n dist(zₙ, ℂ ∖ S) → ∞`. -/
theorem lemma2_4_i_strong (hQ : IsAdmissible Q) (hρ : 0 < ρ)
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (hs : IsUniformlySeparated Z) {C M : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z in {z ∈ droplet Q | M ≤ √n * infDist z (droplet Q)ᶜ}, ‖f z‖ ^ 2 ∂areaMeasure ≤
        C * (1 / (n * ρ)) * ∑ z ∈ Z n, ‖f z‖ ^ 2)
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) :
    ENNReal.ofReal ρ ≤ lowerDensity Q Z ζ := by sorry

/-- Lemma 2.4 (ii) when only `√n dist(zₙ, ℂ ∖ S) → ∞`. -/
theorem lemma2_4_ii_strong (hQ : IsAdmissible Q) (hρ : 0 < ρ)
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (hZ : IsInterpolating Q ρ Z)
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) :
    upperDensity Q Z ζ ≤ ENNReal.ofReal ρ := by sorry

end IsAdmissible

end WeightedFekete

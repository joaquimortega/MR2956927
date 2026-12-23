/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Asymptotics

/-!
# Trace estimates for the concentration operator in the bulk

Lemmas 7.1, 7.2 and 7.3. The traces are written as sums of eigenvalues.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace WeightedFekete

/-- The trace of the concentration operator `𝐊ₜ^Ω`. -/
noncomputable def concTrace (Q : ℂ → WithTop ℝ) (t : ℝ) (Ω : Set ℂ) : ℝ :=
  ∑ i, concentrationEigenvalue areaMeasure (weightedPoly Q t) Ω i

/-- The trace of `𝐊ₜ^Ω ∘ 𝐊ₜ^Ω`. -/
noncomputable def concTraceSq (Q : ℂ → WithTop ℝ) (t : ℝ) (Ω : Set ℂ) : ℝ :=
  ∑ i, concentrationEigenvalue areaMeasure (weightedPoly Q t) Ω i ^ 2

variable {Q : ℂ → WithTop ℝ}

/-- `εₙ = log⁶ n / √n`. -/
noncomputable def errorScale (n : ℕ) : ℝ := Real.log n ^ 6 / √n

namespace IsAdmissible

/-- **Lemma 7.1**. The constant in `O(εₙ)` depends on `R`. -/
theorem lemma7_1 (hQ : IsAdmissible Q) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) : ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n,
      |concTrace Q (n * ρ) (ball z (R / √n)) - R ^ 2 * ρ * lap Q z| ≤ C * errorScale n := by
  sorry

/-- **Lemma 7.2**. -/
theorem lemma7_2 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n,
      R ^ 2 * ρ * lap Q z * (1 - C * errorScale n) - C * R ^ 4 * errorScale n - C * R ≤
        concTraceSq Q (n * ρ) (ball z (R / √n)) := by sorry

/-- **Lemma 7.3**. -/
theorem lemma7_3 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n,
      concTrace Q (n * ρ) (ball z (R / √n)) - concTraceSq Q (n * ρ) (ball z (R / √n)) ≤
        C * (R ^ 2 * ρ * lap Q z + R ^ 4) * errorScale n + C * R := by sorry

/-- The trace estimates when only `√n dist(z, ℂ ∖ S)` is large; for the Ginibre potential this is
formula (8.3). -/
theorem exists_trace_estimates (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ,
    ∀ R : ℝ, 1 ≤ R → ∀ η > 0, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q,
      M ≤ √n * infDist z (droplet Q)ᶜ →
        |concTrace Q (n * ρ) (ball z (R / √n)) - R ^ 2 * ρ * lap Q z| ≤ η ∧
          concTrace Q (n * ρ) (ball z (R / √n)) - concTraceSq Q (n * ρ) (ball z (R / √n)) ≤
            C * R + η := by sorry

end IsAdmissible

end WeightedFekete

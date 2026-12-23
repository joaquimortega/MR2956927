/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Asymptotics

/-!
# The equilibrium measure

Theorem 1.1 (2), which the paper quotes from Saff and Totik, and the properties of `Q̂` that are
recalled in the Appendix. No other result depends on this file. The potential is assumed to be
continuous as a function with values in `(-∞, +∞]`, that is, `e^{-Q}` is continuous.
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped Topology BoundedContinuousFunction

namespace WeightedFekete

/-- The equilibrium measure `dσ = 1_S ΔQ dA`, formula (1.1). -/
noncomputable def equilibriumMeasure (Q : ℂ → WithTop ℝ) : Measure ℂ :=
  (areaMeasure.restrict (droplet Q)).withDensity fun z ↦ ENNReal.ofReal (lap Q z)

namespace IsAdmissible

variable {Q : ℂ → WithTop ℝ}

/-- `Q̂` is continuous. -/
theorem continuous_equilibriumPotential (hQ : IsAdmissible Q) (hc : Continuous (expWeight Q 1)) :
    Continuous (equilibriumPotential Q) := by sorry

/-- The droplet is compact. -/
theorem isCompact_droplet (hQ : IsAdmissible Q) (hc : Continuous (expWeight Q 1)) :
    IsCompact (droplet Q) := by sorry

/-- The distributional Laplacian of `Q̂` is the equilibrium measure. -/
theorem integral_equilibriumPotential_mul_ddbar (hQ : IsAdmissible Q)
    (hc : Continuous (expWeight Q 1)) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hs : HasCompactSupport χ) : ∫ z, equilibriumPotential Q z * ddbar χ z ∂areaMeasure =
      ∫ z, χ z ∂equilibriumMeasure Q := by sorry

/-- **Theorem 1.1 (2)**: the normalized counting measures of the Fekete sets converge to the
equilibrium measure, which is a probability measure. -/
theorem theorem1_1_tendsto (hQ : IsAdmissible Q) (hc : Continuous (expWeight Q 1))
    {F : ℕ → Finset ℂ} (hF : ∀ n, IsFekete Q n (F n)) :
    equilibriumMeasure Q univ = 1 ∧ ∀ f : ℂ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ z ∈ F n, f z) atTop
        (𝓝 (∫ z, f z ∂equilibriumMeasure Q)) := by sorry

end IsAdmissible

end WeightedFekete

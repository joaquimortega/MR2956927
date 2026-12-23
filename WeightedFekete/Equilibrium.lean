/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Asymptotics
public import WeightedFekete.Damping

/-!
# The equilibrium measure

Theorem 1.1 (2), which the paper quotes from Saff and Totik, and the properties of `Q̂` that are
recalled in the Appendix. No other result depends on this file.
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

/-- `Q̂` is of class `C¹` and its gradient is Lipschitz: property (i) of the Appendix. -/
theorem exists_lipschitzWith_fderiv (hQ : IsAdmissible Q) :
    Differentiable ℝ (equilibriumPotential Q) ∧
      ∃ K, LipschitzWith K (fderiv ℝ (equilibriumPotential Q)) := by sorry

/-- `Q̂` is harmonic off the droplet: property (ii) of the Appendix. -/
theorem harmonicOnNhd_equilibriumPotential (hQ : IsAdmissible Q) :
    InnerProductSpace.HarmonicOnNhd (equilibriumPotential Q) (droplet Q)ᶜ := by sorry

/-- The distributional Laplacian of `Q̂` is the equilibrium measure. -/
theorem integral_equilibriumPotential_mul_ddbar (hQ : IsAdmissible Q) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hs : HasCompactSupport χ) :
    ∫ z, equilibriumPotential Q z * ddbar χ z ∂areaMeasure =
      ∫ z, χ z ∂equilibriumMeasure Q := by sorry

/-- **Theorem 1.1 (2)**: the normalized counting measures of the Fekete sets converge to the
equilibrium measure, which is a probability measure. -/
theorem theorem1_1_tendsto (hQ : IsAdmissible Q)
    {F : ℕ → Finset ℂ} (hF : ∀ n, IsFekete Q n (F n)) :
    equilibriumMeasure Q univ = 1 ∧ ∀ f : ℂ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ z ∈ F n, f z) atTop
        (𝓝 (∫ z, f z ∂equilibriumMeasure Q)) := by sorry

end IsAdmissible

end WeightedFekete

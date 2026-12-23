/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Defs

/-!
# Subharmonic functions on the plane

Elementary facts on the class `IsSubharmonic`: maxima, logarithms of polynomials, the
Bernstein–Walsh inequality and approximation of a member of `SH_Q` by continuous members.
-/

public section

open MeasureTheory Metric Set Filter Bornology AnalysisToolkit
open scoped Topology

namespace WeightedFekete

variable {Q : ℂ → WithTop ℝ} {u v : ℂ → ℝ}

/-- Constants are subharmonic. -/
theorem isSubharmonic_const (c : ℝ) : IsSubharmonic fun _ ↦ c := by sorry

/-- The maximum of two subharmonic functions is subharmonic. -/
theorem IsSubharmonic.max (hu : IsSubharmonic u) (hv : IsSubharmonic v) :
    IsSubharmonic fun z ↦ max (u z) (v z) := by sorry

/-- A convex combination of subharmonic functions, up to a constant, is subharmonic. -/
theorem IsSubharmonic.combination (hu : IsSubharmonic u) (hv : IsSubharmonic v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) : IsSubharmonic fun z ↦ a * u z + b * v z + c := by sorry

/-- The truncated logarithm `max (a log |p|² + c, a log ε + c)` of a polynomial is subharmonic. -/
theorem isSubharmonic_log_max (p : Polynomial ℂ) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (c : ℝ) :
    IsSubharmonic fun z ↦ a * Real.log (max (‖p.eval z‖ ^ 2) ε) + c := by sorry

/-- A function of class `C²` with nonnegative Laplacian is subharmonic. -/
theorem isSubharmonic_of_ddbar_nonneg (hu : ContDiff ℝ 2 u) (h : ∀ z, 0 ≤ ddbar u z) :
    IsSubharmonic u := by sorry

/-- **Bernstein–Walsh inequality.** -/
theorem IsSubharmonic.le_add_log (hu : IsSubharmonic u) {C : ℝ}
    (hC : ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) {a : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ sphere a r, u z ≤ M) {z : ℂ} (hz : r ≤ ‖z - a‖) :
    u z ≤ M + Real.log (‖z - a‖ ^ 2 / r ^ 2) := by sorry

/-- A member of `SH_Q` is, up to `ε`, below a continuous member. -/
theorem exists_continuous_minorant (hlsc : LowerSemicontinuous Q)
    (hgrowth : ∀ A : ℝ, ∀ᶠ z in cobounded ℂ, ((A * Real.log (‖z‖ ^ 2) : ℝ) : WithTop ℝ) ≤ Q z)
    (hu : u ∈ subharmonicMinorants Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ subharmonicMinorants Q, Continuous v ∧ ∀ z, u z - ε ≤ v z := by sorry

end WeightedFekete

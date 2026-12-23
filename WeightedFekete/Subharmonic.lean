/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Defs
public import AnalysisToolkit.Weights.Mollifier
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-!
# Subharmonic functions on the plane

Elementary facts on the class `IsSubharmonic`: maxima, logarithms of polynomials, the
Bernstein–Walsh inequality, and regularization by the radial mollifier of the library.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Bornology AnalysisToolkit
open scoped Topology

namespace WeightedFekete

variable {Q : ℂ → WithTop ℝ} {u v : ℂ → ℝ}

/-- The regularization `∫ k_s(w - z) u(w) dw` of a function. -/
noncomputable def mollify (s : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ := ∫ w, mollifierKernel s (w - z) * u w

/-- A continuous function which is subharmonic in the local sense of Tau Ceti has the sub-mean value
property on all circles. -/
theorem isSubharmonic_of_subharmonicOn (hu : TauCeti.SubharmonicOn u univ) : IsSubharmonic u := by
  have hc : Continuous u := continuousOn_univ.1 hu.continuousOn
  refine ⟨hc.upperSemicontinuous, fun z r _ ↦ hc.continuousOn.circleIntegrable', fun z r hr ↦ ?_⟩
  obtain ⟨v, hv, hvc, hve⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := z) (r := r)
      (g := u) hc.continuousOn
  have h1 := (hu.mono (subset_univ (ball z r))).le_of_le_sphere hc.continuousOn hv hvc
    (fun x hx ↦ (hve hx).ge) z (by simp [hr.le])
  refine h1.trans_eq ?_
  have h2 : InnerProductSpace.HarmonicContOnCl v (ball z |r|) := by
    rw [abs_of_pos hr]
    exact ⟨hv, by rwa [closure_ball _ hr.ne']⟩
  rw [← h2.circleAverage_eq]
  exact Real.circleAverage_congr_sphere (by simpa [abs_of_pos hr] using hve)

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
    IsSubharmonic u :=
  isSubharmonic_of_subharmonicOn
    (hu.contDiffOn.subharmonicOn_of_laplacian_nonneg isOpen_univ fun x _ ↦ by
      have := h x
      unfold ddbar at this
      linarith)

/-- The Laplacian of a subharmonic function of class `C²` is nonnegative. -/
theorem IsSubharmonic.ddbar_nonneg (hu : IsSubharmonic u) (h : ContDiff ℝ 2 u) (z : ℂ) :
    0 ≤ ddbar u z := by sorry

/-- Translates of subharmonic functions are subharmonic. -/
theorem IsSubharmonic.comp_add_const (hu : IsSubharmonic u) (h : ℂ) :
    IsSubharmonic fun z ↦ u (z + h) := by sorry

/-- The regularization is smooth. -/
theorem IsSubharmonic.contDiff_mollify (hu : IsSubharmonic u) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify s u) := by sorry

/-- The regularization is subharmonic. -/
theorem IsSubharmonic.mollify (hu : IsSubharmonic u) {s : ℝ} (hs : 0 < s) :
    IsSubharmonic (mollify s u) := by sorry

/-- The regularization is larger than the function. -/
theorem IsSubharmonic.le_mollify (hu : IsSubharmonic u) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    u z ≤ WeightedFekete.mollify s u z := by sorry

/-- If `u ≤ Q + c` and `u ≤ log⁺ |z|² + C`, then the regularizations with small parameter are
`≤ Q + c + ε` on the whole plane. -/
theorem IsSubharmonic.eventually_mollify_le (hu : IsSubharmonic u) (hlsc : LowerSemicontinuous Q)
    (hgrowth : ∀ A : ℝ, ∀ᶠ z in cobounded ℂ, ((A * Real.log (‖z‖ ^ 2) : ℝ) : WithTop ℝ) ≤ Q z)
    (hg : ∃ C : ℝ, ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) {c : ℝ}
    (hle : ∀ z, (u z : WithTop ℝ) ≤ Q z + (c : WithTop ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z,
      (WeightedFekete.mollify s u z : WithTop ℝ) ≤ Q z + ((c + ε : ℝ) : WithTop ℝ) := by sorry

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

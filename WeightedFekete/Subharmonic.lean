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
import AnalysisToolkit.Complex.Wirtinger.Laplacian
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Subharmonic functions on the plane

Elementary facts on the class `IsSubharmonic`: maxima, logarithms of polynomials, the
Bernstein–Walsh inequality, and regularization by the radial mollifier of the library.

## Implementation notes

* A subharmonic function is only assumed upper semicontinuous and integrable on circles. Local
  integrability (`IsSubharmonic.locallyIntegrable`) follows from the sub-mean value property in
  polar coordinates: on a circle, the integral of `|u|` is at most `2π (2M - u(c))`.
* `IsSubharmonic.ddbar_nonneg` is proved by comparison rather than by the Taylor expansion of
  blueprint A2: if `Δu(z) < 0`, then `-(u + η |x - z|²)` is subharmonic on a disc around `z` for a
  small `η > 0`, so the circle averages of `u` are smaller than `u(z)`.
* In `IsSubharmonic.le_mollify` polar coordinates are applied to `u - u z`, so that the radial
  integrand is nonnegative.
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
theorem isSubharmonic_const (c : ℝ) : IsSubharmonic fun _ ↦ c := by
  refine ⟨upperSemicontinuous_const, fun z r _ ↦ circleIntegrable_const c z r, fun z r _ ↦ ?_⟩
  rw [Real.circleAverage_const]

/-- The maximum of two subharmonic functions is subharmonic. -/
theorem IsSubharmonic.max (hu : IsSubharmonic u) (hv : IsSubharmonic v) :
    IsSubharmonic fun z ↦ max (u z) (v z) := by
  have hint : ∀ z r, 0 < r → CircleIntegrable (fun z ↦ Max.max (u z) (v z)) z r :=
    fun z r hr ↦ by
      have h1 := intervalIntegrable_iff.1 (hu.circleIntegrable z r hr)
      have h2 := intervalIntegrable_iff.1 (hv.circleIntegrable z r hr)
      exact intervalIntegrable_iff.2 (Integrable.sup h1 h2)
  refine ⟨hu.upperSemicontinuous.sup hv.upperSemicontinuous, hint, fun z r hr ↦ max_le ?_ ?_⟩
  · exact (hu.le_circleAverage z r hr).trans <| Real.circleAverage_mono
      (hu.circleIntegrable z r hr) (hint z r hr) fun _ _ ↦ le_max_left _ _
  · exact (hv.le_circleAverage z r hr).trans <| Real.circleAverage_mono
      (hv.circleIntegrable z r hr) (hint z r hr) fun _ _ ↦ le_max_right _ _

/-- A convex combination of subharmonic functions, up to a constant, is subharmonic. -/
theorem IsSubharmonic.combination (hu : IsSubharmonic u) (hv : IsSubharmonic v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) : IsSubharmonic fun z ↦ a * u z + b * v z + c := by
  have husc : ∀ {f : ℂ → ℝ} {t : ℝ}, UpperSemicontinuous f → 0 ≤ t →
      UpperSemicontinuous fun z ↦ t * f z := fun hf ht ↦
    (continuous_const.mul continuous_id).comp_upperSemicontinuous hf
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h ht
  have hau : ∀ z r, 0 < r → CircleIntegrable (fun z ↦ a * u z) z r := fun z r hr ↦
    (hu.circleIntegrable z r hr).const_smul (a := a)
  have hbv : ∀ z r, 0 < r → CircleIntegrable (fun z ↦ b * v z) z r := fun z r hr ↦
    (hv.circleIntegrable z r hr).const_smul (a := b)
  refine ⟨((husc hu.upperSemicontinuous ha).add (husc hv.upperSemicontinuous hb)).add
    upperSemicontinuous_const, fun z r hr ↦ ((hau z r hr).add (hbv z r hr)).add
    (circleIntegrable_const c z r), fun z r hr ↦ ?_⟩
  have h : Real.circleAverage (fun z ↦ a * u z + b * v z + c) z r =
      a * Real.circleAverage u z r + b * Real.circleAverage v z r + c := by
    have hab : CircleIntegrable (fun z ↦ a * u z + b * v z) z r := (hau z r hr).add (hbv z r hr)
    rw [Real.circleAverage_fun_add hab (circleIntegrable_const c z r),
      Real.circleAverage_fun_add (hau z r hr) (hbv z r hr), Real.circleAverage_const]
    simp only [← smul_eq_mul, Real.circleAverage_fun_smul]
  rw [h]
  gcongr
  · exact hu.le_circleAverage z r hr
  · exact hv.le_circleAverage z r hr

/-- `log |p(z)|²` is at most the circle average of `log max (|p|², ε)` if `p(z) ≠ 0`. -/
private theorem le_circleAverage_log_max (p : Polynomial ℂ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : p.eval z ≠ 0) :
    Real.log (‖p.eval z‖ ^ 2) ≤
      Real.circleAverage (fun x ↦ Real.log (Max.max (‖p.eval x‖ ^ 2) ε)) z r := by
  have han : AnalyticOnNhd ℂ (fun x ↦ p.eval x) (closedBall z |r|) := fun x _ ↦ by
    simpa using AnalyticOnNhd.eval_polynomial p x (mem_univ x)
  have hJ := han.circleAverage_log_norm (c := z) (R := r) hz
  have hsum : 0 ≤ ∑ᶠ x, MeromorphicOn.divisor (fun x ↦ p.eval x) (closedBall z |r|) x *
      Real.log (r * ‖z - x‖⁻¹) := by
    refine finsum_nonneg fun x ↦ ?_
    by_cases hx : x ∈ closedBall z |r|
    swap
    · simp [hx]
    rcases eq_or_ne x z with rfl | hxz
    · simp
    refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han x)
      (Real.log_nonneg ?_)
    rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hxz.symm))]
    rwa [mem_closedBall, dist_comm, dist_eq_norm, abs_of_pos hr] at hx
  have hle : Real.log ‖p.eval z‖ ≤ Real.circleAverage (fun x ↦ Real.log ‖p.eval x‖) z r := by
    rw [hJ]
    exact le_add_of_nonneg_left hsum
  have hi : CircleIntegrable (fun x ↦ Real.log ‖p.eval x‖) z r :=
    (han.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have h2 : Real.circleAverage (fun x ↦ (2 : ℝ) * Real.log ‖p.eval x‖) z r =
      2 * Real.circleAverage (fun x ↦ Real.log ‖p.eval x‖) z r := by
    simp only [← smul_eq_mul, Real.circleAverage_fun_smul]
  rw [Real.log_pow, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left hle zero_le_two).trans (h2.symm.trans_le ?_)
  have hp : p ≠ 0 := fun h ↦ hz (by simp [h])
  have hcount : (circleMap z r ⁻¹' {x | p.eval x = 0}).Countable :=
    (Polynomial.finite_setOfPred_isRoot hp).countable.preimage_circleMap z hr.ne'
  have hlog : Continuous fun x ↦ Real.log (Max.max (‖p.eval x‖ ^ 2) ε) :=
    ((p.continuous.norm.pow 2).max continuous_const).log fun x ↦
      (lt_max_of_lt_right hε).ne'
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_ae Real.two_pi_pos.le (hi.const_smul (a := (2 : ℝ)))
    (hlog.continuousOn.circleIntegrable' (c := z) (R := r)) ?_
  filter_upwards [hcount.ae_notMem volume] with θ hθ
  have hne : p.eval (circleMap z r θ) ≠ 0 := hθ
  have h3 : (2 : ℝ) * Real.log ‖p.eval (circleMap z r θ)‖ =
      Real.log (‖p.eval (circleMap z r θ)‖ ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
  exact h3.trans_le (Real.log_le_log (pow_pos (norm_pos_iff.2 hne) 2) (le_max_left _ _))

/-- The truncated logarithm `max (a log |p|² + c, a log ε + c)` of a polynomial is subharmonic. -/
theorem isSubharmonic_log_max (p : Polynomial ℂ) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (c : ℝ) :
    IsSubharmonic fun z ↦ a * Real.log (max (‖p.eval z‖ ^ 2) ε) + c := by
  set f : ℂ → ℝ := fun z ↦ a * Real.log (Max.max (‖p.eval z‖ ^ 2) ε) + c with hf
  have hpos : ∀ z, 0 < Max.max (‖p.eval z‖ ^ 2) ε := fun z ↦ lt_max_of_lt_right hε
  have hlog : Continuous fun z ↦ Real.log (Max.max (‖p.eval z‖ ^ 2) ε) :=
    ((p.continuous.norm.pow 2).max continuous_const).log fun z ↦ (hpos z).ne'
  have hfc : Continuous f := (continuous_const.mul hlog).add continuous_const
  refine ⟨hfc.upperSemicontinuous, fun z r _ ↦ hfc.continuousOn.circleIntegrable',
    fun z r hr ↦ ?_⟩
  have hfi : CircleIntegrable f z r := hfc.continuousOn.circleIntegrable'
  rcases le_or_gt (‖p.eval z‖ ^ 2) ε with h | h
  · rw [← Real.circleAverage_const (f z) z r]
    refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hfi fun x _ ↦ ?_
    simp only [hf, max_eq_right h]
    gcongr
    exact le_max_right _ _
  have hz : p.eval z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at h
    exact absurd h (by simpa using hε.le)
  have hmean := le_circleAverage_log_max p hε hr hz
  have h2 : Real.circleAverage f z r =
      a * Real.circleAverage (fun x ↦ Real.log (Max.max (‖p.eval x‖ ^ 2) ε)) z r + c := by
    have hi : CircleIntegrable (fun x ↦ a * Real.log (Max.max (‖p.eval x‖ ^ 2) ε)) z r :=
      (continuous_const.mul hlog).continuousOn.circleIntegrable'
    rw [hf, Real.circleAverage_fun_add hi (circleIntegrable_const c z r), Real.circleAverage_const]
    simp only [← smul_eq_mul, Real.circleAverage_fun_smul]
  rw [h2, hf]
  simp only [max_eq_left h.le]
  gcongr

/-- A function of class `C²` with nonnegative Laplacian is subharmonic. -/
theorem isSubharmonic_of_ddbar_nonneg (hu : ContDiff ℝ 2 u) (h : ∀ z, 0 ≤ ddbar u z) :
    IsSubharmonic u :=
  isSubharmonic_of_subharmonicOn
    (hu.contDiffOn.subharmonicOn_of_laplacian_nonneg isOpen_univ fun x _ ↦ by
      have := h x
      unfold ddbar at this
      linarith)

/-- A continuous function which is subharmonic on a disc lies at the centre below its average on
the boundary circle. -/
private theorem le_circleAverage_of_subharmonicOn_ball {f : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : Continuous f) (hf : TauCeti.SubharmonicOn f (ball c r)) :
    f c ≤ Real.circleAverage f c r := by
  obtain ⟨v, hv, hvc, hve⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := c) (r := r)
      (g := f) hc.continuousOn
  have h1 := hf.le_of_le_sphere hc.continuousOn hv hvc (fun x hx ↦ (hve hx).ge) c (by simp [hr.le])
  refine h1.trans_eq ?_
  have h2 : InnerProductSpace.HarmonicContOnCl v (ball c |r|) := by
    rw [abs_of_pos hr]
    exact ⟨hv, by rwa [closure_ball _ hr.ne']⟩
  rw [← h2.circleAverage_eq]
  exact Real.circleAverage_congr_sphere (by simpa [abs_of_pos hr] using hve)

/-- The Laplacian of `|x - z|²` is `4`. -/
private theorem laplacian_norm_sub_sq (z x : ℂ) :
    Laplacian.laplacian (fun y : ℂ ↦ ‖y - z‖ ^ 2) x = 4 := by
  have h : Laplacian.laplacian (fun y : ℂ ↦ ‖y - z‖ ^ 2) x =
      (Laplacian.laplacian (fun y : ℂ ↦ ‖y‖ ^ 2) : ℂ → ℝ) (x - z) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    rw [iteratedFDeriv_comp_sub (f := fun y : ℂ ↦ ‖y‖ ^ 2)]
  have h1 := ddbar_const_mul_norm_sq 1 (x - z)
  simp only [ddbar, one_mul] at h1
  rw [h]
  linarith

/-- The Laplacian of a subharmonic function of class `C²` is nonnegative. -/
theorem IsSubharmonic.ddbar_nonneg (hu : IsSubharmonic u) (h : ContDiff ℝ 2 u) (z : ℂ) :
    0 ≤ ddbar u z := by
  by_contra! hneg
  unfold ddbar at hneg
  set L := Laplacian.laplacian u z with hL
  have : L < 0 := by linarith
  have hcont : Continuous (Laplacian.laplacian u) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have h2 := h.continuous_iteratedFDeriv (m := 2) le_rfl
    exact (continuous_eval_const _ |>.comp h2).add (continuous_eval_const _ |>.comp h2)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.continuousAt.eventually_lt_const (show Laplacian.laplacian u z < L / 2 by
      rw [← hL]; linarith))
  set η := -L / 8 with hη
  have hη0 : 0 < η := by linarith
  set q : ℂ → ℝ := fun y ↦ ‖y - z‖ ^ 2
  have hq : ContDiff ℝ 2 q := (contDiff_id.sub contDiff_const).norm_sq ℝ
  set f : ℂ → ℝ := -(u + η • q) with hf
  have hfc : ContDiff ℝ 2 f := (h.add (hq.const_smul η)).neg
  have hsub : TauCeti.SubharmonicOn f (ball z (r / 2)) := by
    refine hfc.contDiffOn.subharmonicOn_of_laplacian_nonneg isOpen_ball fun x hx ↦ ?_
    have hx' := hball x (ball_subset_ball (half_le_self hr.le) hx)
    have h1 : Laplacian.laplacian f x = -(Laplacian.laplacian u x + η * 4) := by
      have h2 : ContDiffAt ℝ 2 (η • q) x := (hq.const_smul η).contDiffAt
      rw [hf, InnerProductSpace.laplacian_neg, Pi.neg_apply,
        h.contDiffAt.laplacian_add h2,
        InnerProductSpace.laplacian_smul η hq.contDiffAt, smul_eq_mul,
        laplacian_norm_sub_sq]
    rw [h1]
    linarith
  have hr2 : 0 < r / 2 := half_pos hr
  have h1 := le_circleAverage_of_subharmonicOn_ball hr2 hfc.continuous hsub
  have hui := hu.circleIntegrable z (r / 2) hr2
  have h2 : Real.circleAverage f z (r / 2) =
      -(Real.circleAverage u z (r / 2) + η * (r / 2) ^ 2) := by
    have h3 : Real.circleAverage f z (r / 2) =
        Real.circleAverage (fun x ↦ (-1 : ℝ) • (u x + η * (r / 2) ^ 2)) z (r / 2) := by
      refine Real.circleAverage_congr_sphere fun x hx ↦ ?_
      rw [mem_sphere, dist_eq_norm, abs_of_pos hr2] at hx
      simp [hf, q, hx]
    rw [h3, Real.circleAverage_fun_smul,
      Real.circleAverage_fun_add hui (circleIntegrable_const _ _ _), Real.circleAverage_const]
    simp
  have h4 : f z = -u z := by simp [hf, q]
  rw [h2, h4] at h1
  have h5 := hu.le_circleAverage z (r / 2) hr2
  have h6 : 0 < η * (r / 2) ^ 2 := by positivity
  linarith

/-- Translates of subharmonic functions are subharmonic. -/
theorem IsSubharmonic.comp_add_const (hu : IsSubharmonic u) (h : ℂ) :
    IsSubharmonic fun z ↦ u (z + h) := by
  have hc : ∀ z r, (fun θ ↦ u (circleMap z r θ + h)) = fun θ ↦ u (circleMap (z + h) r θ) :=
    fun z r ↦ by
      funext θ
      simp only [circleMap, add_right_comm]
  refine ⟨hu.upperSemicontinuous.comp (continuous_add_const h), fun z r hr ↦ ?_, fun z r hr ↦ ?_⟩
  · unfold CircleIntegrable
    rw [hc]
    exact hu.circleIntegrable (z + h) r hr
  · have : Real.circleAverage (fun z ↦ u (z + h)) z r = Real.circleAverage u (z + h) r := by
      simp only [Real.circleAverage_def, hc]
    rw [this]
    exact hu.le_circleAverage (z + h) r hr

/-- A subharmonic function is bounded above on compact sets. -/
theorem IsSubharmonic.bddAbove_image (hu : IsSubharmonic u) {K : Set ℂ} (hK : IsCompact K) :
    BddAbove (u '' K) :=
  (hu.upperSemicontinuous.upperSemicontinuousOn K).bddAbove_of_isCompact hK

/-- The integral of `|u|` over a circle is controlled by an upper bound of `u` on the circle and
the value of `u` at the centre. -/
private theorem IsSubharmonic.lintegral_circleMap_le (hu : IsSubharmonic u) {c : ℂ} {r M : ℝ}
    (hr : 0 < r) (hM0 : 0 ≤ M) (hM : ∀ x ∈ sphere c r, u x ≤ M) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal |u (circleMap c r θ)| ≤
      ENNReal.ofReal (2 * Real.pi * (2 * M - u c)) := by
  have hi : IntegrableOn (fun θ ↦ u (circleMap c r θ)) (Ioc 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1
      (hu.circleIntegrable c r hr)
  have hc : IntegrableOn (fun _ : ℝ ↦ 2 * M) (Ioc 0 (2 * Real.pi)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ θ in Ioc 0 (2 * Real.pi), |u (circleMap c r θ)| ≤
      ∫ θ in Ioc 0 (2 * Real.pi), (2 * M - u (circleMap c r θ)) := by
    refine integral_mono hi.abs (hc.sub hi) fun θ ↦ ?_
    have := hM _ (circleMap_mem_sphere c hr.le θ)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : u c ≤ (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), u (circleMap c r θ) := by
    have := hu.le_circleAverage c r hr
    rwa [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le] at this
  rw [le_inv_mul_iff₀ Real.two_pi_pos] at h2
  rw [integral_sub hc hi, setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le,
    sub_zero, smul_eq_mul] at h1
  linarith

/-- A subharmonic function is integrable on every disc. -/
theorem IsSubharmonic.integrableOn_ball (hu : IsSubharmonic u) (c : ℂ) (R : ℝ) :
    IntegrableOn u (ball c R) := by
  have hm : Measurable u := hu.upperSemicontinuous.measurable
  obtain ⟨M, hM⟩ := hu.bddAbove_image (isCompact_closedBall c R)
  set M' := Max.max M 0
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  rw [setLIntegral_ball_eq_lintegral_circleMap c R (by fun_prop)]
  have hb : ∀ s ∈ Ioo (0 : ℝ) R, ENNReal.ofReal s *
      (∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal |u (circleMap c s θ)|) ≤
        ENNReal.ofReal R * ENNReal.ofReal (2 * Real.pi * (2 * M' - u c)) := by
    intro s hs
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal hs.2.le)
      (hu.lintegral_circleMap_le hs.1 (le_max_right _ _) fun x hx ↦ ?_)
    exact (hM (mem_image_of_mem u (sphere_subset_closedBall.trans
      (closedBall_subset_closedBall hs.2.le) hx))).trans (le_max_left _ _)
  refine (setLIntegral_mono measurable_const hb).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    measure_Ioo_lt_top

/-- A subharmonic function is locally integrable. -/
theorem IsSubharmonic.locallyIntegrable (hu : IsSubharmonic u) : LocallyIntegrable u := fun x ↦
  ⟨ball x 1, ball_mem_nhds x one_pos, hu.integrableOn_ball x 1⟩

/-- A subharmonic function is integrable on every compact set. -/
private theorem IsSubharmonic.integrableOn_closedBall (hu : IsSubharmonic u) (c : ℂ) (R : ℝ) :
    IntegrableOn u (closedBall c R) :=
  hu.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall c R)

/-- The mollifier is radial. -/
private theorem mollifierKernel_eq_of_norm_eq (s : ℝ) {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    mollifierKernel s x = mollifierKernel s y := by
  simp only [mollifierKernel, averagingKernel, radialKernel, h]

private theorem integrable_mollify_integrand (hu : IsSubharmonic u) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Integrable fun w ↦ mollifierKernel s (w - z) * u w :=
  integrable_mollifierKernel_mul hs le_rfl (hu.integrableOn_closedBall z s)

private theorem integrable_mollifierKernel_sub {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Integrable fun w ↦ mollifierKernel s (w - z) :=
  ((contDiff_mollifierKernel s).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierKernel hs)).comp_sub_right z

/-- A regularization is bounded by the bounds of the function on the disc of radius `s`. -/
private theorem mollify_le_of_forall (hu : IsSubharmonic u) {s M : ℝ} (hs : 0 < s) {z : ℂ}
    (hM : ∀ w ∈ closedBall z s, u w ≤ M) : mollify s u z ≤ M := by
  have h : mollify s u z ≤ ∫ w, mollifierKernel s (w - z) * M := by
    refine integral_mono (integrable_mollify_integrand hu hs z)
      ((integrable_mollifierKernel_sub hs z).mul_const M) fun w ↦ ?_
    rcases le_or_gt ‖w - z‖ s with hw | hw
    · exact mul_le_mul_of_nonneg_left (hM w (by rwa [mem_closedBall, dist_eq_norm]))
        (mollifierKernel_nonneg hs _)
    · simp [mollifierKernel_eq_zero hs hw.le]
  rwa [integral_mul_const, integral_mollifierKernel_sub hs, one_mul] at h

/-- The regularization is smooth. -/
theorem IsSubharmonic.contDiff_mollify (hu : IsSubharmonic u) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify s u) := by
  have h : WeightedFekete.mollify s u =
      convolution u (mollifierKernel s) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext z
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [mul_comm, mollifierKernel_eq_of_norm_eq s (norm_sub_rev w z)]
  rw [h]
  exact (hasCompactSupport_mollifierKernel hs).contDiff_convolution_right _ hu.locallyIntegrable
    (contDiff_mollifierKernel s)

/-- The integrability which is needed to exchange the regularization and the circle average. -/
private theorem integrable_mollifier_circle (hu : IsSubharmonic u) {s : ℝ} (hs : 0 < s) (z : ℂ)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun q : ℝ × ℂ ↦ mollifierKernel s q.2 * u (circleMap z r q.1 + q.2))
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hm : Measurable u := hu.upperSemicontinuous.measurable
  have hk : Continuous (mollifierKernel s) := (contDiff_mollifierKernel s).continuous
  set G : ℝ × ℂ → ℝ := fun q ↦ mollifierKernel s (q.2 - circleMap z r q.1) * u q.2 with hGdef
  have hG : Integrable G (μ.prod volume) := by
    have hbound : Integrable (fun q : ℝ × ℂ ↦
        4 / (Real.pi * s ^ 2) * (closedBall z (r + s)).indicator (fun w ↦ |u w|) q.2)
        (μ.prod volume) := by
      refine (Integrable.comp_snd ?_ μ).const_mul _
      exact (integrable_indicator_iff measurableSet_closedBall).2
        (hu.integrableOn_closedBall z (r + s)).abs
    refine hbound.mono' ?_ (ae_of_all _ fun q ↦ ?_)
    · exact ((hk.comp (continuous_snd.sub ((continuous_circleMap z r).comp
        continuous_fst))).measurable.mul (hm.comp measurable_snd)).aestronglyMeasurable
    rw [hGdef, norm_mul, Real.norm_of_nonneg (mollifierKernel_nonneg hs _), Real.norm_eq_abs]
    rcases le_or_gt s ‖q.2 - circleMap z r q.1‖ with h | h
    · rw [mollifierKernel_eq_zero hs h, zero_mul]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
    have hmem : q.2 ∈ closedBall z (r + s) := by
      have h1 : dist (circleMap z r q.1) z = r := mem_sphere.1 (circleMap_mem_sphere z hr.le q.1)
      rw [mem_closedBall]
      refine (dist_triangle _ (circleMap z r q.1) _).trans ?_
      rw [h1, dist_eq_norm]
      linarith
    rw [indicator_of_mem hmem]
    refine mul_le_mul_of_nonneg_right ((mollifierKernel_le_indicator hs _).trans
      (mul_le_of_le_one_right (by positivity) ?_)) (abs_nonneg _)
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  have hshear : MeasurePreserving (fun q : ℝ × ℂ ↦ (q.1, circleMap z r q.1 + q.2))
      (μ.prod volume) (μ.prod volume) := by
    refine (MeasurePreserving.id μ).skew_product (g := fun θ h ↦ circleMap z r θ + h) ?_
      (ae_of_all _ fun θ ↦ (measurePreserving_add_left volume _).map_eq)
    exact (((continuous_circleMap z r).comp continuous_fst).add continuous_snd).measurable
  refine (hshear.integrable_comp_of_integrable hG).congr (ae_of_all _ fun q ↦ ?_)
  simp only [Function.comp, hGdef, add_sub_cancel_left]

/-- The regularization is subharmonic. -/
theorem IsSubharmonic.mollify (hu : IsSubharmonic u) {s : ℝ} (hs : 0 < s) :
    IsSubharmonic (mollify s u) := by
  have hc : Continuous (WeightedFekete.mollify s u) := (hu.contDiff_mollify hs).continuous
  refine ⟨hc.upperSemicontinuous, fun z r _ ↦ hc.continuousOn.circleIntegrable', fun z r hr ↦ ?_⟩
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi)) with hμ
  set F : ℝ × ℂ → ℝ := fun q ↦ mollifierKernel s q.2 * u (circleMap z r q.1 + q.2)
  have hF : Integrable F (μ.prod volume) := integrable_mollifier_circle hu hs z hr
  have hav : ∀ h, (2 * Real.pi)⁻¹ * ∫ θ, F (θ, h) ∂μ =
      mollifierKernel s h * Real.circleAverage u (z + h) r := by
    intro h
    have : ∀ θ, circleMap z r θ + h = circleMap (z + h) r θ := fun θ ↦ by
      simp only [circleMap, add_right_comm]
    simp only [F, this]
    rw [integral_const_mul, Real.circleAverage_def, hμ,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul, mul_left_comm]
  have htr : ∀ x, WeightedFekete.mollify s u x = ∫ h, mollifierKernel s h * u (x + h) := by
    intro x
    rw [WeightedFekete.mollify, ← integral_add_left_eq_self _ x]
    simp only [add_sub_cancel_left]
  have hswap : Real.circleAverage (WeightedFekete.mollify s u) z r =
      ∫ h, mollifierKernel s h * Real.circleAverage u (z + h) r := by
    simp_rw [← hav]
    rw [integral_const_mul, ← integral_integral_swap (f := fun θ h ↦ F (θ, h)) hF,
      Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
    simp only [htr, F, hμ]
  have hint : Integrable fun h ↦ mollifierKernel s h * Real.circleAverage u (z + h) r := by
    simp_rw [← hav]
    exact hF.integral_prod_right.const_mul _
  have hint0 : Integrable fun h ↦ mollifierKernel s h * u (z + h) := by
    refine ((integrable_mollify_integrand hu hs z).comp_add_left z).congr (ae_of_all _ fun h ↦ ?_)
    simp only [add_sub_cancel_left]
  rw [hswap, htr]
  exact integral_mono hint0 hint fun h ↦ mul_le_mul_of_nonneg_left
    (hu.le_circleAverage (z + h) r hr) (mollifierKernel_nonneg hs _)

/-- The regularization is larger than the function. -/
theorem IsSubharmonic.le_mollify (hu : IsSubharmonic u) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    u z ≤ WeightedFekete.mollify s u z := by
  have hf : Integrable fun w ↦ mollifierKernel s (w - z) * (u w - u z) := by
    simp_rw [mul_sub]
    exact (integrable_mollify_integrand hu hs z).sub
      ((integrable_mollifierKernel_sub hs z).mul_const _)
  have h0 : 0 ≤ ∫ w, mollifierKernel s (w - z) * (u w - u z) := by
    rw [integral_eq_integral_circleAverage z hf]
    refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1 : Real.circleAverage (fun w ↦ mollifierKernel s (w - z) * (u w - u z)) z t =
        mollifierKernel s t * (Real.circleAverage u z t - u z) := by
      rw [Real.circleAverage_congr_sphere
        (f₂ := fun w ↦ mollifierKernel s t • (u w - u z))]
      · rw [Real.circleAverage_fun_smul, smul_eq_mul, Real.circleAverage_fun_sub
          (hu.circleIntegrable z t ht) (circleIntegrable_const _ _ _), Real.circleAverage_const]
      · intro w hw
        rw [mem_sphere, dist_eq_norm, abs_of_pos ht] at hw
        simp only [smul_eq_mul]
        rw [mollifierKernel_eq_of_norm_eq s (x := w - z) (y := t)
          (by rw [hw, Complex.norm_of_nonneg ht.le])]
    rw [h1, smul_eq_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (mollifierKernel_nonneg hs _)
      (sub_nonneg.2 (hu.le_circleAverage z t ht)))
  simp_rw [mul_sub] at h0
  rw [integral_sub (integrable_mollify_integrand hu hs z)
    ((integrable_mollifierKernel_sub hs z).mul_const _), integral_mul_const,
    integral_mollifierKernel_sub hs, one_mul] at h0
  exact sub_nonneg.1 h0

/-- `log⁺ |w|² ≤ log⁺ |z|² + log 4` if `|w - z| ≤ 1`. -/
private theorem posLog_norm_sq_le {w z : ℂ} (h : ‖w - z‖ ≤ 1) :
    Real.posLog (‖w‖ ^ 2) ≤ Real.posLog (‖z‖ ^ 2) + Real.log 4 := by
  have hw : ‖w‖ ≤ ‖z‖ + 1 := by linarith [norm_le_norm_add_norm_sub' w z]
  have h1 : ‖w‖ ^ 2 ≤ 4 * Max.max 1 (‖z‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg w) hw 2
    nlinarith [sq_nonneg (‖z‖ - 1), le_max_left 1 (‖z‖ ^ 2), le_max_right 1 (‖z‖ ^ 2)]
  have h4 : Real.posLog 4 = Real.log 4 := Real.posLog_eq_log (by norm_num)
  have h2 : Real.posLog (Max.max 1 (‖z‖ ^ 2)) = Real.posLog (‖z‖ ^ 2) := by
    rcases le_total (‖z‖ ^ 2) 1 with h | h
    · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff,
        abs_of_nonneg (sq_nonneg _)]
      exact h
    · rw [max_eq_right h]
  rw [add_comm, ← h4, ← h2]
  exact (Real.posLog_le_posLog (by linarith [sq_nonneg ‖w‖]) h1).trans (Real.posLog_mul)

/-- If `u ≤ Q + c` and `u ≤ log⁺ |z|² + C`, then the regularizations with small parameter are
`≤ Q + c + ε` on the whole plane. -/
theorem IsSubharmonic.eventually_mollify_le (hu : IsSubharmonic u) (hlsc : LowerSemicontinuous Q)
    (hgrowth : ∀ A : ℝ, ∀ᶠ z in cobounded ℂ, ((A * Real.log (‖z‖ ^ 2) : ℝ) : WithTop ℝ) ≤ Q z)
    (hg : ∃ C : ℝ, ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) {c : ℝ}
    (hle : ∀ z, (u z : WithTop ℝ) ≤ Q z + (c : WithTop ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z,
      (WeightedFekete.mollify s u z : WithTop ℝ) ≤ Q z + ((c + ε : ℝ) : WithTop ℝ) := by
  obtain ⟨C, hC⟩ := hg
  -- far from the origin, use the growth of `Q`
  have hfar : ∀ᶠ z in cobounded ℂ, ∀ s, 0 < s → s ≤ 1 →
      (WeightedFekete.mollify s u z : WithTop ℝ) ≤ Q z + ((c + ε : ℝ) : WithTop ℝ) := by
    have hlog : Tendsto (fun z : ℂ ↦ Real.log (‖z‖ ^ 2)) (cobounded ℂ) atTop :=
      Real.tendsto_log_atTop.comp
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
    filter_upwards [hgrowth 2, hlog.eventually_ge_atTop (Real.log 4 + C - c - ε),
      tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z h1 h2 h3 s hs hs1
    have hm : WeightedFekete.mollify s u z ≤ Real.posLog (‖z‖ ^ 2) + Real.log 4 + C :=
      mollify_le_of_forall hu hs fun w hw ↦ (hC w).trans <| by
        gcongr
        exact posLog_norm_sq_le (by
          rw [mem_closedBall, dist_eq_norm] at hw
          exact hw.trans hs1)
    have hp : Real.posLog (‖z‖ ^ 2) = Real.log (‖z‖ ^ 2) :=
      Real.posLog_eq_log (by rw [abs_of_nonneg (sq_nonneg _)]; exact one_le_pow₀ h3)
    have hle' : WeightedFekete.mollify s u z ≤ 2 * Real.log (‖z‖ ^ 2) + (c + ε) := by linarith
    refine (WithTop.coe_le_coe.2 hle').trans ?_
    rw [WithTop.coe_add]
    gcongr
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 hfar
  -- on a disc, use the semicontinuity of `u` and `Q` and compactness
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) R, 0 < s →
      (WeightedFekete.mollify s u z : WithTop ℝ) ≤ Q z + ((c + ε : ℝ) : WithTop ℝ) := by
    refine (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have h1 : ∀ᶠ w in 𝓝 y, u w < u y + ε / 2 :=
      hu.upperSemicontinuous y _ (by linarith)
    obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1 h1
    have h2 : ((u y - c - ε / 2 : ℝ) : WithTop ℝ) < Q y := by
      have := hle y
      cases hQ : Q y with
      | top => exact WithTop.coe_lt_top _
      | coe q =>
        rw [hQ, ← WithTop.coe_add, WithTop.coe_le_coe] at this
        exact WithTop.coe_lt_coe.2 (by linarith)
    have h3 := hlsc y _ h2
    have h4 : ∀ᶠ q : ℝ × ℂ in 𝓝 (0, y), q.1 < δ / 2 ∧ dist q.2 y < δ / 2 :=
      (continuous_fst.continuousAt.eventually_lt_const (by simpa using half_pos hδ)).and
        ((continuous_snd.dist continuous_const).continuousAt.eventually_lt_const
          (by simpa using half_pos hδ))
    filter_upwards [h4, continuous_snd.continuousAt.eventually h3] with q hq hQ hs
    have hm : WeightedFekete.mollify q.1 u q.2 ≤ u y + ε / 2 := by
      refine mollify_le_of_forall hu hs fun w hw ↦ (hδu ?_).le
      rw [mem_closedBall] at hw
      linarith [dist_triangle w q.2 y, hq.1, hq.2]
    cases hQq : Q q.2 with
    | top => simp
    | coe t =>
      rw [hQq] at hQ
      replace hQ : u y - c - ε / 2 < t := WithTop.coe_lt_coe.1 hQ
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds one_pos)] with s h1 (h2 : 0 < s) h3 z
  rcases le_or_gt ‖z‖ R with hz | hz
  · exact h1 z (by simpa using hz) h2
  · exact hR hz.le s h2 h3

/-- On a circle around `c` there is a point at distance `|c - a| + ρ` from `a`. -/
private theorem exists_norm_circleMap_sub_eq (c a : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ θ ∈ Ioc 0 (2 * Real.pi), ‖circleMap c ρ θ - a‖ = ‖c - a‖ + ρ := by
  have h : ∀ θ : ℝ, Complex.exp (θ * Complex.I) = Complex.exp ((c - a).arg * Complex.I) →
      ‖circleMap c ρ θ - a‖ = ‖c - a‖ + ρ := by
    intro θ hθ
    have h1 : circleMap c ρ θ - a =
        ((‖c - a‖ + ρ : ℝ) : ℂ) * Complex.exp ((c - a).arg * Complex.I) := by
      rw [circleMap, hθ, Complex.ofReal_add, add_mul, Complex.norm_mul_exp_arg_mul_I]
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (add_nonneg (norm_nonneg _) hρ)]
  have h1 := Complex.neg_pi_lt_arg (c - a)
  have h2 := Complex.arg_le_pi (c - a)
  have hπ := Real.pi_pos
  by_cases h0 : 0 < (c - a).arg
  · exact ⟨_, ⟨h0, by linarith⟩, h _ rfl⟩
  · refine ⟨(c - a).arg + 2 * Real.pi, ⟨by linarith, by linarith [not_lt.1 h0]⟩, h _ ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The average of a subharmonic function minus a multiple of `log (|x - a|² / r²)` on a small
circle far from `a` is at least its value at the centre. -/
private theorem IsSubharmonic.sub_log_le_circleAverage (hu : IsSubharmonic u) {a c : ℂ}
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hc : ρ < ‖c - a‖) (κ M : ℝ) :
    CircleIntegrable (fun x ↦ u x - M - κ * Real.log (‖x - a‖ ^ 2 / r ^ 2)) c ρ ∧
      u c - M - κ * Real.log (‖c - a‖ ^ 2 / r ^ 2) ≤
        Real.circleAverage (fun x ↦ u x - M - κ * Real.log (‖x - a‖ ^ 2 / r ^ 2)) c ρ := by
  have hlog : ∀ x : ℂ, x ≠ a → κ * Real.log (‖x - a‖ ^ 2 / r ^ 2) =
      2 * κ * Real.log ‖x - a‖ - 2 * κ * Real.log r := by
    intro x hx
    rw [Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx)))
      (pow_ne_zero 2 hr.ne'), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hne : ∀ x ∈ sphere c |ρ|, x ≠ a := by
    rintro x hx rfl
    rw [mem_sphere, dist_comm, dist_eq_norm, abs_of_pos hρ] at hx
    linarith
  have heq : EqOn (fun x ↦ u x - M - κ * Real.log (‖x - a‖ ^ 2 / r ^ 2))
      (fun x ↦ u x - M - (2 * κ * Real.log ‖x - a‖ - 2 * κ * Real.log r)) (sphere c |ρ|) :=
    fun x hx ↦ by simp only [hlog x (hne x hx)]
  have hi1 : CircleIntegrable (fun x ↦ u x - M) c ρ :=
    (hu.circleIntegrable c ρ hρ).sub (circleIntegrable_const M c ρ)
  have hi0 : CircleIntegrable (fun x ↦ Real.log ‖x - a‖) c ρ :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun x ↦ x - a) fun x _ ↦
      (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hi2 : CircleIntegrable (fun x ↦ 2 * κ * Real.log ‖x - a‖) c ρ :=
    hi0.const_smul (a := 2 * κ)
  have hi3 : CircleIntegrable (fun x ↦ 2 * κ * Real.log ‖x - a‖ - 2 * κ * Real.log r) c ρ :=
    hi2.sub (circleIntegrable_const (2 * κ * Real.log r) c ρ)
  have hi4 : CircleIntegrable
      (fun x ↦ u x - M - (2 * κ * Real.log ‖x - a‖ - 2 * κ * Real.log r)) c ρ := hi1.sub hi3
  refine ⟨(circleIntegrable_congr heq).2 hi4, ?_⟩
  have hav : Real.circleAverage (fun x ↦ Real.log ‖x - a‖) c ρ = Real.log ‖c - a‖ := by
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hρ.ne',
      Real.posLog_eq_log, Real.log_mul (inv_ne_zero hρ.ne') (hρ.trans hc).ne', Real.log_inv,
      add_neg_cancel_left]
    rw [abs_of_nonneg (by positivity), le_inv_mul_iff₀ hρ, mul_one]
    exact hc.le
  have hca : c ≠ a := sub_ne_zero.1 (norm_pos_iff.1 (hρ.trans hc))
  have h2 : Real.circleAverage (fun x ↦ 2 * κ * Real.log ‖x - a‖) c ρ =
      2 * κ * Real.log ‖c - a‖ := by
    rw [← hav]
    simp only [← smul_eq_mul (2 * κ), Real.circleAverage_fun_smul]
  rw [Real.circleAverage_congr_sphere heq, Real.circleAverage_fun_sub hi1 hi3,
    Real.circleAverage_fun_sub hi2 (circleIntegrable_const _ _ _),
    Real.circleAverage_fun_sub (hu.circleIntegrable c ρ hρ) (circleIntegrable_const _ _ _),
    Real.circleAverage_const, Real.circleAverage_const, h2, hlog c hca]
  linarith [hu.le_circleAverage c ρ hρ]

/-- A function on a circle which is at most `m`, and `< m` near one point, has average `< m`. -/
private theorem circleAverage_lt_of_le {f : ℂ → ℝ} {c : ℂ} {ρ m θ₀ : ℝ}
    (hf : CircleIntegrable f c ρ) (hle : ∀ θ, f (circleMap c ρ θ) ≤ m)
    (hθ₀ : θ₀ ∈ Ioc 0 (2 * Real.pi))
    (hlt : ∀ᶠ θ in 𝓝 θ₀, f (circleMap c ρ θ) < m) : Real.circleAverage f c ρ < m := by
  have hg : IntervalIntegrable (fun θ ↦ m - f (circleMap c ρ θ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const.sub hf
  have hpos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (m - f (circleMap c ρ θ)) := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun θ ↦ sub_nonneg.2 (hle θ)) hg]
    refine ⟨Real.two_pi_pos, ?_⟩
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hlt ⟨0, hθ₀.1⟩
    refine lt_of_lt_of_le (b := volume (Ioc (Max.max l 0) θ₀)) ?_ (measure_mono fun θ hθ ↦ ?_)
    · rw [Real.volume_Ioc, ENNReal.ofReal_pos, sub_pos]
      exact max_lt hl hθ₀.1
    have h1 : f (circleMap c ρ θ) < m := hsub ⟨(le_max_left _ _).trans_lt hθ.1, hθ.2⟩
    exact ⟨(sub_pos.2 h1).ne', (le_max_right _ _).trans_lt hθ.1, hθ.2.trans hθ₀.2⟩
  rw [intervalIntegral.integral_sub intervalIntegrable_const hf,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_pos] at hpos
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_lt_iff₀ Real.two_pi_pos]
  exact hpos

/-- The function of the proof of the Bernstein–Walsh inequality tends to `-∞`. -/
private theorem eventually_sub_log_neg {C : ℝ}
    (hC : ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) (a : ℂ) {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (M : ℝ) :
    ∀ᶠ x in cobounded ℂ, u x - M - (1 + η) * Real.log (‖x - a‖ ^ 2 / r ^ 2) < 0 := by
  have hlog : Tendsto (fun z : ℂ ↦ Real.log (‖z‖ ^ 2)) (cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
  filter_upwards [(hlog.const_mul_atTop hη).eventually_gt_atTop
      (C - M + (1 + η) * (Real.log 4 + Real.log (r ^ 2))),
    tendsto_norm_cobounded_atTop.eventually_ge_atTop (Max.max 1 (2 * ‖a‖))] with x h1 h2
  have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans h2
  have hxa : ‖x‖ / 2 ≤ ‖x - a‖ := by
    have := (le_max_right _ _).trans h2
    linarith [norm_sub_norm_le x a]
  have hx0 : 0 < ‖x‖ := one_pos.trans_le hx1
  have h3 : Real.log (‖x‖ ^ 2) - Real.log 4 ≤ Real.log (‖x - a‖ ^ 2) := by
    rw [← Real.log_div (by positivity) four_ne_zero]
    refine Real.log_le_log (by positivity) ?_
    have := pow_le_pow_left₀ (by positivity) hxa 2
    linarith
  have hxa0 : 0 < ‖x - a‖ := (half_pos hx0).trans_le hxa
  have hp : Real.posLog (‖x‖ ^ 2) = Real.log (‖x‖ ^ 2) :=
    Real.posLog_eq_log (by rw [abs_of_nonneg (sq_nonneg _)]; exact one_le_pow₀ hx1)
  rw [Real.log_div (pow_ne_zero 2 hxa0.ne') (pow_ne_zero 2 hr.ne')]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + η)
  linarith [hC x]

/-- The argument of the Bernstein–Walsh inequality, with the exponent `1 + η`. -/
private theorem IsSubharmonic.sub_log_nonpos (hu : IsSubharmonic u) {C : ℝ}
    (hC : ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) {a : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ sphere a r, u z ≤ M) {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : r ≤ ‖z - a‖) :
    u z - M - (1 + η) * Real.log (‖z - a‖ ^ 2 / r ^ 2) ≤ 0 := by
  set w : ℂ → ℝ := fun x ↦ u x - M - (1 + η) * Real.log (‖x - a‖ ^ 2 / r ^ 2) with hw
  by_contra! hpos
  change 0 < w z at hpos
  set K : Set ℂ := {x | r ≤ ‖x - a‖}
  have hKc : IsClosed K := isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have husc : UpperSemicontinuousOn w K := by
    have h1 : ContinuousOn (fun x ↦ -M - (1 + η) * Real.log (‖x - a‖ ^ 2 / r ^ 2)) K := by
      refine continuousOn_const.sub (continuousOn_const.mul (ContinuousOn.log ?_ fun x hx ↦ ?_))
      · exact (((continuous_id.sub continuous_const).norm.pow 2).div_const _).continuousOn
      · have : 0 < ‖x - a‖ := hr.trans_le hx
        positivity
    have h2 : w = fun x ↦ u x + (-M - (1 + η) * Real.log (‖x - a‖ ^ 2 / r ^ 2)) := by
      funext x
      simp only [hw]
      ring
    rw [h2]
    exact (hu.upperSemicontinuous.upperSemicontinuousOn K).add h1.upperSemicontinuousOn
  -- the set where `w ≥ w z` is compact
  set T : Set ℂ := K ∩ w ⁻¹' Ici (w z) with hT
  have hTc : IsClosed T := by
    obtain ⟨v, hv, hve⟩ := upperSemicontinuousOn_iff_preimage_Ici.1 husc (w z)
    rw [hT, hve]
    exact hKc.inter hv
  have hTb : IsBounded T := by
    have h := eventually_sub_log_neg hC a hr hη M
    refine (isBounded_compl_iff.2 h).subset fun x hx hx' ↦ ?_
    exact (hpos.trans_le hx.2).not_gt hx'
  have hTk : IsCompact T := isCompact_of_isClosed_isBounded hTc hTb
  have hzT : z ∈ T := ⟨hz, le_rfl (a := w z)⟩
  obtain ⟨x₀, hx₀, hmax⟩ := (husc.mono inter_subset_left : UpperSemicontinuousOn w T)
    |>.exists_isMaxOn ⟨z, hzT⟩ hTk
  set m := w x₀
  have hm : ∀ x ∈ K, w x ≤ m := fun x hx ↦ by
    by_cases h : w z ≤ w x
    · exact hmax ⟨hx, h⟩
    · exact (not_le.1 h).le.trans (hmax hzT)
  have hm0 : 0 < m := hpos.trans_le (hm z hz)
  -- among the points of maximum take one farthest from `a`
  set E : Set ℂ := T ∩ w ⁻¹' Ici m
  have hEc : IsClosed E := by
    obtain ⟨v, hv, hve⟩ := upperSemicontinuousOn_iff_preimage_Ici.1
      (husc.mono inter_subset_left : UpperSemicontinuousOn w T) m
    rw [show E = T ∩ v from hve]
    exact hTc.inter hv
  have hEk : IsCompact E := hTk.of_isClosed_subset hEc inter_subset_left
  obtain ⟨z₁, hz₁, hfar⟩ := hEk.exists_isMaxOn (f := fun x ↦ ‖x - a‖)
    ⟨x₀, hx₀, le_rfl (a := m)⟩ (continuous_id.sub continuous_const).norm.continuousOn
  have hwz₁ : w z₁ = m := le_antisymm (hm z₁ hz₁.1.1) hz₁.2
  have hrz₁ : r < ‖z₁ - a‖ := by
    refine lt_of_le_of_ne hz₁.1.1 fun h ↦ ?_
    have h1 : w z₁ ≤ 0 := by
      have h2 := hM z₁ (by rw [mem_sphere, dist_eq_norm, ← h])
      simp only [hw, ← h, div_self (pow_ne_zero 2 hr.ne'), Real.log_one, mul_zero, sub_zero]
      linarith
    linarith
  -- the average of `w` on a small circle around `z₁` is `< w z₁`
  set ρ := (‖z₁ - a‖ - r) / 2 with hρdef
  have hρ : 0 < ρ := by linarith
  obtain ⟨hwi, hsub⟩ := hu.sub_log_le_circleAverage hr hρ (by linarith : ρ < ‖z₁ - a‖)
    (1 + η) M
  have hcircle : ∀ θ, circleMap z₁ ρ θ ∈ K := fun θ ↦ by
    have h1 : ‖circleMap z₁ ρ θ - z₁‖ = ρ := by
      rw [← dist_eq_norm]
      exact circleMap_mem_sphere z₁ hρ.le θ
    have h2 := dist_triangle z₁ (circleMap z₁ ρ θ) a
    simp only [dist_eq_norm] at h2
    rw [norm_sub_rev z₁ (circleMap z₁ ρ θ), h1] at h2
    change r ≤ ‖circleMap z₁ ρ θ - a‖
    linarith
  obtain ⟨θ₀, hθ₀, hdir⟩ := exists_norm_circleMap_sub_eq z₁ a hρ.le
  have hlt : ∀ᶠ θ in 𝓝 θ₀, w (circleMap z₁ ρ θ) < m := by
    have h1 : ∀ᶠ θ in 𝓝 θ₀, ‖z₁ - a‖ < ‖circleMap z₁ ρ θ - a‖ :=
      ((continuous_circleMap z₁ ρ).sub continuous_const).norm.continuousAt.eventually_const_lt
        (show ‖z₁ - a‖ < ‖circleMap z₁ ρ θ₀ - a‖ by rw [hdir]; linarith)
    filter_upwards [h1] with θ hθ
    refine lt_of_not_ge fun h ↦ ?_
    exact hθ.not_ge (hfar ⟨⟨hcircle θ, (hm z hz).trans h⟩, h⟩)
  have hav := circleAverage_lt_of_le hwi (fun θ ↦ hm _ (hcircle θ)) hθ₀ hlt
  exact (hsub.trans_lt hav).ne hwz₁


/-- **Bernstein–Walsh inequality.** -/
theorem IsSubharmonic.le_add_log (hu : IsSubharmonic u) {C : ℝ}
    (hC : ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) {a : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ sphere a r, u z ≤ M) {z : ℂ} (hz : r ≤ ‖z - a‖) :
    u z ≤ M + Real.log (‖z - a‖ ^ 2 / r ^ 2) := by
  set L := Real.log (‖z - a‖ ^ 2 / r ^ 2) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg <| by
    rw [one_le_div (pow_pos hr 2)]
    exact pow_le_pow_left₀ hr.le hz 2
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h := hu.sub_log_nonpos hC hr hM (η := δ / (L + 1)) (by positivity) hz
  have h' : δ / (L + 1) * L ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [← hL] at h
  linarith

/-- A member of `SH_Q` is, up to `ε`, below a continuous member. -/
theorem exists_continuous_minorant (hlsc : LowerSemicontinuous Q)
    (hgrowth : ∀ A : ℝ, ∀ᶠ z in cobounded ℂ, ((A * Real.log (‖z‖ ^ 2) : ℝ) : WithTop ℝ) ≤ Q z)
    (hu : u ∈ subharmonicMinorants Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ subharmonicMinorants Q, Continuous v ∧ ∀ z, u z - ε ≤ v z := by
  obtain ⟨husub, ⟨C, hC⟩, huQ⟩ := hu
  have h := husub.eventually_mollify_le hlsc hgrowth ⟨C, hC⟩ (c := 0)
    (fun z ↦ by rw [WithTop.coe_zero, add_zero]; exact huQ z) hε
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hs0, hs1⟩ :=
    (h.and (hpos.and (nhdsWithin_le_nhds (Iic_mem_nhds one_pos)))).exists
  have hcont : Continuous (mollify s u) := (husub.contDiff_mollify hs0).continuous
  refine ⟨fun z ↦ mollify s u z - ε, ⟨?_, ⟨Real.log 4 + C, fun z ↦ ?_⟩, fun z ↦ ?_⟩,
    hcont.sub continuous_const, fun z ↦ by
      linarith [husub.le_mollify hs0 z]⟩
  · simpa [sub_eq_add_neg] using
      (husub.mollify hs0).combination (isSubharmonic_const 0) zero_le_one le_rfl (-ε)
  · have hm : mollify s u z ≤ Real.posLog (‖z‖ ^ 2) + Real.log 4 + C :=
      mollify_le_of_forall husub hs0 fun w hw ↦ (hC w).trans <| by
        gcongr
        exact posLog_norm_sq_le (by
          rw [mem_closedBall, dist_eq_norm] at hw
          exact hw.trans hs1)
    linarith
  · have h1 := hs z
    rw [zero_add] at h1
    cases hQ : Q z with
    | top => exact le_top
    | coe q =>
      rw [hQ, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      exact WithTop.coe_le_coe.2 (by linarith)

end WeightedFekete

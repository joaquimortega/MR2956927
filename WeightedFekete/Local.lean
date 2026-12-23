/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Droplet
import AnalysisToolkit.Complex.Wirtinger.Laplacian
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Local estimates

Second order Taylor expansion of `Q`, Lemma 2.9, the inequalities of Bernstein type of Lemma 3.1,
and the separation of interpolating families (Lemma 2.1) and of Fekete sets (Lemma 6.1).

## Implementation notes

* Lemma 2.9 is proved directly, with the constant `e^{tKr²}` of the paper:
  `|u|² e^{t(K|w-z|² - q)}` has nonnegative Laplacian, so it satisfies the sub-mean value
  inequality on circles, and one integrates in polar coordinates.
* `exists_local_bounds` uses the mean value inequality on discs, applied successively to `∂Q`
  and to `Q - 2 Re H_z`.
* NOTEBOOK: in Lemma 2.1 the paper joins two points by a curve avoiding the other points of `Zₙ`;
  the interpolating function may have further zeros, where `|f|` is not differentiable. Here one
  takes the segment, up to the first zero of `f` on it.
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped ComplexConjugate Topology

namespace WeightedFekete

/-- The holomorphic polynomial `H_z(w) = ∂Q(z)(w - z) + ½ ∂²Q(z)(w - z)²` of the Appendix. -/
noncomputable def holPart (Q : ℂ → WithTop ℝ) (z w : ℂ) : ℂ :=
  dz (cplx (finitePart Q)) z * (w - z) + dz (dz (cplx (finitePart Q))) z / 2 * (w - z) ^ 2

/-- The derivative of the holomorphic polynomial `H_z`. -/
theorem hasDerivAt_holPart (Q : ℂ → WithTop ℝ) (z w : ℂ) :
    HasDerivAt (holPart Q z) (dz (cplx (finitePart Q)) z +
      dz (dz (cplx (finitePart Q))) z * (w - z)) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w - z) 1 w := (hasDerivAt_id w).sub_const z
  have h := (h1.const_mul (dz (cplx (finitePart Q)) z)).add
    ((h1.pow 2).const_mul (dz (dz (cplx (finitePart Q))) z / 2))
  refine h.congr_deriv ?_
  push_cast
  ring

/-- The polynomial `H_z` is entire. -/
theorem differentiable_holPart (Q : ℂ → WithTop ℝ) (z : ℂ) : Differentiable ℂ (holPart Q z) :=
  fun w ↦ (hasDerivAt_holPart Q z w).differentiableAt

/-- The integral for the normalized area measure `dA` in terms of the Lebesgue measure. -/
theorem integral_areaMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z, f z ∂areaMeasure = Real.pi⁻¹ • ∫ z, f z := by
  rw [areaMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

/-- The integral of a real function for `dA` in terms of the Lebesgue measure. -/
theorem integral_areaMeasure (f : ℂ → ℝ) :
    ∫ z, f z ∂areaMeasure = Real.pi⁻¹ * ∫ z, f z := by
  rw [integral_areaMeasure_eq, smul_eq_mul]

/-- The area measure is s-finite. -/
instance : SFinite areaMeasure := by
  unfold areaMeasure
  infer_instance

/-- The disc of radius `r` has mass `r²` for `dA`. -/
theorem areaMeasure_real_ball (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    areaMeasure.real (ball x r) = r ^ 2 := by
  rw [areaMeasure, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le), measureReal_def, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal,
    NNReal.coe_real_pi]
  field_simp

/-- A disc has finite area. -/
theorem areaMeasure_ball_ne_top (c : ℂ) (R : ℝ) : areaMeasure (ball c R) ≠ ⊤ := by
  rw [areaMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- The function `e^{-b |w - z|}` is integrable, and `∫ e^{-b |w - z|} dA(w) = 2 / b²`. -/
theorem integral_exp_neg_mul_dist {b : ℝ} (hb : 0 < b) (z : ℂ) :
    Integrable (fun w ↦ Real.exp (-(b * dist w z))) areaMeasure ∧
      ∫ w, Real.exp (-(b * dist w z)) ∂areaMeasure = 2 / b ^ 2 := by
  have h : ∫ w, Real.exp (-(b * dist w z)) ∂areaMeasure = 2 / b ^ 2 := by
    have h1 : ∫ w : ℂ, Real.exp (-(b * dist w z)) = ∫ w : ℂ, Real.exp (-b * ‖w‖ ^ (1 : ℝ)) := by
      rw [← integral_sub_right_eq_self (fun w : ℂ ↦ Real.exp (-b * ‖w‖ ^ (1 : ℝ))) z]
      simp only [Real.rpow_one, dist_eq_norm, neg_mul]
    have h2 : Real.Gamma (2 / 1 + 1) = 2 := by
      rw [div_one, Real.Gamma_add_one two_ne_zero, Real.Gamma_two, mul_one]
    rw [areaMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), h1,
      Complex.integral_exp_neg_mul_rpow le_rfl hb, h2, div_one, Real.rpow_neg hb.le,
      Real.rpow_two, smul_eq_mul]
    field_simp
  refine ⟨Integrable.of_integral_ne_zero ?_, h⟩
  rw [h]
  positivity

variable {Q : ℂ → WithTop ℝ}

/-- A function of class `C²` on a disc with nonnegative Laplacian there is bounded at the centre by
its averages on the smaller circles. -/
private theorem le_circleAverage_of_ddbar_nonneg {F : ℂ → ℝ} {z : ℂ} {r s : ℝ} (hs : 0 < s)
    (hsr : s < r) (hF : ContDiffOn ℝ 2 F (ball z r)) (h : ∀ w ∈ ball z r, 0 ≤ ddbar F w) :
    F z ≤ Real.circleAverage F z s := by
  have hsub : TauCeti.SubharmonicOn F (ball z r) :=
    hF.subharmonicOn_of_laplacian_nonneg isOpen_ball fun x hx ↦ by
      have := h x hx
      unfold ddbar at this
      linarith
  exact le_circleAverage_of_subharmonicOn_ball hs
    (hF.continuousOn.mono (closedBall_subset_ball hsr)) (hsub.mono (ball_subset_ball hsr.le))

/-- The sub-mean value inequality on a disc, for the normalized area measure. -/
private theorem le_setIntegral_ball_of_ddbar_nonneg {F : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ 2 F (ball z r)) (h : ∀ w ∈ ball z r, 0 ≤ ddbar F w) (h0 : ∀ w, 0 ≤ F w)
    (hint : IntegrableOn F (ball z r)) :
    r ^ 2 * F z ≤ ∫ w in ball z r, F w ∂areaMeasure := by
  have key : ∀ s ∈ Ioo (0 : ℝ) r, s ^ 2 * F z ≤ ∫ w in ball z r, F w ∂areaMeasure := by
    intro s hs
    have hpol := setIntegral_ball_eq_intervalIntegral_circleAverage z hs.1.le
      (hint.mono_set (ball_subset_ball hs.2.le))
    have hint' : IntervalIntegrable (fun t ↦ (2 * Real.pi * t) • Real.circleAverage F z t)
        volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.1.le]
      exact (continuous_const.mul continuous_id).continuousOn.smul
        (Real.ContinuousOn.circleAverage (c := z) (hF.continuousOn.mono fun w hw ↦
          mem_ball_iff_norm.2 (hw.2.trans_lt hs.2)) fun _ hρ ↦ hρ.1)
    have hmono : ∫ t in (0 : ℝ)..s, (2 * Real.pi * t) • F z ≤
        ∫ t in (0 : ℝ)..s, (2 * Real.pi * t) • Real.circleAverage F z t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hs.1.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) hint' fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (le_circleAverage_of_ddbar_nonneg ht.1 (ht.2.trans hs.2) hF h)
        (by have := ht.1; positivity)
    rw [← hpol, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul] at hmono
    have hle := setIntegral_mono_set hint (ae_of_all _ h0)
      (ae_of_all _ (ball_subset_ball (x := z) hs.2.le))
    rw [areaMeasure, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, le_inv_mul_iff₀ Real.pi_pos]
    linarith
  have ht : Tendsto (fun s : ℝ ↦ s ^ 2 * F z) (𝓝[<] r) (𝓝 (r ^ 2 * F z)) :=
    (Continuous.tendsto (by fun_prop) r).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsLT hr) key)

/-- **Lemma 2.9**, formula (2.1), for a weight `q` with `Δq ≤ K` on the disc `D(z; r)`. -/
theorem norm_sq_mul_exp_le_setIntegral {q : ℂ → ℝ} {z : ℂ} {r K t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hK0 : 0 ≤ K) (hq : ContDiffOn ℝ 2 q (ball z r)) (hK : ∀ w ∈ ball z r, ddbar q w ≤ K)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball z r))
    (hint : IntegrableOn (fun w ↦ ‖u w‖ ^ 2 * Real.exp (-(t * q w))) (ball z r) areaMeasure) :
    ‖u z‖ ^ 2 * Real.exp (-(t * q z)) ≤ Real.exp (t * K * r ^ 2) / r ^ 2 *
      ∫ w in ball z r, ‖u w‖ ^ 2 * Real.exp (-(t * q w)) ∂areaMeasure := by
  set ψ : ℂ → ℝ := fun w ↦ t * (q w - K * ‖w - z‖ ^ 2) with hψ
  set F : ℂ → ℝ := fun w ↦ ‖u w‖ ^ 2 * Real.exp (-ψ w) with hFdef
  have hn : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w - z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hψc : ContDiffOn ℝ 2 ψ (ball z r) :=
    contDiffOn_const.mul (hq.sub (contDiffOn_const.mul hn.contDiffOn))
  have hA : ∀ w ∈ ball z r, AnalyticAt ℂ u w := fun w hw ↦
    hu.analyticAt (isOpen_ball.mem_nhds hw)
  have hFc : ContDiffOn ℝ 2 F (ball z r) := by
    refine ContDiffOn.mul (ContDiffOn.norm_sq ℝ fun w hw ↦ ?_) hψc.neg.exp
    exact ((hA w hw).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hpos : ∀ w ∈ ball z r, 0 ≤ ddbar F w := by
    intro w hw
    have hψw : ContDiffAt ℝ 2 ψ w := hψc.contDiffAt (isOpen_ball.mem_nhds hw)
    have hqw : ContDiffAt ℝ 2 q w := hq.contDiffAt (isOpen_ball.mem_nhds hw)
    have hdd : ddbar ψ w = t * (ddbar q w - K) := by
      rw [hψ, ddbar_const_mul, ddbar_sub hqw (contDiffAt_const.mul hn.contDiffAt),
        ddbar_const_mul, ddbar_comp_sub (fun v ↦ ‖v‖ ^ 2)]
      have := ddbar_const_mul_norm_sq 1 (w - z)
      simp only [one_mul] at this
      rw [this, mul_one]
    rw [hFdef, ddbar_norm_sq_mul_exp_neg (hA w hw) hψw, hdd]
    have h1 : t * (ddbar q w - K) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.2 (hK w hw))
    exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h1).trans (by positivity))
  have hFeq : ∀ w, F w = Real.exp (t * K * ‖w - z‖ ^ 2) *
      (‖u w‖ ^ 2 * Real.exp (-(t * q w))) := by
    intro w
    simp only [hFdef, hψ]
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have hFle : ∀ w ∈ ball z r,
      F w ≤ Real.exp (t * K * r ^ 2) * (‖u w‖ ^ 2 * Real.exp (-(t * q w))) := by
    intro w hw
    rw [hFeq]
    rw [mem_ball, dist_eq_norm] at hw
    gcongr
  have hc : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := by simp [Real.pi_pos]
  have hFia : IntegrableOn F (ball z r) areaMeasure := by
    refine Integrable.mono' (hint.const_mul (Real.exp (t * K * r ^ 2)))
      (hFc.continuousOn.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact hFle w hw
  have hFi : IntegrableOn F (ball z r) := by
    rw [IntegrableOn, areaMeasure, Measure.restrict_smul] at hFia
    exact (integrable_smul_measure hc ENNReal.ofReal_ne_top).1 hFia
  have h1 := le_setIntegral_ball_of_ddbar_nonneg hr hFc hpos (fun w ↦ by positivity) hFi
  have h2 : ∫ w in ball z r, F w ∂areaMeasure ≤ Real.exp (t * K * r ^ 2) *
      ∫ w in ball z r, ‖u w‖ ^ 2 * Real.exp (-(t * q w)) ∂areaMeasure := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hFia (hint.const_mul _) measurableSet_ball hFle
  have h3 : F z = ‖u z‖ ^ 2 * Real.exp (-(t * q z)) := by simp [hFeq]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← h3]
  exact h1.trans h2

/-- A `C¹` function on an open set is Lipschitz, uniformly, on the closed discs contained in a
compact subset. -/
private theorem exists_norm_sub_le_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} {Λ K : Set ℂ} (hΛ : IsOpen Λ) (hf : ContDiffOn ℝ 1 f Λ)
    (hK : IsCompact K) (hKΛ : K ⊆ Λ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ρ, closedBall z ρ ⊆ K →
      ∀ w ∈ closedBall z ρ, ‖f w - f z‖ ≤ M * dist w z := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hΛ le_rfl).mono hKΛ)
  refine ⟨max M 0, le_max_right _ _, fun z ρ hsub w hw ↦ ?_⟩
  have hz : z ∈ closedBall z ρ := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hw))
  rw [dist_eq_norm]
  exact (convex_closedBall z ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x hx ↦ (hf.contDiffAt (hΛ.mem_nhds (hKΛ (hsub hx)))).differentiableAt one_ne_zero)
    (fun x hx ↦ (hM x (hsub hx)).trans (le_max_left _ _)) hz hw

/-- The real derivative of `Q - 2 Re H_z`. -/
private theorem hasFDerivAt_sub_holPart {z w : ℂ} (hq : DifferentiableAt ℝ (finitePart Q) w) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w ↦ finitePart Q w - 2 * (holPart Q z w).re) L w ∧
      ∀ v, L v = 2 * ((dz (cplx (finitePart Q)) w - dz (cplx (finitePart Q)) z -
        dz (dz (cplx (finitePart Q))) z * (w - z)) * v).re := by
  have hH := (hasDerivAt_holPart Q z w).hasFDerivAt.restrictScalars ℝ
  have h := hq.hasFDerivAt.sub ((Complex.reCLM.hasFDerivAt.comp w hH).const_mul 2)
  refine ⟨_, h, fun v ↦ ?_⟩
  simp only [_root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply,
    fderiv_apply_eq_two_mul_re_dz, smul_eq_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- Taylor's formula of order one, on a disc: the remainder of `a` after its linear part is
controlled by the oscillation of `∂a` and `∂̄a`. -/
private theorem norm_sub_linear_le {a : ℂ → ℂ} {z : ℂ} {d Mb Mc : ℝ} (hMb0 : 0 ≤ Mb)
    (hMc0 : 0 ≤ Mc) (had : ∀ x ∈ closedBall z d, DifferentiableAt ℝ a x)
    (hMb : ∀ x ∈ closedBall z d, ‖dz a x - dz a z‖ ≤ Mb * dist x z)
    (hMc : ∀ x ∈ closedBall z d, ‖dbar a x - dbar a z‖ ≤ Mc * dist x z) :
    ∀ x ∈ closedBall z d,
      ‖a x - a z - dz a z * (x - z) - dbar a z * conj (x - z)‖ ≤ (Mb + Mc) * d ^ 2 := by
  intro x hx
  have hd : 0 ≤ d := dist_nonneg.trans (mem_closedBall.1 hx)
  set g : ℂ → ℂ := fun x ↦ a x - a z - dz a z * (x - z) - dbar a z * conj (x - z) with hg
  have hgd : ∀ x ∈ closedBall z d, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt g L x ∧
      ‖L‖ ≤ (Mb + Mc) * d := by
    intro x hx
    have h1 : HasFDerivAt (fun y : ℂ ↦ y - z) (ContinuousLinearMap.id ℝ ℂ) x :=
      (hasFDerivAt_id x).sub_const z
    have h2 := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp x h1
    have h := (((had x hx).hasFDerivAt.sub_const (a z)).sub (h1.const_mul (dz a z))).sub
      (h2.const_mul (dbar a z))
    refine ⟨_, h, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
    have e : (fderiv ℝ a x - dz a z • ContinuousLinearMap.id ℝ ℂ -
        dbar a z • ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp
          (ContinuousLinearMap.id ℝ ℂ)) v =
        (dz a x - dz a z) * v + (dbar a x - dbar a z) * conj v := by
      simp only [_root_.sub_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, fderiv_apply_eq_dz_dbar]
      ring
    have hxz : dist x z ≤ d := mem_closedBall.1 hx
    rw [e, add_mul Mb, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      gcongr
      exact (hMb x hx).trans (by gcongr)
    · rw [norm_mul, RCLike.norm_conj]
      gcongr
      exact (hMc x hx).trans (by gcongr)
  have h := (convex_closedBall z d).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := g) (C := (Mb + Mc) * d)
    (fun y hy ↦ (hgd y hy).choose_spec.1.differentiableAt)
    (fun y hy ↦ (hgd y hy).choose_spec.1.fderiv ▸ (hgd y hy).choose_spec.2)
    (mem_closedBall_self hd) hx
  have hgz : g z = 0 := by simp [hg]
  rw [hgz, sub_zero] at h
  refine h.trans ?_
  rw [← dist_eq_norm, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hx) (by positivity)

/-- Taylor's formula with remainders for `Q` and its derivatives, on the discs contained in a
compact set on a neighbourhood of which `Q` is of class `C³`. -/
private theorem exists_taylor_bounds {Λ K0 : Set ℂ} (hΛ : IsOpen Λ)
    (hq : ContDiffOn ℝ 3 (finitePart Q) Λ) (hK0 : IsCompact K0) (hK0Λ : K0 ⊆ Λ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ρ, closedBall z ρ ⊆ K0 → ∀ w ∈ closedBall z ρ,
      |lap Q w - lap Q z| ≤ M * dist w z ∧
      |finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re - lap Q z * dist w z ^ 2| ≤
        M * dist w z ^ 3 ∧
      ‖dz (cplx (finitePart Q)) w - dz (cplx (finitePart Q)) z -
        dz (dz (cplx (finitePart Q))) z * (w - z) - lap Q z * conj (w - z)‖ ≤ M * dist w z ^ 2 ∧
      ‖dz (dz (cplx (finitePart Q))) w - dz (dz (cplx (finitePart Q))) z‖ ≤ M * dist w z := by
  set a := dz (cplx (finitePart Q)) with ha
  have hcq : ContDiffOn ℝ 3 (cplx (finitePart Q)) Λ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hq
  have hac : ContDiffOn ℝ 2 a Λ := contDiffOn_dz hΛ hcq (by norm_num)
  have hbc : ContDiffOn ℝ 1 (dz a) Λ := contDiffOn_dz hΛ hac (by norm_num)
  have hcc : ContDiffOn ℝ 1 (dbar a) Λ := contDiffOn_dbar hΛ hac (by norm_num)
  have hlap : ∀ x ∈ Λ, dbar a x = (lap Q x : ℂ) := fun x hx ↦
    dbar_dz_cplx ((hq.contDiffAt (hΛ.mem_nhds hx)).of_le (by norm_num))
  obtain ⟨Mb, hMb0, hMb⟩ := exists_norm_sub_le_of_contDiffOn hΛ hbc hK0 hK0Λ
  obtain ⟨Mc, hMc0, hMc⟩ := exists_norm_sub_le_of_contDiffOn hΛ hcc hK0 hK0Λ
  refine ⟨2 * (Mb + Mc), by positivity, fun z ρ hsub w hw ↦ ?_⟩
  have hρ : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hw)
  have hzΛ : z ∈ Λ := hK0Λ (hsub (mem_closedBall_self hρ))
  have hwΛ : w ∈ Λ := hK0Λ (hsub hw)
  -- the discs `closedBall z δ`, `δ ≤ dist w z`, are inside `K0`
  have hsub' : closedBall z (dist w z) ⊆ K0 :=
    (closedBall_subset_closedBall (mem_closedBall.1 hw)).trans hsub
  have hww : w ∈ closedBall z (dist w z) := mem_closedBall.2 le_rfl
  have hzz : z ∈ closedBall z (dist w z) := mem_closedBall_self dist_nonneg
  have hdiff : ∀ x ∈ closedBall z (dist w z), x ∈ Λ := fun x hx ↦ hK0Λ (hsub' hx)
  set g : ℂ → ℂ := fun x ↦ a x - a z - dz a z * (x - z) - lap Q z * conj (x - z) with hg
  have hgle : ∀ x ∈ closedBall z (dist w z), ‖g x‖ ≤ (Mb + Mc) * dist w z ^ 2 := by
    intro x hx
    have h := norm_sub_linear_le (a := a) (z := z) hMb0 hMc0
      (fun y hy ↦ (hac.contDiffAt (hΛ.mem_nhds (hdiff y hy))).differentiableAt two_ne_zero)
      (fun y hy ↦ hMb z _ hsub' y hy) (fun y hy ↦ hMc z _ hsub' y hy) x hx
    rwa [hlap z hzΛ] at h
  set k : ℂ → ℝ := fun x ↦
    (finitePart Q x - 2 * (holPart Q z x).re) - lap Q z * ‖x - z‖ ^ 2 with hk
  have hkd : ∀ x ∈ closedBall z (dist w z), ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt k L x ∧
      ‖L‖ ≤ 2 * (Mb + Mc) * dist w z ^ 2 := by
    intro x hx
    have hqx : DifferentiableAt ℝ (finitePart Q) x :=
      (hq.contDiffAt (hΛ.mem_nhds (hdiff x hx))).differentiableAt (by norm_num)
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_sub_holPart (z := z) hqx
    have hn := ((hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)).const_mul (lap Q z)
    refine ⟨_, hL.sub hn, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
    have e : (L - lap Q z • ((2 • innerSL ℝ (x - z) : ℂ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.id ℝ ℂ))) v = 2 * (g x * v).re := by
      simp only [_root_.sub_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        Complex.inner, hLv, hg, nsmul_eq_mul, smul_eq_mul]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, ← ha]
      push_cast
      ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc 2, mul_assoc 2]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) zero_le_two
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hgle x hx) (norm_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hMc z ρ hsub w hw
    rw [hlap w hwΛ, hlap z hzΛ, ← Complex.ofReal_sub, Complex.norm_real] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  · have h := (convex_closedBall z (dist w z)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := k) (C := 2 * (Mb + Mc) * dist w z ^ 2)
      (fun y hy ↦ (hkd y hy).choose_spec.1.differentiableAt)
      (fun y hy ↦ (hkd y hy).choose_spec.1.fderiv ▸ (hkd y hy).choose_spec.2) hzz hww
    have e : k w - k z = finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re -
        lap Q z * dist w z ^ 2 := by
      have h0 : holPart Q z z = 0 := by simp [holPart]
      simp only [hk, h0, sub_self, norm_zero, Complex.zero_re, dist_eq_norm]
      ring
    rw [e, Real.norm_eq_abs, ← dist_eq_norm] at h
    exact h.trans (le_of_eq (by ring))
  · exact (hgle w hww).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (hMb z ρ hsub w hw).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

/-- A weighted polynomial is a polynomial times the weight. -/
private theorem exists_eq_eval_mul_expWeight {t : ℝ} {f : ℂ → ℂ} (hf : f ∈ weightedPoly Q t) :
    ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z * (expWeight Q (t / 2) z : ℂ) := by
  obtain ⟨p, -, hp⟩ := mem_weightedPoly_iff.1 hf
  exact ⟨p, fun z ↦ (hp z).symm⟩

/-- **Lemma 3.1**: the gradient of `|f|` at `z` is controlled by `|f|` on a circle around `z`, if
`Q` is close to `2 Re H_z + Q(z)` on the disc. -/
private theorem norm_fderiv_norm_le {t r K B : ℝ} {z : ℂ} {f : ℂ → ℂ}
    (hf : f ∈ weightedPoly Q t) (ht : 0 < t) (hr : 0 < r) (htr : t * r ^ 2 ≤ 1) (hr1 : r ≤ 1)
    (hK : 0 ≤ K) (hQne : ∀ w ∈ closedBall z r, Q w ≠ ⊤)
    (hqz : DifferentiableAt ℝ (finitePart Q) z) (hlap : lap Q z ≤ K)
    (htay : ∀ w ∈ closedBall z r,
      |finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re - lap Q z * dist w z ^ 2| ≤
        K * dist w z ^ 3)
    (hfz : f z ≠ 0) (hB : ∀ w ∈ sphere z r, ‖f w‖ ≤ B) :
    DifferentiableAt ℝ (fun w ↦ ‖f w‖) z ∧
      ‖fderiv ℝ (fun w ↦ ‖f w‖) z‖ ≤ Real.exp K * B / r := by
  obtain ⟨p, hp⟩ := exists_eq_eval_mul_expWeight hf
  set g : ℂ → ℂ := fun w ↦ p.eval w * Complex.exp (-(t : ℂ) * holPart Q z w) with hg
  set e : ℂ → ℝ := fun w ↦
    Real.exp (-(t / 2) * (finitePart Q w - 2 * (holPart Q z w).re)) with he
  have hholz : holPart Q z z = 0 := by simp [holPart]
  have hgd : Differentiable ℂ g := fun w ↦
    p.differentiableAt.mul (((differentiable_holPart Q z w).const_mul _).cexp)
  have hfge : ∀ w, Q w ≠ ⊤ → ‖f w‖ = ‖g w‖ * e w := by
    intro w hw
    rw [hp, hg, he]
    simp only [norm_mul, expWeight, ite_eq_right hw, Complex.norm_real, Complex.norm_exp,
      Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hzz : z ∈ closedBall z r := mem_closedBall_self hr.le
  have hez : e z = Real.exp (-(t / 2) * finitePart Q z) := by simp [he, hholz]
  have hgz : g z ≠ 0 := by
    intro h0
    apply hfz
    rw [← norm_eq_zero, hfge z (hQne z hzz), h0, norm_zero, zero_mul]
  -- the factor `e` is stationary at `z`
  have hed : HasFDerivAt e (0 : ℂ →L[ℝ] ℝ) z := by
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_sub_holPart (z := z) hqz
    have hL0 : L = 0 := ContinuousLinearMap.ext fun v ↦ by simp [hLv]
    have := (hL.const_mul (-(t / 2))).exp
    rwa [hL0, smul_zero, smul_zero] at this
  have hgR : DifferentiableAt ℝ g z := (hgd z).restrictScalars ℝ
  have hng : DifferentiableAt ℝ (fun w ↦ ‖g w‖) z := hgR.norm ℂ hgz
  have heq : (fun w ↦ ‖f w‖) =ᶠ[𝓝 z] fun w ↦ ‖g w‖ * e w := by
    filter_upwards [closedBall_mem_nhds z hr] with w hw
    exact hfge w (hQne w hw)
  have hprod := hng.hasFDerivAt.mul hed
  have hfd := hprod.congr_of_eventuallyEq heq
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ e z)]
  have h1 : ‖fderiv ℝ (fun w ↦ ‖g w‖) z‖ ≤ ‖deriv g z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hn : DifferentiableAt ℝ (fun y : ℂ ↦ ‖y‖) (g z) := differentiableAt_id.norm ℂ hgz
    have hc := (hn.hasFDerivAt.comp z ((hgd z).hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
    rw [show (fun w ↦ ‖g w‖) = (fun y : ℂ ↦ ‖y‖) ∘ g from rfl, hc, ContinuousLinearMap.comp_apply]
    refine ((fderiv ℝ (fun y : ℂ ↦ ‖y‖) (g z)).le_opNorm _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (le_of_eq ?_)
    · exact (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := ℂ))).trans (by simp)
    · simp [mul_comm]
  -- Cauchy's estimate for `g`
  have hsph : ∀ w ∈ sphere z r, ‖g w‖ ≤ Real.exp K * B / e z := by
    intro w hw
    have hwc := sphere_subset_closedBall hw
    have hwr : dist w z = r := mem_sphere.1 hw
    have hexp : e z ≤ Real.exp K * e w := by
      rw [hez, he, ← Real.exp_add, Real.exp_le_exp]
      have h2 := (le_abs_self _).trans (htay w hwc)
      rw [hwr] at h2
      have h3 : finitePart Q w - 2 * (holPart Q z w).re - finitePart Q z ≤ 2 * K * r ^ 2 := by
        have h4 : lap Q z * r ^ 2 ≤ K * r ^ 2 := by gcongr
        have h5 : K * r ^ 3 ≤ K * r ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (by norm_num)) hK
        linarith
      have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ t / 2 by positivity)
      have h7 : K * (t * r ^ 2) ≤ K := mul_le_of_le_one_right hK htr
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc ‖g w‖ * e z ≤ ‖g w‖ * (Real.exp K * e w) := by gcongr
      _ = Real.exp K * ‖f w‖ := by rw [hfge w (hQne w hwc)]; ring
      _ ≤ Real.exp K * B := by gcongr; exact hB w hw
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hgd.diffContOnCl hsph
  calc e z * ‖fderiv ℝ (fun w ↦ ‖g w‖) z‖ ≤ e z * (Real.exp K * B / e z / r) := by
        gcongr
        exact h1.trans hC
    _ = Real.exp K * B / r := by
        have : e z ≠ 0 := by positivity
        field_simp

/-- If `|f|` has derivative `≤ B` near the droplet where `f` does not vanish, `f` cannot go from
`1` to `0` along a short segment starting on the droplet, unless `B |z - w| ≥ 1`. -/
private theorem one_le_mul_dist {f : ℂ → ℂ} {S : Set ℂ} {r B : ℝ} {z w : ℂ} (hz : z ∈ S)
    (hfz : f z = 1) (hfw : f w = 0) (hzw : dist z w ≤ r)
    (hcont : ContinuousOn f (cthickening r S)) (hB : 0 ≤ B)
    (hd : ∀ x ∈ cthickening r S, f x ≠ 0 → DifferentiableAt ℝ (fun y ↦ ‖f y‖) x ∧
      ‖fderiv ℝ (fun y ↦ ‖f y‖) x‖ ≤ B) : 1 ≤ B * dist z w := by
  set γ : ℝ → ℂ := fun τ ↦ z + (τ : ℂ) * (w - z) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγS : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ cthickening r S := by
    intro τ hτ
    refine mem_cthickening_of_dist_le _ z _ _ hz ?_
    rw [hγ, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hτ.1, ← dist_eq_norm, dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg hτ.2).trans hzw
  set φ : ℝ → ℝ := fun τ ↦ ‖f (γ τ)‖ with hφ
  have hφc : ContinuousOn φ (Icc 0 1) := (hcont.comp hγc.continuousOn hγS).norm
  -- the first zero of `f` on the segment
  have hZ : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset (hφc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ φ ⁻¹' {0} := by
    refine ⟨right_mem_Icc.2 zero_le_one, ?_⟩
    simp [hφ, hγ, hfw]
  obtain ⟨τ₀, ⟨hτ₀, hφτ₀⟩, hmin⟩ := hZ.exists_isLeast ⟨1, h1⟩
  have hsub : Icc 0 τ₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hτ₀.2
  have hder : ∀ τ ∈ Ico 0 τ₀, ∃ d : ℝ, HasDerivWithinAt φ d (Ici τ) τ ∧ ‖d‖ ≤ B * dist z w := by
    intro τ hτ
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := hsub (Ico_subset_Icc_self hτ)
    have hne : f (γ τ) ≠ 0 := fun h0 ↦
      hτ.2.not_ge (hmin ⟨hτ1, by simp [hφ, h0]⟩)
    obtain ⟨hdiff, hbd⟩ := hd _ (hγS τ hτ1) hne
    have hγd : HasDerivAt γ (w - z) τ := by
      have h := ((hasDerivAt_id τ).ofReal_comp.mul_const (w - z)).const_add z
      simpa [hγ] using h
    refine ⟨_, (hdiff.hasFDerivAt.comp_hasDerivAt τ hγd).hasDerivWithinAt, ?_⟩
    refine (ContinuousLinearMap.le_of_opNorm_le _ hbd _).trans (le_of_eq ?_)
    rw [← dist_eq_norm, dist_comm]
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment (f := φ)
    (f' := fun τ ↦ derivWithin φ (Ici τ) τ) (C := B * dist z w) (hφc.mono hsub)
    (fun τ hτ ↦ (hder τ hτ).choose_spec.1.differentiableWithinAt.hasDerivWithinAt)
    (fun τ hτ ↦ by
      rw [(hder τ hτ).choose_spec.1.derivWithin (uniqueDiffWithinAt_Ici τ)]
      exact (hder τ hτ).choose_spec.2) τ₀ (right_mem_Icc.2 hτ₀.1)
  have h0 : φ 0 = 1 := by simp [hφ, hγ, hfz]
  rw [show φ τ₀ = 0 from hφτ₀, h0, zero_sub, norm_neg, norm_one, sub_zero] at hmv
  exact hmv.trans (mul_le_of_le_one_right (mul_nonneg hB dist_nonneg) hτ₀.2)

/-- A family is uniformly separated if, for some `A, r`, any two of its points at distance `≤ r`
have distance `≥ 1 / (A √n)`. -/
private theorem isUniformlySeparated_of_one_le {Z : ℕ → Finset ℂ} {A r : ℝ} (hA : 0 < A)
    (hr : 0 < r)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Z n, ∀ w ∈ Z n, z ≠ w → dist z w ≤ r →
      1 ≤ A * √n * dist z w) : IsUniformlySeparated Z := by
  have hm : 0 < min r A⁻¹ := lt_min hr (inv_pos.2 hA)
  refine ⟨min r A⁻¹ / 2, by positivity, fun n hn z hz w hw hzw ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ √n := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hn0 : (0 : ℝ) < √n := one_pos.trans_le h1
  have hlt : min r A⁻¹ / 2 < min r A⁻¹ := half_lt_self hm
  rw [div_lt_iff₀ hn0]
  rcases le_or_gt (dist z w) r with hd | hd
  · have h2 : A⁻¹ ≤ dist z w * √n := by
      rw [inv_le_iff_one_le_mul₀ hA]
      linarith [h n hn z hz w hw hzw hd]
    exact hlt.trans_le ((min_le_right _ _).trans h2)
  · exact hlt.trans_le ((min_le_left _ _).trans
      (hd.le.trans (le_mul_of_one_le_right dist_nonneg h1)))

/-- A weighted polynomial is continuous near a point where `Q` is finite and continuous. -/
private theorem continuousOn_of_mem_weightedPoly {t : ℝ} {f : ℂ → ℂ} {U s : Set ℂ}
    (hf : f ∈ weightedPoly Q t) (hQne : ∀ w ∈ U, Q w ≠ ⊤)
    (hq : ContinuousOn (finitePart Q) U) (hs : s ⊆ U) : ContinuousOn f s := by
  obtain ⟨p, hp⟩ := exists_eq_eval_mul_expWeight hf
  have h : ContinuousOn (fun w ↦ p.eval w *
      (Real.exp (-(t / 2 * finitePart Q w)) : ℂ)) U :=
    p.continuous.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hq).neg.rexp)
  refine (h.congr fun w hw ↦ ?_).mono hs
  rw [hp, expWeight, ite_eq_right (hQne w hw)]

namespace IsAdmissible

/-- Uniform bounds of `Q` and of its Laplacian, and Taylor's formula for `Q` and its derivatives,
near the droplet. -/
theorem exists_local_bounds (hQ : IsAdmissible Q) : ∃ r₀ c₀ K : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < c₀ ∧
    0 < K ∧ ContDiffOn ℝ 3 (finitePart Q) (thickening (4 * r₀) (droplet Q)) ∧
    (∀ z ∈ thickening (4 * r₀) (droplet Q), Q z ≠ ⊤ ∧ |finitePart Q z| ≤ K ∧ c₀ ≤ lap Q z ∧
      lap Q z ≤ K) ∧
    ∀ z ∈ cthickening (2 * r₀) (droplet Q), ∀ w ∈ closedBall z r₀,
      |lap Q w - lap Q z| ≤ K * dist w z ∧ ‖holPart Q z w‖ ≤ K * dist w z ∧
      |finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re - lap Q z * dist w z ^ 2| ≤
        K * dist w z ^ 3 ∧
      ‖dz (cplx (finitePart Q)) w - dz (cplx (finitePart Q)) z -
        dz (dz (cplx (finitePart Q))) z * (w - z) - lap Q z * conj (w - z)‖ ≤ K * dist w z ^ 2 ∧
      ‖dz (dz (cplx (finitePart Q))) w - dz (dz (cplx (finitePart Q))) z‖ ≤ K * dist w z := by
  obtain ⟨Λ, hΛ, hSΛ, hne, hq, hpos⟩ := hQ.smooth
  have hS := hQ.isCompact_droplet
  obtain ⟨δ, hδ, hδΛ⟩ := hS.exists_cthickening_subset_open hΛ hSΛ
  set r₀ := min (δ / 5) 1
  have hr₀ : 0 < r₀ := lt_min (by positivity) one_pos
  set K0 := cthickening (5 * r₀) (droplet Q)
  have hK0 : IsCompact K0 := hS.cthickening
  have hK0Λ : K0 ⊆ Λ := by
    refine (cthickening_mono ?_ _).trans hδΛ
    have := min_le_left (δ / 5) 1
    linarith
  have hSK0 : droplet Q ⊆ K0 := self_subset_cthickening _
  have hlapc : ContinuousOn (lap Q) Λ := continuousOn_ddbar hΛ (hq.of_le (by norm_num))
  obtain ⟨zm, hzm, hmin⟩ := hK0.exists_isMinOn (hQ.droplet_nonempty.mono hSK0) (hlapc.mono hK0Λ)
  obtain ⟨B0, hB0⟩ := hK0.exists_bound_of_continuousOn (hq.continuousOn.mono hK0Λ)
  obtain ⟨B2, hB2⟩ := hK0.exists_bound_of_continuousOn (hlapc.mono hK0Λ)
  have hcq : ContDiffOn ℝ 3 (cplx (finitePart Q)) Λ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hq
  have hac : ContDiffOn ℝ 2 (dz (cplx (finitePart Q))) Λ := contDiffOn_dz hΛ hcq (by norm_num)
  have hbc : ContDiffOn ℝ 1 (dz (dz (cplx (finitePart Q)))) Λ :=
    contDiffOn_dz hΛ hac (by norm_num)
  obtain ⟨A, hA⟩ := hK0.exists_bound_of_continuousOn (hac.continuousOn.mono hK0Λ)
  obtain ⟨B, hB⟩ := hK0.exists_bound_of_continuousOn (hbc.continuousOn.mono hK0Λ)
  obtain ⟨M, hM0, hM⟩ := exists_taylor_bounds hΛ hq hK0 hK0Λ
  have hzmK := hK0Λ hzm
  set K := max B0 0 + max B2 0 + max A 0 + max B 0 + M + 1
  have h0 := le_max_right B0 0
  have h2 := le_max_right B2 0
  have h3 := le_max_right A 0
  have h4 := le_max_right B 0
  have hth : thickening (4 * r₀) (droplet Q) ⊆ K0 :=
    (thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
  refine ⟨r₀, lap Q zm, K, hr₀, min_le_right _ _, hpos zm hzmK, by positivity,
    hq.mono (hth.trans hK0Λ), fun z hz ↦ ?_, fun z hz w hw ↦ ?_⟩
  · have hzK := hth hz
    refine ⟨hne z (hK0Λ hzK), ?_, hmin hzK, ?_⟩
    · have := (hB0 z hzK).trans (le_max_left B0 0)
      rw [Real.norm_eq_abs] at this
      linarith
    · have := (le_abs_self _).trans ((Real.norm_eq_abs (lap Q z) ▸ hB2 z hzK).trans
        (le_max_left B2 0))
      linarith
  · have hsub : closedBall z r₀ ⊆ K0 := by
      refine fun x hx ↦ ?_
      have h1 : x ∈ cthickening r₀ (cthickening (2 * r₀) (droplet Q)) :=
        mem_cthickening_of_dist_le x z r₀ _ hz hx
      exact cthickening_mono (by linarith) _
        (cthickening_cthickening_subset hr₀.le (by positivity) _ h1)
    have hzK := hsub (mem_closedBall_self hr₀.le)
    have hMK : M ≤ K := by linarith
    obtain ⟨t1, t2, t3, t4⟩ := hM z r₀ hsub w hw
    refine ⟨t1.trans (by gcongr), ?_, t2.trans (by gcongr), t3.trans (by gcongr),
      t4.trans (by gcongr)⟩
    have hwz : dist w z ≤ 1 := (mem_closedBall.1 hw).trans (min_le_right _ _)
    have ha := (hA z hzK).trans (le_max_left A 0)
    have hb := (hB z hzK).trans (le_max_left B 0)
    calc ‖holPart Q z w‖
        ≤ ‖dz (cplx (finitePart Q)) z * (w - z)‖ +
          ‖dz (dz (cplx (finitePart Q))) z / 2 * (w - z) ^ 2‖ := norm_add_le _ _
      _ = ‖dz (cplx (finitePart Q)) z‖ * dist w z +
          ‖dz (dz (cplx (finitePart Q))) z‖ / 2 * dist w z ^ 2 := by
          rw [norm_mul, norm_mul, norm_div, norm_pow, ← dist_eq_norm, Complex.norm_two]
      _ ≤ max A 0 * dist w z + max B 0 * dist w z := by
          refine add_le_add (by gcongr) (mul_le_mul ?_ ?_ (by positivity) h4)
          · linarith [norm_nonneg (dz (dz (cplx (finitePart Q))) z)]
          · exact pow_le_of_le_one dist_nonneg hwz two_ne_zero
      _ ≤ K * dist w z := by
          rw [← add_mul]
          gcongr
          linarith

/-- Weighted polynomials are continuous near the droplet. -/
private theorem exists_continuousOn (hQ : IsAdmissible Q) : ∃ r₁ > (0 : ℝ), ∀ t : ℝ,
    ∀ f ∈ weightedPoly Q t, ContinuousOn f (cthickening r₁ (droplet Q)) := by
  obtain ⟨r₀, c₀, K, hr₀, -, -, -, hq, hb, -⟩ := hQ.exists_local_bounds
  exact ⟨r₀, hr₀, fun t f hf ↦ continuousOn_of_mem_weightedPoly hf (fun w hw ↦ (hb w hw).1)
    hq.continuousOn (cthickening_subset_thickening' (by positivity) (by linarith) _)⟩

/-- Lemma 2.9 for weighted polynomials, near the droplet. -/
theorem exists_norm_sq_le_setIntegral_ball (hQ : IsAdmissible Q) : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ t > 0, ∀ f ∈ weightedPoly Q t, ∀ z ∈ cthickening r₀ (droplet Q), ∀ r > 0, r ≤ r₀ →
      t * r ^ 2 ≤ 1 →
        ‖f z‖ ^ 2 ≤ C / r ^ 2 * ∫ w in ball z r, ‖f w‖ ^ 2 ∂areaMeasure := by
  obtain ⟨r₀, c₀, K, hr₀, -, -, hK, hq, hb, -⟩ := hQ.exists_local_bounds
  refine ⟨r₀, Real.exp K, hr₀, Real.exp_pos K, fun t ht f hf z hz r hr hrr htr ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_eq_eval_mul_expWeight hf
  have hsub : closedBall z r ⊆ thickening (4 * r₀) (droplet Q) := fun x hx ↦ by
    have h1 : x ∈ cthickening r₀ (cthickening r₀ (droplet Q)) :=
      mem_cthickening_of_dist_le x z r₀ _ hz ((mem_closedBall.1 hx).trans hrr)
    exact cthickening_subset_thickening' (by positivity) (by linarith) _
      (cthickening_cthickening_subset hr₀.le hr₀.le _ h1)
  have hbsub : ball z r ⊆ thickening (4 * r₀) (droplet Q) := ball_subset_closedBall.trans hsub
  have hnorm : ∀ w ∈ thickening (4 * r₀) (droplet Q),
      ‖f w‖ ^ 2 = ‖p.eval w‖ ^ 2 * Real.exp (-(t * finitePart Q w)) := by
    intro w hw
    rw [hp, norm_mul, mul_pow, expWeight, ite_eq_right (hb w hw).1, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hint : IntegrableOn (fun w ↦ ‖p.eval w‖ ^ 2 * Real.exp (-(t * finitePart Q w)))
      (ball z r) areaMeasure := by
    have hc : ContinuousOn (fun w ↦ ‖p.eval w‖ ^ 2 * Real.exp (-(t * finitePart Q w)))
        (closedBall z r) :=
      (p.continuous.norm.pow 2).continuousOn.mul
        (continuousOn_const.mul (hq.continuousOn.mono hsub)).neg.rexp
    have h := (hc.integrableOn_compact (μ := volume) (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
    rw [IntegrableOn, areaMeasure, Measure.restrict_smul]
    exact h.smul_measure ENNReal.ofReal_ne_top
  have h := norm_sq_mul_exp_le_setIntegral (q := finitePart Q) (z := z) (K := K) (t := t) hr ht.le
    hK.le ((hq.of_le (by norm_num)).mono hbsub) (fun w hw ↦ (hb w (hbsub hw)).2.2.2)
    (u := fun w ↦ p.eval w) p.differentiable.differentiableOn hint
  have hz' := hbsub (mem_ball_self hr)
  rw [← hnorm z hz', setIntegral_congr_fun measurableSet_ball
    (fun w hw ↦ (hnorm w (hbsub hw)).symm)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun w ↦ by positivity))
  gcongr
  calc t * K * r ^ 2 = K * (t * r ^ 2) := by ring
    _ ≤ K := mul_le_of_le_one_right hK.le htr

/-- **Lemma 2.9**, formula (2.2): the sum over a set of points of the droplet with mutual distances
`≥ 2r` is controlled by the integral over the discs of radius `r`. -/
theorem exists_sum_norm_sq_le (hQ : IsAdmissible Q) : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ t > 0, ∀ f ∈ weightedPoly Q t, ∀ r > 0, r ≤ r₀ → t * r ^ 2 ≤ 1 → ∀ Z : Finset ℂ,
      (Z : Set ℂ) ⊆ droplet Q → (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 2 * r ≤ dist z w) →
      ∀ U : Set ℂ, (∀ z ∈ Z, ball z r ⊆ U) →
        ∑ z ∈ Z, ‖f z‖ ^ 2 ≤ C / r ^ 2 * ∫ w in U, ‖f w‖ ^ 2 ∂areaMeasure := by
  obtain ⟨r₀, C, hr₀, hC, h⟩ := hQ.exists_norm_sq_le_setIntegral_ball
  refine ⟨r₀, C, hr₀, hC, fun t ht f hf r hr hrr htr Z hZ hsep U hU ↦ ?_⟩
  have hint : Integrable (fun w ↦ ‖f w‖ ^ 2) areaMeasure :=
    ((hQ.isL2Space_weightedPoly ht).memLp f hf).norm.integrable_sq
  have hdisj : (Z : Set ℂ).Pairwise (Function.onFun Disjoint fun z ↦ ball z r) :=
    fun z hz w hw hne ↦ ball_disjoint_ball (by linarith [hsep z hz w hw hne])
  calc ∑ z ∈ Z, ‖f z‖ ^ 2
      ≤ ∑ z ∈ Z, C / r ^ 2 * ∫ w in ball z r, ‖f w‖ ^ 2 ∂areaMeasure :=
        Finset.sum_le_sum fun z hz ↦
          h t ht f hf z (self_subset_cthickening _ (hZ hz)) r hr hrr htr
    _ = C / r ^ 2 * ∫ w in ⋃ z ∈ Z, ball z r, ‖f w‖ ^ 2 ∂areaMeasure := by
        rw [← Finset.mul_sum, integral_biUnion_finset Z (fun _ _ ↦ measurableSet_ball) hdisj
          fun _ _ ↦ hint.integrableOn]
    _ ≤ C / r ^ 2 * ∫ w in U, ‖f w‖ ^ 2 ∂areaMeasure :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hint.integrableOn
          (ae_of_all _ fun w ↦ by positivity) (ae_of_all _ (iUnion₂_subset hU))) (by positivity)

/-- The radius `min 1 (r₀ √t₀) / √t` of the discs used in Lemma 3.1 and Lemma 2.10. -/
private theorem radius_bounds {r₀ t₀ t : ℝ} (hr₀ : 0 < r₀) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    0 < min 1 (r₀ * √t₀) / √t ∧ min 1 (r₀ * √t₀) / √t ≤ r₀ ∧
      t * (min 1 (r₀ * √t₀) / √t) ^ 2 ≤ 1 := by
  have htpos : 0 < t := ht₀.trans_le ht
  have hm : 0 < min 1 (r₀ * √t₀) := lt_min one_pos (by positivity)
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hr₀.le)
  · rw [div_pow, Real.sq_sqrt htpos.le, mul_div_cancel₀ _ htpos.ne']
    exact pow_le_one₀ hm.le (min_le_left _ _)

/-- The common part of the two inequalities of Lemma 3.1: the gradient of `|f|` near the droplet
is controlled by `|f|` on a circle of radius `r ≤ t^(-1/2)`. -/
private theorem exists_norm_fderiv_le_of_sphere (hQ : IsAdmissible Q) :
    ∃ r₁ K : ℝ, 0 < r₁ ∧ 0 < K ∧ ∀ t > (0 : ℝ), ∀ f ∈ weightedPoly Q t,
      ∀ z ∈ cthickening r₁ (droplet Q), f z ≠ 0 → ∀ r > 0, r ≤ r₁ → t * r ^ 2 ≤ 1 → ∀ B : ℝ,
        (∀ w ∈ sphere z r, ‖f w‖ ≤ B) →
        DifferentiableAt ℝ (fun w ↦ ‖f w‖) z ∧
          ‖fderiv ℝ (fun w ↦ ‖f w‖) z‖ ≤ Real.exp K * B / r := by
  obtain ⟨r₀, c₀, K, hr₀, hr₀1, -, hK, hq, hb, htay⟩ := hQ.exists_local_bounds
  refine ⟨r₀, K, hr₀, hK, fun t ht f hf z hz hfz r hr hrr htr B hB ↦ ?_⟩
  have hz2 : z ∈ cthickening (2 * r₀) (droplet Q) := cthickening_mono (by linarith) _ hz
  have hsub : closedBall z r ⊆ thickening (4 * r₀) (droplet Q) := fun x hx ↦ by
    have h1 : x ∈ cthickening r₀ (cthickening r₀ (droplet Q)) :=
      mem_cthickening_of_dist_le x z r₀ _ hz ((mem_closedBall.1 hx).trans hrr)
    exact cthickening_subset_thickening' (by positivity) (by linarith) _
      (cthickening_cthickening_subset hr₀.le hr₀.le _ h1)
  have hzU := hsub (mem_closedBall_self hr.le)
  exact norm_fderiv_norm_le hf ht hr htr (hrr.trans hr₀1) hK.le (fun w hw ↦ (hb w (hsub hw)).1)
    ((hq.contDiffAt (isOpen_thickening.mem_nhds hzU)).differentiableAt (by norm_num))
    (hb z hzU).2.2.2
    (fun w hw ↦ (htay z hz2 w (closedBall_subset_closedBall hrr hw)).2.2.1) hfz hB

/-- **Lemma 3.1**, formula (3.1), near the droplet. -/
theorem exists_norm_fderiv_le_sup (hQ : IsAdmissible Q) : ∃ r₀ > (0 : ℝ), ∀ t₀ > (0 : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ t₀, ∀ f ∈ weightedPoly Q t, ∀ M : ℝ, (∀ w, ‖f w‖ ≤ M) →
      ∀ z ∈ cthickening r₀ (droplet Q), f z ≠ 0 →
        DifferentiableAt ℝ (fun w ↦ ‖f w‖) z ∧ ‖fderiv ℝ (fun w ↦ ‖f w‖) z‖ ≤ C * √t * M := by
  obtain ⟨r₁, K, hr₁, -, h⟩ := hQ.exists_norm_fderiv_le_of_sphere
  refine ⟨r₁, hr₁, fun t₀ ht₀ ↦ ?_⟩
  refine ⟨Real.exp K / min 1 (r₁ * √t₀), by positivity, fun t ht f hf M hM z hz hfz ↦ ?_⟩
  have htpos : 0 < t := ht₀.trans_le ht
  obtain ⟨hr, hrr, htr⟩ := radius_bounds hr₁ ht₀ ht
  have h' := h t htpos f hf z hz hfz _ hr hrr htr M fun w _ ↦ hM w
  refine ⟨h'.1, h'.2.trans (le_of_eq ?_)⟩
  have : √t ≠ 0 := by positivity
  field_simp

/-- **Lemma 3.1**, formula (3.2), near the droplet. -/
theorem exists_norm_fderiv_le_L2 (hQ : IsAdmissible Q) : ∃ r₀ > (0 : ℝ), ∀ t₀ > (0 : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ t₀, ∀ f ∈ weightedPoly Q t,
      ∀ z ∈ cthickening r₀ (droplet Q), f z ≠ 0 →
        DifferentiableAt ℝ (fun w ↦ ‖f w‖) z ∧
        ‖fderiv ℝ (fun w ↦ ‖f w‖) z‖ ≤ C * t * √(∫ w, ‖f w‖ ^ 2 ∂areaMeasure) := by
  obtain ⟨r₁, K, hr₁, -, h⟩ := hQ.exists_norm_fderiv_le_of_sphere
  obtain ⟨r₂, C₂, hr₂, hC₂, h₂⟩ := hQ.exists_norm_sq_le_setIntegral_ball
  set r₃ := min r₁ (r₂ / 2)
  have hr₃ : 0 < r₃ := lt_min hr₁ (by positivity)
  refine ⟨r₃, hr₃, fun t₀ ht₀ ↦ ?_⟩
  set m := min 1 (r₃ * √t₀) with hmdef
  have hm : 0 < m := lt_min one_pos (by positivity)
  refine ⟨Real.exp K * √C₂ / m ^ 2, by positivity, fun t ht f hf z hz hfz ↦ ?_⟩
  have htpos : 0 < t := ht₀.trans_le ht
  obtain ⟨hr, hrr, htr⟩ := radius_bounds hr₃ ht₀ ht
  rw [← hmdef] at hr hrr htr
  set r := m / √t with hrdef
  set I := ∫ w, ‖f w‖ ^ 2 ∂areaMeasure
  have hint : Integrable (fun w ↦ ‖f w‖ ^ 2) areaMeasure :=
    ((hQ.isL2Space_weightedPoly htpos).memLp f hf).norm.integrable_sq
  have hr2 : r ≤ r₂ / 2 := hrr.trans (min_le_right _ _)
  have hsph : ∀ w ∈ sphere z r, ‖f w‖ ≤ √C₂ / r * √I := by
    intro w hw
    have hw' : w ∈ cthickening r₂ (droplet Q) := by
      have h1 : w ∈ cthickening (r₂ / 2) (cthickening (r₂ / 2) (droplet Q)) :=
        mem_cthickening_of_dist_le w z _ _ (cthickening_mono (min_le_right _ _) _ hz)
          ((mem_sphere.1 hw).le.trans hr2)
      have h2 := cthickening_cthickening_subset (by positivity) (by positivity) _ h1
      rwa [add_halves] at h2
    have h3 := h₂ t htpos f hf w hw' r hr (hr2.trans (by linarith)) htr
    have h4 : ‖f w‖ ^ 2 ≤ C₂ / r ^ 2 * I :=
      h3.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
        (ae_of_all _ fun w ↦ by positivity)) (by positivity))
    have h5 := Real.le_sqrt_of_sq_le h4
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_div hC₂.le, Real.sqrt_sq hr.le] at h5
  have h' := h t htpos f hf z (cthickening_mono (min_le_left _ _) _ hz) hfz r hr
    (hrr.trans (min_le_left _ _)) htr _ hsph
  refine ⟨h'.1, h'.2.trans (le_of_eq ?_)⟩
  have h7 : √t ^ 2 = t := Real.sq_sqrt htpos.le
  rw [hrdef]
  field_simp
  rw [h7, mul_comm]

/-- **Lemma 2.1**: an interpolating family contained in the droplet is uniformly separated. -/
theorem lemma2_1 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) {Z : ℕ → Finset ℂ}
    (hZ : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (h : IsInterpolating Q ρ Z) :
    IsUniformlySeparated Z := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨r₁, hr₁, hL⟩ := hQ.exists_norm_fderiv_le_L2
  obtain ⟨r₂, hr₂, hcont⟩ := hQ.exists_continuousOn
  obtain ⟨C₁, hC₁, hL'⟩ := hL ρ hρ
  set C₀ := max C 1
  have hC₀pos : 0 < C₀ := one_pos.trans_le (le_max_right _ _)
  set A := C₁ * √C₀ * √ρ with hAdef
  have hA : 0 < A := by positivity
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine isUniformlySeparated_of_one_le hA hr fun n hn z hz w hw hzw hd ↦ ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t := (n : ℝ) * ρ
  have ht : ρ ≤ t := le_mul_of_one_le_left hρ.le hn1
  have htpos : 0 < t := hρ.trans_le ht
  obtain ⟨f, hf, hval, hint⟩ := hC n hn (Pi.single z 1)
  have hsum : ∑ x ∈ Z n, ‖(Pi.single z 1 : ℂ → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single_of_mem z hz fun x _ hx ↦ by simp [hx]]
    simp
  rw [hsum, mul_one] at hint
  have hI : √(∫ x, ‖f x‖ ^ 2 ∂areaMeasure) ≤ √C₀ / √t := by
    rw [← Real.sqrt_div hC₀pos.le]
    refine Real.sqrt_le_sqrt (hint.trans ?_)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) htpos.le
  have h1 := one_le_mul_dist (f := f) (B := A * √n) (hZ n hz) (by simp [hval z hz])
    (by simp [hval w hw, hzw.symm]) hd
    ((hcont t f hf).mono (cthickening_mono (min_le_right _ _) _)) (by positivity) fun x hx hfx ↦ by
      obtain ⟨hdx, hbx⟩ := hL' t ht f hf x (cthickening_mono (min_le_left _ _) _ hx) hfx
      refine ⟨hdx, hbx.trans ((mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq ?_))⟩
      have h2 : √t = √n * √ρ := Real.sqrt_mul (Nat.cast_nonneg n) ρ
      have h3 : √t ≠ 0 := by positivity
      have h4 : C₁ * t * (√C₀ / √t) = C₁ * √C₀ * √t := by
        rw [← mul_div_assoc, div_eq_iff h3]
        linear_combination (-(C₁ * √C₀)) * Real.sq_sqrt htpos.le
      rw [h4, h2, hAdef]
      ring
  exact h1

/-- **Lemma 2.5 (1)** and Lemma 6.1: a family of Fekete sets is uniformly separated. -/
theorem lemma2_5_separated (hQ : IsAdmissible Q) {F : ℕ → Finset ℂ}
    (hF : ∀ n, IsFekete Q n (F n)) : IsUniformlySeparated F := by
  obtain ⟨r₁, hr₁, hL⟩ := hQ.exists_norm_fderiv_le_sup
  obtain ⟨r₂, hr₂, hcont⟩ := hQ.exists_continuousOn
  obtain ⟨C₁, hC₁, hL'⟩ := hL 1 one_pos
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine isUniformlySeparated_of_one_le hC₁ hr fun n hn z hz w hw hzw hd ↦ ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨l, hl, hδ, hle, -⟩ := hQ.exists_lagrange (hF n)
  have hgap : ∀ x, gapWeight Q ((n : ℝ) / 2) x ≤ 1 := by
    intro x
    unfold gapWeight
    split_ifs with hx
    · exact zero_le_one
    · rw [Real.exp_le_one_iff, neg_nonpos]
      refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
      have h := hQ.equilibriumPotential_le x
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 hx
      rw [← hy, WithTop.coe_le_coe] at h
      simpa [finitePart, ← hy] using h
  refine one_le_mul_dist (f := l z) (hQ.theorem1_1_subset (hF n) hz) (by simp [hδ z hz z hz])
    (by simp [hδ z hz w hw, hzw]) hd
    ((hcont n _ (hl z hz)).mono (cthickening_mono (min_le_right _ _) _)) (by positivity)
    fun x hx hfx ↦ ?_
  have h := hL' n hn1 _ (hl z hz) 1 (fun y ↦ (hle z hz y).trans (hgap y)) x
    (cthickening_mono (min_le_left _ _) _ hx) hfx
  rwa [mul_one] at h

/-- The uniform bound `𝐊ₜ(z, w) ≤ C t e^{-t(Q-Q̂)(z)/2} e^{-t(Q-Q̂)(w)/2}`: **Lemma 2.10 (i)**. -/
theorem lemma2_10_i (hQ : IsAdmissible Q) {t₀ : ℝ} (ht₀ : 0 < t₀) : ∃ C : ℝ, 0 < C ∧
    ∀ t ≥ t₀, ∀ z w, ‖corrKernel Q t z w‖ ≤
      C * t * gapWeight Q (t / 2) z * gapWeight Q (t / 2) w := by
  obtain ⟨r₀, C₀, hr₀, hC₀, h⟩ := hQ.exists_norm_sq_le_setIntegral_ball
  refine ⟨C₀ / min 1 (r₀ * √t₀) ^ 2, by positivity, fun t ht z w ↦ ?_⟩
  set C := C₀ / min 1 (r₀ * √t₀) ^ 2 with hCdef
  have htpos : 0 < t := ht₀.trans_le ht
  have hH := hQ.isL2Space_weightedPoly htpos
  obtain ⟨hr, hrr, htr⟩ := radius_bounds hr₀ ht₀ ht
  set r := min 1 (r₀ * √t₀) / √t with hrdef
  have hCr : C₀ / r ^ 2 = C * t := by
    rw [hCdef, hrdef, div_pow, Real.sq_sqrt htpos.le]
    field_simp
  -- the diagonal on the droplet
  have hdiag : ∀ x ∈ droplet Q, ‖kernel areaMeasure (weightedPoly Q t) x x‖ ≤ C * t := by
    intro x hx
    refine hH.norm_kernel_self_le (by positivity) fun f hf ↦ ?_
    have hint : Integrable (fun w ↦ ‖f w‖ ^ 2) areaMeasure := (hH.memLp f hf).norm.integrable_sq
    have h1 := h t htpos f hf x (self_subset_cthickening _ hx) r hr hrr htr
    rw [hCr] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
      (ae_of_all _ fun w ↦ by positivity)) (by positivity))
  have hSS : ∀ x ∈ droplet Q, ∀ y ∈ droplet Q,
      ‖kernel areaMeasure (weightedPoly Q t) x y‖ ≤ C * t := by
    intro x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [sq (C * t)]
    exact (hH.norm_kernel_sq_le x y).trans
      (mul_le_mul (hdiag x hx) (hdiag y hy) (norm_nonneg _) (by positivity))
  -- the maximum principle in each variable
  have hsymm : ∀ x y, ‖kernel areaMeasure (weightedPoly Q t) x y‖ =
      ‖kernel areaMeasure (weightedPoly Q t) y x‖ := hH.norm_kernel_comm
  have hS : ∀ y ∈ droplet Q, ∀ x, ‖kernel areaMeasure (weightedPoly Q t) x y‖ ≤
      C * t * gapWeight Q (t / 2) x := fun y hy x ↦
    hQ.lemma2_8 htpos (hH.kernel_mem y) (fun v hv ↦ hSS v hv y hy) x
  have h2 := hQ.lemma2_8 htpos (hH.kernel_mem z) (M := C * t * gapWeight Q (t / 2) z)
    (fun v hv ↦ (hsymm v z).trans_le (hS v hv z)) w
  rw [corrKernel, hsymm]
  exact h2

end IsAdmissible

end WeightedFekete

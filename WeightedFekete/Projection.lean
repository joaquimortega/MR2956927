/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Local
public import AnalysisToolkit.Dbar.Approximation
import AnalysisToolkit.Complex.Polar
import AnalysisToolkit.Complex.Wirtinger.Basic
import AnalysisToolkit.Complex.Wirtinger.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution

/-!
# Weights for Hörmander's theorem and the weighted estimate for the projection

`exists_weight` replaces the potential `tQ` by a smooth subharmonic function of logarithmic growth
which is comparable to `tQ` on a disc contained in the droplet. With it, Hörmander's theorem gives
an estimate for `g - Pₜg`, where `Pₜ` is the orthogonal projection on the weighted polynomials,
with an additional weight `e^ψ` (the "well-known version of Hörmander's estimate" of the Appendix).

## Implementation notes

* `exists_polynomial_of_integrableOn`: instead of the orthogonal expansion of `∫ |f|²` on circles,
  one coefficient is estimated by the quadratic mean on a circle (`|a_k|² s^{2k} ≤ avg |f|²`, from
  the Cauchy estimate and Cauchy–Schwarz); the rest is as in the blueprint.
* `exists_weight`: the lower bound of `∂∂̄` of the regularization is obtained by differentiating
  under the integral sign, after replacing the glued function near the small disc by a global `C²`
  function with compact support.
-/

public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped ComplexConjugate Convolution Topology ContDiff

namespace WeightedFekete

/-! ### Entire functions with a weighted `L²` bound -/

/-- Cauchy–Schwarz for the mean value on a circle. -/
private theorem sq_circleAverage_norm_le {f : ℂ → ℂ} (hf : Continuous f) (s : ℝ) :
    Real.circleAverage (fun z ↦ ‖f z‖) 0 s ^ 2 ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s := by
  set m := Real.circleAverage (fun z ↦ ‖f z‖) 0 s with hm
  have : Continuous fun θ ↦ ‖f (circleMap 0 s θ)‖ := by fun_prop
  have h0 : (0 : ℝ) ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, (‖f (circleMap 0 s θ)‖ - m) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi, (‖f (circleMap 0 s θ)‖ - m) ^ 2 =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap 0 s θ)‖ ^ 2) -
        2 * m * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap 0 s θ)‖) +
          2 * Real.pi * m ^ 2 := by
    simp_rw [sub_sq]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const,
      show (fun θ ↦ 2 * ‖f (circleMap 0 s θ)‖ * m) =
        fun θ ↦ 2 * m * ‖f (circleMap 0 s θ)‖ from funext fun θ ↦ by ring,
      intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap 0 s θ)‖ = 2 * Real.pi * m := by
    rw [hm, Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  rw [Real.circleAverage_def (f := fun z ↦ ‖f z‖ ^ 2), smul_eq_mul,
    le_inv_mul_iff₀ Real.two_pi_pos]
  rw [h1, h2] at h0
  nlinarith

/-- The `k`-th Taylor coefficient is controlled by the quadratic mean on a circle. -/
private theorem sq_coeff_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) {s : ℝ}
    (hs : 0 < s) : ‖cauchyPowerSeries f 0 1 k‖ ^ 2 * s ^ (2 * k) ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s := by
  have h1 := (hf.hasFPowerSeriesOnBall 0 (R := 1) one_pos).hasFPowerSeriesAt
  have h2 := (hf.hasFPowerSeriesOnBall 0 (R := s.toNNReal)
    (Real.toNNReal_pos.2 hs)).hasFPowerSeriesAt
  rw [Real.coe_toNNReal _ hs.le, NNReal.coe_one] at *
  have e := h1.eq_formalMultilinearSeries h2
  have h3 := norm_cauchyPowerSeries_le f 0 s k
  rw [← e, abs_of_pos hs] at h3
  change _ ≤ Real.circleAverage (fun z ↦ ‖f z‖) 0 s * s⁻¹ ^ k at h3
  have h4 : ‖cauchyPowerSeries f 0 1 k‖ * s ^ k ≤ Real.circleAverage (fun z ↦ ‖f z‖) 0 s := by
    rwa [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs k)] at h3
  have h5 := (pow_le_pow_left₀ (by positivity) h4 2).trans
    (sq_circleAverage_norm_le hf.continuous s)
  rwa [mul_pow, ← pow_mul, mul_comm k] at h5

private theorem continuous_circleAverage_radius {F : ℂ → ℝ} (hF : Continuous F) (c : ℂ) :
    Continuous fun s ↦ Real.circleAverage F c s := by
  unfold Real.circleAverage
  have h : Continuous fun s ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap c s θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s θ ↦ F (circleMap c s θ)) (by unfold circleMap; fun_prop) _ _
  exact (continuous_const (y := (2 * Real.pi)⁻¹)).smul h

/-- A radial lower bound for the weight. -/
private theorem min_mul_rpow_le {t s : ℝ} (hs : 1 ≤ s) :
    min 1 ((2 : ℝ) ^ (-t - 1)) * (s ^ 2) ^ (-t - 1) ≤ (1 + s ^ 2) ^ (-t - 1) := by
  have hs2 : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs
  rcases le_total (-t - 1) 0 with h | h
  · calc min 1 ((2 : ℝ) ^ (-t - 1)) * (s ^ 2) ^ (-t - 1)
        ≤ (2 : ℝ) ^ (-t - 1) * (s ^ 2) ^ (-t - 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (2 * s ^ 2) ^ (-t - 1) := (Real.mul_rpow zero_le_two (by positivity)).symm
      _ ≤ (1 + s ^ 2) ^ (-t - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h
  · calc min 1 ((2 : ℝ) ^ (-t - 1)) * (s ^ 2) ^ (-t - 1)
        ≤ 1 * (s ^ 2) ^ (-t - 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (1 + s ^ 2) ^ (-t - 1) := by
          rw [one_mul]
          exact Real.rpow_le_rpow (by positivity) (by linarith) h

/-- The Taylor coefficients of order `≥ t` vanish. -/
private theorem coeff_eq_zero_of_integrableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t R : ℝ}
    (h : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-t - 1)) (closedBall 0 R)ᶜ)
    {k : ℕ} (hk : t ≤ k) : cauchyPowerSeries f 0 1 k = 0 := by
  by_contra h0
  set F : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-t - 1) with hFdef
  have hFc : Continuous F := by
    have := hf.continuous
    refine (this.norm.pow 2).mul (Continuous.rpow_const (by fun_prop) fun z ↦ Or.inl ?_)
    positivity
  have hF0 (z) : 0 ≤ F z := by positivity
  set R' := max R 1
  have hR'1 : 1 ≤ R' := le_max_right _ _
  set c := ‖cauchyPowerSeries f 0 1 k‖ ^ 2 * min 1 ((2 : ℝ) ^ (-t - 1)) with hc
  have hc0 : 0 < c :=
    mul_pos (pow_pos (norm_pos_iff.2 h0) 2) (lt_min one_pos (by positivity))
  have havg (s : ℝ) (hs : R' ≤ s) : c * s⁻¹ ^ 2 ≤ Real.circleAverage F 0 s := by
    have hs1 : 1 ≤ s := hR'1.trans hs
    have hs0 : 0 < s := one_pos.trans_le hs1
    have e : Real.circleAverage F 0 s =
        (1 + s ^ 2) ^ (-t - 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      rw [abs_of_pos hs0, mem_sphere_zero_iff_norm] at hz
      simp [hFdef, hz, mul_comm]
    have hpow : s⁻¹ ^ 2 ≤ s ^ (2 * k) * (s ^ 2) ^ (-t - 1) := by
      rw [← Real.rpow_natCast s (2 * k), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le,
        ← Real.rpow_add hs0, inv_pow, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le]
      refine Real.rpow_le_rpow_of_exponent_le hs1 ?_
      push_cast
      linarith
    rw [e]
    calc c * s⁻¹ ^ 2 ≤ c * (s ^ (2 * k) * (s ^ 2) ^ (-t - 1)) :=
          mul_le_mul_of_nonneg_left hpow hc0.le
      _ = (min 1 ((2 : ℝ) ^ (-t - 1)) * (s ^ 2) ^ (-t - 1)) *
          (‖cauchyPowerSeries f 0 1 k‖ ^ 2 * s ^ (2 * k)) := by rw [hc]; ring
      _ ≤ _ := mul_le_mul (min_mul_rpow_le hs1) (sq_coeff_le_circleAverage hf k hs0)
          (by positivity) (by positivity)
  -- the integrals over large discs are bounded
  set M := (∫ z in closedBall 0 R', F z) + ∫ z in (closedBall 0 R)ᶜ, F z
  have hbound (T : ℝ) : ∫ z in ball 0 T, F z ≤ M := by
    have hi1 : IntegrableOn F (closedBall 0 R') :=
      hFc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hsub : ball (0 : ℂ) T ⊆ closedBall 0 R' ∪ ball 0 T \ closedBall 0 R' := by
      rw [union_sdiff_self]; exact subset_union_right
    have hsub2 : ball (0 : ℂ) T \ closedBall 0 R' ⊆ (closedBall 0 R)ᶜ := fun z hz hz' ↦
      hz.2 (closedBall_subset_closedBall (le_max_left _ _) hz')
    have hi2 : IntegrableOn F (ball 0 T \ closedBall 0 R') := h.mono_set hsub2
    refine (setIntegral_mono_set (hi1.union hi2) (.of_forall hF0) (.of_forall hsub)).trans ?_
    rw [setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_closedBall) hi1 hi2]
    exact add_le_add le_rfl (setIntegral_mono_set h (.of_forall hF0) (.of_forall hsub2))
  -- but they grow logarithmically
  have hlow (T : ℝ) (hT : R' ≤ T) : 2 * Real.pi * c * Real.log (T / R') ≤ M := by
    have hR'0 : 0 < R' := one_pos.trans_le hR'1
    have hT0 : 0 ≤ T := hR'0.le.trans hT
    refine le_trans ?_ (hbound T)
    rw [setIntegral_ball_eq_intervalIntegral_circleAverage 0 hT0
      ((hFc.continuousOn.integrableOn_compact (isCompact_closedBall 0 T)).mono_set
        ball_subset_closedBall)]
    have hg : Continuous fun s ↦ (2 * Real.pi * s) • Real.circleAverage F 0 s :=
      (continuous_const.mul continuous_id).smul (continuous_circleAverage_radius hFc 0)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 R')
      (hg.intervalIntegrable R' T)]
    refine le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg hR'0.le fun s hs ↦ ?_) ?_
    · exact smul_nonneg (mul_nonneg Real.two_pi_pos.le hs.1)
        (Real.circleAverage_nonneg_of_nonneg fun z _ ↦ hF0 z)
    rw [← integral_inv_of_pos hR'0 (hR'0.trans_le hT), ← intervalIntegral.integral_const_mul]
    have h0T : (0 : ℝ) ∉ uIcc R' T := by
      rw [uIcc_of_le hT]; exact fun h ↦ hR'0.not_ge h.1
    refine intervalIntegral.integral_mono_on hT
      ((intervalIntegral.intervalIntegrable_inv (fun s hs h ↦ h0T (h ▸ hs))
        continuousOn_id).const_mul _) (hg.intervalIntegrable _ _) fun s hs ↦ ?_
    have hs0 : 0 < s := hR'0.trans_le hs.1
    calc 2 * Real.pi * c * s⁻¹ = (2 * Real.pi * s) • (c * s⁻¹ ^ 2) := by
          rw [smul_eq_mul]; field_simp
      _ ≤ _ := smul_le_smul_of_nonneg_left (havg s hs.1) (by positivity)
  have hR'0 : 0 < R' := one_pos.trans_le hR'1
  have hlim : Tendsto (fun T ↦ 2 * Real.pi * c * Real.log (T / R')) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hR'0)).const_mul_atTop
      (by positivity)
  obtain ⟨T, hT1, hT2⟩ :=
    ((hlim.eventually_gt_atTop M).and (eventually_ge_atTop R')).exists
  exact (hlow T hT2).not_gt hT1

/-- An entire function with `∫_{|z| > R} |f|² (1 + |z|²)^{-t-1} < ∞` is a polynomial of degree
`< t`; if `t ≤ 0` it is `0`. -/
theorem exists_polynomial_of_integrableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t R : ℝ}
    (h : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-t - 1)) (closedBall 0 R)ᶜ) :
    ∃ p ∈ Polynomial.degreeLT ℂ ⌈t⌉₊, ∀ z, f z = p.eval z := by
  set a := fun k ↦ (cauchyPowerSeries f 0 1).coeff k with ha
  set p : Polynomial ℂ := ∑ k ∈ Finset.range ⌈t⌉₊, Polynomial.C (a k) * Polynomial.X ^ k with hp
  refine ⟨p, Polynomial.mem_degreeLT.2 ?_, fun z ↦ ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    exact fun k hk ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  have hs := (hf.hasFPowerSeriesOnBall 0 (R := 1) one_pos).hasSum (y := z) (by simp)
  rw [zero_add, NNReal.coe_one] at hs
  have hterm (k : ℕ) : (cauchyPowerSeries f 0 1 k fun _ ↦ z) = z ^ k * a k := by
    rw [ha, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  have h0 (k : ℕ) (hk : k ∉ Finset.range ⌈t⌉₊) : z ^ k * a k = 0 := by
    have hk' : t ≤ k := Nat.ceil_le.1 (not_lt.1 fun h' ↦ hk (Finset.mem_range.2 h'))
    have := coeff_eq_zero_of_integrableOn hf h hk'
    rw [← hterm, this, zero_apply]
  simp only [hterm] at hs
  rw [hs.unique (hasSum_sum_of_ne_finset_zero h0), hp, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

variable {Q : ℂ → WithTop ℝ}

/-! ### The weight -/

private theorem posLog_le_log_one_add {x : ℝ} (hx : 0 ≤ x) : Real.posLog x ≤ Real.log (1 + x) := by
  rw [Real.posLog_eq_log_max_one hx]
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) (by linarith))

private theorem log_one_add_le_posLog {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ Real.posLog x + Real.log 2 := by
  rw [Real.posLog_eq_log_max_one hx, add_comm (Real.log _),
    ← Real.log_mul two_ne_zero (lt_max_of_lt_left one_pos).ne']
  refine Real.log_le_log (by linarith) ?_
  linarith [le_max_left (1 : ℝ) x, le_max_right (1 : ℝ) x]

/-- `log (1 + |z|²) ≤ Q + C`. -/
private theorem exists_log_one_add_le (hQ : IsAdmissible Q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z, Q z ≠ ⊤ → Real.log (1 + ‖z‖ ^ 2) ≤ finitePart Q z + C := by
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 (hQ.growth 1)
  set R' := max R 1
  obtain ⟨x, -, hx⟩ := (hQ.lowerSemicontinuous.lowerSemicontinuousOn
    (closedBall 0 R')).exists_isMinOn (nonempty_closedBall.2
      (zero_le_one.trans (le_max_right _ _))) (isCompact_closedBall _ _)
  set m := finitePart Q x
  refine ⟨max (Real.log 2) (Real.log (1 + R' ^ 2) - m), le_max_of_le_left
    (Real.log_nonneg one_le_two), fun z hz ↦ ?_⟩
  have hqz : Q z = (finitePart Q z : WithTop ℝ) := by
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hz
    simp [finitePart, ← hq]
  rcases le_or_gt ‖z‖ R' with h | h
  · have h1 : Q x ≤ Q z := hx (mem_closedBall_zero_iff.2 h)
    have hqx : Q x = (m : WithTop ℝ) := by
      obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top hz h1)
      simp [m, finitePart, ← hq]
    rw [hqx, hqz, WithTop.coe_le_coe] at h1
    have h2 : Real.log (1 + ‖z‖ ^ 2) ≤ Real.log (1 + R' ^ 2) :=
      Real.log_le_log (by positivity) (by gcongr)
    linarith [le_max_right (Real.log 2) (Real.log (1 + R' ^ 2) - m)]
  · have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans h.le
    have h1 := hR (show z ∈ {x : ℂ | R ≤ ‖x‖} from (le_max_left _ _).trans h.le)
    rw [one_mul, hqz, WithTop.coe_le_coe] at h1
    have h2 := log_one_add_le_posLog (sq_nonneg ‖z‖)
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg (sq_nonneg _)]; exact one_le_pow₀ hz1)] at h2
    linarith [le_max_left (Real.log 2) (Real.log (1 + R' ^ 2) - m)]

/-- The sub-mean value property on circles gives the local one on discs. -/
private theorem subharmonicOn_of_isSubharmonic {u : ℂ → ℝ} (hu : IsSubharmonic u)
    (hc : Continuous u) : TauCeti.SubharmonicOn u univ := by
  refine ⟨hc.continuousOn, fun x _ ↦ Eventually.frequently ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hint : ∀ f : ℂ → ℝ, Continuous f → IntegrableOn f (ball x r) := fun f hf ↦
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hg : ∀ f : ℂ → ℝ, Continuous f →
      Continuous fun s ↦ (2 * Real.pi * s) • Real.circleAverage f x s := fun f hf ↦
    (continuous_const.mul continuous_id).smul (continuous_circleAverage_radius hf x)
  have h : ∫ _ in ball x r, u x ≤ ∫ y in ball x r, u y := by
    rw [setIntegral_ball_eq_intervalIntegral_circleAverage x hr.le (hint _ continuous_const),
      setIntegral_ball_eq_intervalIntegral_circleAverage x hr.le (hint u hc)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hr.le
      ((hg _ continuous_const).intervalIntegrable _ _) ((hg u hc).intervalIntegrable _ _)
      fun s hs ↦ smul_le_smul_of_nonneg_left ?_ (by have := hs.1; positivity)
    rw [Real.circleAverage_const]
    exact hu.le_circleAverage x s hs.1
  rw [setIntegral_const] at h
  have hv : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, le_inv_smul_iff_of_pos hv]
  exact h

/-- The regularization of a function bounded on the disc of radius `s` is bounded. -/
private theorem mollify_le_of_le {u : ℂ → ℝ} (hu : Continuous u) {s M : ℝ} (hs : 0 < s) {z : ℂ}
    (h : ∀ w ∈ ball z s, u w ≤ M) : mollify s u z ≤ M := by
  have hk : Integrable fun w ↦ mollifierKernel s (w - z) :=
    ((contDiff_mollifierKernel s).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierKernel hs)).comp_sub_right z
  have e : ∫ w, mollifierKernel s (w - z) * M = M := by
    rw [integral_mul_const, integral_mollifierKernel_sub hs, one_mul]
  rw [mollify, ← e]
  refine integral_mono (integrable_mollifierKernel_mul (r := s) hs le_rfl
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall _ _))) (hk.mul_const _)
    fun w ↦ ?_
  by_cases hw : w ∈ ball z s
  · exact mul_le_mul_of_nonneg_left (h w hw) (mollifierKernel_nonneg hs _)
  · rw [mem_ball, dist_eq_norm, not_lt] at hw
    simp [mollifierKernel_eq_zero hs hw]

/-- A lower bound of the Laplacian passes to the regularization. -/
private theorem le_ddbar_mollify {G H : ℂ → ℝ} (hH : ContDiff ℝ 2 H) (hHc : HasCompactSupport H)
    {z₀ z : ℂ} {r s c : ℝ} (hs : 0 < s) (hGH : EqOn G H (ball z₀ r)) (hz : dist z z₀ + s < r)
    (hc : ∀ w ∈ ball z₀ r, c ≤ ddbar H w) : c ≤ ddbar (mollify s G) z := by
  set k := mollifierKernel s with hk
  have hkc : Continuous k := (contDiff_mollifierKernel s).continuous
  have hks : HasCompactSupport k := hasCompactSupport_mollifierKernel hs
  have hsym (a b : ℂ) : k (a - b) = k (b - a) := by
    simp only [hk, mollifierKernel, averagingKernel, radialKernel, norm_sub_rev]
  have hnear (z' h : ℂ) (hz' : dist z' z₀ + s < r) (hh : k h ≠ 0) : z' - h ∈ ball z₀ r := by
    have h1 : ‖h‖ < s := not_le.1 fun h' ↦ hh (mollifierKernel_eq_zero hs h')
    have h2 : dist (z' - h) z' = ‖h‖ := by simp
    exact mem_ball.2 ((dist_triangle _ z' _).trans_lt (by linarith))
  have heq : mollify s G =ᶠ[𝓝 z] (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) := by
    have ho : IsOpen {z' : ℂ | dist z' z₀ + s < r} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hz] with z' hz'
    rw [mollify, convolution_def, ← integral_sub_left_eq_self _ volume z']
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← hk]
    rw [show k (z' - h - z') = k h by rw [hsym, sub_sub_cancel]]
    rcases eq_or_ne (k h) 0 with h0 | h0
    · simp [h0]
    · rw [hGH (hnear z' h hz' h0)]
  have hΔ := hHc.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) hkc.locallyIntegrable hH
  have hd : ddbar (mollify s G) z = ∫ h, k h * ddbar H (z - h) := by
    rw [ddbar_congr heq, ddbar, hΔ, convolution_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ddbar]
    ring
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hks
  have hdc : Continuous (ddbar H) :=
    continuousOn_univ.1 (continuousOn_ddbar isOpen_univ hH.contDiffOn)
  have h1 : ∫ h, k h = 1 := by simpa using integral_mollifierKernel_sub hs 0
  rw [hd]
  calc c = ∫ h, k h * c := by rw [integral_mul_const, h1, one_mul]
    _ ≤ _ := by
        refine integral_mono (hki.mul_const c) ?_ fun h ↦ ?_
        · exact (hkc.mul (hdc.comp (by fun_prop))).integrable_of_hasCompactSupport
            hks.mul_right
        rcases eq_or_ne (k h) 0 with h0 | h0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hc _ (hnear z h hz h0)) (mollifierKernel_nonneg hs _)

/-- `∂∂̄ log (1 + |z|²) = (1 + |z|²)⁻²`. -/
private theorem ddbar_log_one_add (z : ℂ) :
    ddbar (fun w ↦ Real.log (1 + ‖w‖ ^ 2)) z = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
  have h0 : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hF : ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.log (1 + x)) (‖z‖ ^ 2) :=
    (contDiffAt_const.add contDiffAt_id).log h0
  rw [ddbar_comp_norm_sq hF]
  have h1 : deriv (fun x : ℝ ↦ Real.log (1 + x)) = fun x ↦ (1 + x)⁻¹ := by
    funext x
    rw [deriv_comp_const_add, Real.deriv_log]
  have h2 : deriv (fun x : ℝ ↦ (1 + x)⁻¹) (‖z‖ ^ 2) = -((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [deriv_comp_const_add (f := fun y : ℝ ↦ y⁻¹), deriv_inv]
  rw [h1, h2]
  field_simp
  ring

private theorem contDiff_log_one_add : ContDiff ℝ 2 fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).log fun w ↦ by positivity

/-- The function `V = q + a/t - 10 |z - z₀|² / (tδ²)` glued to `Q̂`. -/
private theorem continuous_isSubharmonic_glue {Qh q V : ℂ → ℝ} (hQh : IsSubharmonic Qh)
    (hQhc : Continuous Qh) {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) {U : Set ℂ}
    (hsub : closedBall z₀ δ ⊆ U) (hq : ContDiffOn ℝ 2 q U) (hV : ContDiffOn ℝ 2 V U)
    (hqd : ∀ z ∈ U, 0 ≤ ddbar q z) (hVd : ∀ z ∈ U, 0 ≤ ddbar V z)
    (heq : EqOn Qh q (closedBall z₀ δ))
    (hout : ∀ z ∈ closedBall z₀ δ, 99 / 100 * δ ≤ dist z z₀ → V z ≤ q z)
    {G : ℂ → ℝ} (hG : ∀ z ∈ closedBall z₀ δ, G z = max (Qh z) (V z))
    (hG' : ∀ z ∉ closedBall z₀ δ, G z = Qh z) : Continuous G ∧ IsSubharmonic G := by
  classical
  have hGc : Continuous G := by
    have e : G = fun z ↦ if z ∈ closedBall z₀ δ then max (Qh z) (V z) else Qh z := by
      funext z
      split_ifs with hz
      exacts [hG z hz, hG' z hz]
    have hmem : {z | z ∈ closedBall z₀ δ} = closedBall z₀ δ := rfl
    rw [e]
    refine continuous_if (fun z hz ↦ ?_) ?_ hQhc.continuousOn
    · rw [hmem, frontier_closedBall _ hδ.ne'] at hz
      have hzc := sphere_subset_closedBall hz
      rw [mem_sphere] at hz
      exact max_eq_left ((hout z hzc (by linarith)).trans_eq (heq hzc).symm)
    · rw [hmem, isClosed_closedBall.closure_eq]
      exact ContinuousOn.sup hQhc.continuousOn (hV.continuousOn.mono hsub)
  refine ⟨hGc, ?_⟩
  have hlap : ∀ f : ℂ → ℝ, ContDiffOn ℝ 2 f U → (∀ z ∈ U, 0 ≤ ddbar f z) →
      TauCeti.SubharmonicOn f (ball z₀ δ) := fun f hf hfd ↦
    (hf.mono (ball_subset_closedBall.trans hsub)).subharmonicOn_of_laplacian_nonneg isOpen_ball
      fun x hx ↦ by
        have := hfd x (hsub (ball_subset_closedBall hx))
        unfold ddbar at this
        linarith
  refine isSubharmonic_of_subharmonicOn (TauCeti.subharmonicOn_of_locally_subharmonicOn
    fun x _ ↦ ?_)
  rcases lt_or_ge (dist x z₀) δ with hx | hx
  · refine ⟨ball z₀ δ, isOpen_ball, hx, ?_⟩
    rw [univ_inter]
    refine ((hlap q hq hqd).sup (hlap V hV hVd) isOpen_ball).congr isOpen_ball fun z hz ↦ ?_
    have hz' := ball_subset_closedBall hz
    rw [hG z hz', heq hz']
    rfl
  · have ho : IsOpen (closedBall z₀ (99 / 100 * δ))ᶜ := isClosed_closedBall.isOpen_compl
    refine ⟨_, ho, fun h ↦ ?_, ?_⟩
    · rw [mem_closedBall] at h; linarith
    rw [univ_inter]
    refine ((subharmonicOn_of_isSubharmonic hQh hQhc).mono (subset_univ _)).congr ho
      fun z hz ↦ ?_
    by_cases hz' : z ∈ closedBall z₀ δ
    · rw [mem_compl_iff, mem_closedBall, not_le] at hz
      rw [hG z hz', max_eq_left ((hout z hz' hz.le).trans_eq (heq hz').symm)]
    · exact hG' z hz'

/-- `∂∂̄ (q + a - b |z - z₀|²) = ∂∂̄ q - b`. -/
private theorem ddbar_add_sub_norm_sq {q : ℂ → ℝ} {z : ℂ} (hq : ContDiffAt ℝ 2 q z) (a b : ℝ)
    (z₀ : ℂ) : ddbar (fun w ↦ q w + a - b * ‖w - z₀‖ ^ 2) z = ddbar q z - b := by
  have hn : ContDiff ℝ 2 fun w : ℂ ↦ ‖w - z₀‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have h1 := ddbar_const_mul_norm_sq 1 (z - z₀)
  simp only [one_mul] at h1
  rw [ddbar_sub (hq.add contDiffAt_const) (contDiffAt_const.mul hn.contDiffAt),
    ddbar_add hq contDiffAt_const, ddbar_const, add_zero, ddbar_const_mul,
    ddbar_comp_sub (fun w ↦ ‖w‖ ^ 2), h1, mul_one]

/-- A global function of class `C²` with compact support which agrees with `V` on a smaller
disc. -/
private theorem exists_contDiff_extension {V : ℂ → ℝ} {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedBall z₀ δ ⊆ U) (hV : ContDiffOn ℝ 2 V U) :
    ∃ H : ℂ → ℝ, ContDiff ℝ 2 H ∧ HasCompactSupport H ∧ EqOn H V (ball z₀ (9 / 10 * δ)) := by
  let χ : ContDiffBump z₀ := ⟨9 / 10 * δ, δ, by positivity, by linarith⟩
  set H : ℂ → ℝ := fun z ↦ χ z * V z with hHdef
  have hHs : tsupport H ⊆ closedBall z₀ δ :=
    (tsupport_mul_subset_left).trans_eq χ.tsupport_eq
  refine ⟨H, contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ δ)
      ((subset_tsupport H).trans hHs), fun z hz ↦ ?_⟩
  · by_cases hz : z ∈ closedBall z₀ δ
    · exact χ.contDiffAt.mul (hV.contDiffAt (hU.mem_nhds (hsub hz)))
    · have h0 : H =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hHs h)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
  · rw [hHdef]
    simp only
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]

private theorem glued_le {Q : ℂ → WithTop ℝ} (hQ : IsAdmissible Q) {V G : ℂ → ℝ} {z₀ : ℂ}
    {δ b t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hS : closedBall z₀ δ ⊆ droplet Q)
    (hV : ∀ z, V z = finitePart Q z + 81 / 10 / t - b * ‖z - z₀‖ ^ 2)
    (hq : ∀ z ∈ closedBall z₀ δ, equilibriumPotential Q z = finitePart Q z)
    (hG : ∀ z ∈ closedBall z₀ δ, G z = max (equilibriumPotential Q z) (V z))
    (hG' : ∀ z ∉ closedBall z₀ δ, G z = equilibriumPotential Q z) (z : ℂ) :
    (G z : WithTop ℝ) ≤ Q z + ((9 / t : ℝ) : WithTop ℝ) := by
  have h9 : (0 : ℝ) ≤ 9 / t := by positivity
  by_cases hz : z ∈ closedBall z₀ δ
  · have h : Q z = (finitePart Q z : WithTop ℝ) := by
      rw [← hq z hz]; exact hS hz
    rw [hG z hz, h, ← WithTop.coe_add, WithTop.coe_le_coe, hq z hz, hV]
    refine max_le (by linarith) ?_
    have h1 : 81 / 10 / t ≤ 9 / t := by gcongr; norm_num
    have h2 : 0 ≤ b * ‖z - z₀‖ ^ 2 := by positivity
    linarith
  · rw [hG' z hz]
    exact (hQ.equilibriumPotential_le z).trans
      (le_add_of_nonneg_right (by exact_mod_cast h9))

private theorem glued_le_posLog {Qh V q G : ℂ → ℝ} {z₀ : ℂ} {δ b t M : ℝ} (ht : 1 ≤ t)
    (hb : 0 ≤ b) (hV : ∀ z, V z = q z + 81 / 10 / t - b * ‖z - z₀‖ ^ 2)
    (hq : ∀ z ∈ closedBall z₀ δ, q z + 9 ≤ M) (hQh : ∀ z, Qh z ≤ Real.posLog (‖z‖ ^ 2) + M)
    (hG : ∀ z ∈ closedBall z₀ δ, G z = max (Qh z) (V z))
    (hG' : ∀ z ∉ closedBall z₀ δ, G z = Qh z) (z : ℂ) : G z ≤ Real.posLog (‖z‖ ^ 2) + M := by
  by_cases hz : z ∈ closedBall z₀ δ
  · rw [hG z hz, hV]
    refine max_le (hQh z) ?_
    have h1 : 81 / 10 / t ≤ 81 / 10 := div_le_self (by norm_num) ht
    have h2 : 0 ≤ b * ‖z - z₀‖ ^ 2 := by positivity
    have h3 : 0 ≤ Real.posLog (‖z‖ ^ 2) := Real.posLog_nonneg
    linarith [hq z hz]
  · rw [hG' z hz]
    exact hQh z

/-- The glued and not yet regularized potential. -/
private theorem exists_glued (hQ : IsAdmissible Q) : ∃ A c M : ℝ, 0 < A ∧ 0 < c ∧ 0 < M ∧
    ∀ t : ℝ, 1 ≤ t → ∀ z₀ δ, 0 < δ → closedBall z₀ δ ⊆ droplet Q → A ≤ t * δ ^ 2 →
      ∃ G H : ℂ → ℝ, IsSubharmonic G ∧ Continuous G ∧
        (∀ z, equilibriumPotential Q z ≤ G z) ∧
        (∀ z, (G z : WithTop ℝ) ≤ Q z + ((9 / t : ℝ) : WithTop ℝ)) ∧
        (∀ z, G z ≤ Real.posLog (‖z‖ ^ 2) + M) ∧
        (∀ z ∈ closedBall z₀ δ, Q z ≠ ⊤ ∧ equilibriumPotential Q z = finitePart Q z ∧
          |finitePart Q z| ≤ M) ∧
        ContDiff ℝ 2 H ∧ HasCompactSupport H ∧ EqOn G H (ball z₀ (9 / 10 * δ)) ∧
        ∀ w ∈ ball z₀ (9 / 10 * δ), c ≤ ddbar H w := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, hK, hC3, hb, -⟩ := hQ.exists_local_bounds
  obtain ⟨C₂, hC₂⟩ := hQ.exists_equilibriumPotential_le
  refine ⟨20 / c₀, c₀ / 2, max (K + 9) C₂, by positivity, by positivity,
    lt_max_of_lt_left (by linarith), fun t ht z₀ δ hδ hS hA ↦ ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have htδ : 0 < t * δ ^ 2 := by positivity
  set U := thickening (4 * r₀) (droplet Q) with hUdef
  have hU : IsOpen U := isOpen_thickening
  have hSU : closedBall z₀ δ ⊆ U :=
    hS.trans (self_subset_thickening (by positivity) _)
  set q := finitePart Q with hqdef
  set Qh := equilibriumPotential Q with hQhdef
  set b : ℝ := 10 / (t * δ ^ 2) with hbdef
  have hbc : b ≤ c₀ / 2 := by
    rw [hbdef, div_le_iff₀ htδ]
    rw [div_le_iff₀ hc₀] at hA
    linarith
  set V : ℂ → ℝ := fun z ↦ q z + 81 / 10 / t - b * ‖z - z₀‖ ^ 2 with hVdef
  have hqC : ContDiffOn ℝ 2 q U := hC3.of_le (by norm_num)
  have hnC : ContDiff ℝ 2 fun z : ℂ ↦ ‖z - z₀‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hVC : ContDiffOn ℝ 2 V U :=
    (hqC.add contDiffOn_const).sub (contDiffOn_const.mul hnC.contDiffOn)
  have hVd : ∀ z ∈ U, c₀ / 2 ≤ ddbar V z := fun z hz ↦ by
    have e : ddbar V z = lap Q z - b :=
      ddbar_add_sub_norm_sq (hqC.contDiffAt (hU.mem_nhds hz)) _ _ _
    rw [e]
    linarith [(hb z hz).2.2.1]
  have hQhm := hQ.equilibriumPotential_mem
  have hQhc : Continuous Qh := hQ.continuous_equilibriumPotential
  have hdrop : ∀ z ∈ closedBall z₀ δ, Q z ≠ ⊤ ∧ Qh z = q z := fun z hz ↦ by
    have h : Q z = (Qh z : WithTop ℝ) := hS hz
    exact ⟨by rw [h]; exact WithTop.coe_ne_top, by simp [hqdef, finitePart, h]⟩
  have hbsq : ∀ z : ℂ, ∀ θ : ℝ, b * (θ * δ) ^ 2 = 10 * θ ^ 2 / t := fun _ θ ↦ by
    rw [hbdef]; field_simp
  have hout : ∀ z ∈ closedBall z₀ δ, 99 / 100 * δ ≤ dist z z₀ → V z ≤ q z := fun z _ hz ↦ by
    rw [dist_eq_norm] at hz
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 2)
      (show 0 ≤ b by positivity)
    rw [hbsq z] at h1
    have h2 : 81 / 10 / t ≤ 10 * (99 / 100) ^ 2 / t := by gcongr; norm_num
    simp only [hVdef]
    linarith
  classical
  set G : ℂ → ℝ := fun z ↦ if z ∈ closedBall z₀ δ then max (Qh z) (V z) else Qh z with hGdef
  have hG : ∀ z ∈ closedBall z₀ δ, G z = max (Qh z) (V z) := fun z hz ↦ by
    simp only [hGdef, ite_eq_left hz]
  have hG' : ∀ z ∉ closedBall z₀ δ, G z = Qh z := fun z hz ↦ by
    simp only [hGdef, ite_eq_right hz]
  obtain ⟨hGc, hGsub⟩ := continuous_isSubharmonic_glue hQhm.1 hQhc hδ hSU hqC hVC
    (fun z hz ↦ hc₀.le.trans (hb z hz).2.2.1) (fun z hz ↦ (by positivity : (0:ℝ) ≤ c₀ / 2).trans
      (hVd z hz)) (fun z hz ↦ (hdrop z hz).2) hout hG hG'
  have hGle : ∀ z, (G z : WithTop ℝ) ≤ Q z + ((9 / t : ℝ) : WithTop ℝ) :=
    glued_le hQ ht0 (show 0 ≤ b by positivity) hS (fun _ ↦ rfl) (fun z hz ↦ (hdrop z hz).2) hG hG'
  have hqK : ∀ z ∈ closedBall z₀ δ, |q z| ≤ K := fun z hz ↦ (hb z (hSU hz)).2.1
  have hGlog : ∀ z, G z ≤ Real.posLog (‖z‖ ^ 2) + max (K + 9) C₂ :=
    glued_le_posLog (δ := δ) ht (show 0 ≤ b by positivity) (fun _ ↦ rfl)
      (fun z hz ↦ by linarith [le_max_left (K + 9) C₂, (abs_le.1 (hqK z hz)).2])
      (fun z ↦ (hC₂ z).trans (add_le_add le_rfl (le_max_right _ _))) hG hG'
  -- a global function of class `C²` which agrees with `G` near the small disc
  obtain ⟨H, hHC, hHc, hHV⟩ := exists_contDiff_extension hδ hU hSU hVC
  have hsmall : ball z₀ (9 / 10 * δ) ⊆ closedBall z₀ δ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hGH : EqOn G H (ball z₀ (9 / 10 * δ)) := fun z hz ↦ by
    have hz' := hsmall hz
    rw [hG z hz', hHV hz, max_eq_right]
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le 2)
      (show 0 ≤ b by positivity)
    rw [hbsq z] at h1
    have : 10 * (9 / 10) ^ 2 / t = 81 / 10 / t := by norm_num
    rw [(hdrop z hz').2]
    simp only [hVdef]
    linarith
  have hQG : ∀ z, Qh z ≤ G z := fun z ↦ by
    by_cases hz : z ∈ closedBall z₀ δ
    · rw [hG z hz]; exact le_max_left _ _
    · rw [hG' z hz]
  refine ⟨G, H, hGsub, hGc, hQG, hGle, hGlog, fun z hz ↦
    ⟨(hdrop z hz).1, (hdrop z hz).2, (hqK z hz).trans (by linarith [le_max_left (K + 9) C₂])⟩,
    hHC, hHc, hGH, fun w hw ↦ ?_⟩
  have e : H =ᶠ[𝓝 w] V := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz using hHV hz
  rw [ddbar_congr e]
  exact hVd w (hSU (hsmall hw))

namespace IsAdmissible

/-- A weight for Hörmander's theorem adapted to a disc contained in the droplet. At one more point
`w` it is not much smaller than `t Q̂`. -/
theorem exists_weight (hQ : IsAdmissible Q) : ∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ z₀ δ, 0 < δ → closedBall z₀ δ ⊆ droplet Q → A ≤ t * δ ^ 2 →
      ∀ w : ℂ, ∃ φ : ℂ → ℝ, ContDiff ℝ 2 φ ∧ (∀ z, 0 < ddbar φ z) ∧
        (∀ z, Q z ≠ ⊤ → φ z ≤ t * finitePart Q z + C) ∧
        (∀ z ∈ closedBall z₀ δ, t * finitePart Q z - C ≤ φ z) ∧
        t * equilibriumPotential Q w - C ≤ φ w ∧
        (∀ z ∈ closedBall z₀ (3 / 4 * δ), c * t ≤ ddbar φ z) ∧
        ∃ C' : ℝ, ∀ z, φ z ≤ t * Real.posLog (‖z‖ ^ 2) + C' := by
  obtain ⟨A, c, M, hA, hc, hM, hglue⟩ := exists_glued hQ
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_log_one_add_le hQ
  obtain ⟨C₂, hC₂⟩ := hQ.exists_equilibriumPotential_le
  refine ⟨A, c / 2, 10 + C₁ / 2 + M + |C₂| / 2, hA, by positivity, by positivity,
    fun t ht z₀ δ hδ hS hAt w ↦ ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have htm : 0 ≤ t - 1 / 2 := by linarith
  obtain ⟨G, H, hG, hGc, hQG, hGQ, hGlog, hdrop, hH, hHc, hGH, hHd⟩ := hglue t ht z₀ δ hδ hS hAt
  have hev := hG.eventually_mollify_le hQ.lowerSemicontinuous hQ.growth ⟨M, hGlog⟩ hGQ
    (show (0 : ℝ) < 1 / t by positivity)
  obtain ⟨s, hsQ, hs0, hs1⟩ := (hev.and (Ioo_mem_nhdsGT
    (show (0 : ℝ) < min (δ / 10) 1 from lt_min (by positivity) one_pos))).exists
  have hsδ : s < δ / 10 := hs1.trans_le (min_le_left _ _)
  have hs_1 : s ≤ 1 := hs1.le.trans (min_le_right _ _)
  set Gs := mollify s G
  have hGsC : ContDiff ℝ 2 Gs := (hG.contDiff_mollify hs0).of_le (WithTop.coe_le_coe.2 le_top)
  have hGsd : ∀ z, 0 ≤ ddbar Gs z := (hG.mollify hs0).ddbar_nonneg hGsC
  have hGGs : ∀ z, G z ≤ Gs z := hG.le_mollify hs0
  set L : ℂ → ℝ := fun z ↦ Real.log (1 + ‖z‖ ^ 2) with hL
  have hLC : ContDiff ℝ 2 L := contDiff_log_one_add
  have hL0 : ∀ z, 0 ≤ L z := fun z ↦ Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  set φ : ℂ → ℝ := fun z ↦ (t - 1 / 2) * Gs z + 1 / 2 * L z with hφ
  have hφd : ∀ z, ddbar φ z = (t - 1 / 2) * ddbar Gs z + 1 / 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    intro z
    rw [hφ, ddbar_add (contDiffAt_const.mul hGsC.contDiffAt)
      (contDiffAt_const.mul hLC.contDiffAt), ddbar_const_mul, ddbar_const_mul, hL,
      ddbar_log_one_add]
  have hC₂' : C₂ ≤ |C₂| := le_abs_self _
  refine ⟨φ, (contDiff_const.mul hGsC).add (contDiff_const.mul hLC), fun z ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_, ?_⟩
  · rw [hφd]
    exact add_pos_of_nonneg_of_pos (mul_nonneg htm (hGsd z)) (by positivity)
  · have h1 : Gs z ≤ finitePart Q z + (9 / t + 1 / t) := by
      have h := hsQ z
      have e : Q z = (finitePart Q z : WithTop ℝ) := by
        obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hz
        simp [finitePart, ← hq]
      rwa [e, ← WithTop.coe_add, WithTop.coe_le_coe] at h
    have h2 := mul_le_mul_of_nonneg_left h1 htm
    have h3 : (t - 1 / 2) * (9 / t + 1 / t) ≤ 10 := by
      rw [← add_div, mul_div_assoc', div_le_iff₀ ht0]
      linarith
    have h4 : L z ≤ finitePart Q z + C₁ := hC₁ z hz
    simp only [hφ]
    linarith [abs_nonneg C₂]
  · obtain ⟨-, e, hb⟩ := hdrop z hz
    have h1 : finitePart Q z ≤ Gs z := e ▸ (hQG z).trans (hGGs z)
    have h2 := mul_le_mul_of_nonneg_left h1 htm
    simp only [hφ]
    linarith [(abs_le.1 hb).2, hL0 z, abs_nonneg C₂]
  · have h1 := mul_le_mul_of_nonneg_left ((hQG w).trans (hGGs w)) htm
    have h2 : equilibriumPotential Q w ≤ L w + C₂ :=
      (hC₂ w).trans (add_le_add (posLog_le_log_one_add (sq_nonneg _)) le_rfl)
    simp only [hφ]
    linarith
  · have h1 : c ≤ ddbar Gs z := by
      refine le_ddbar_mollify hH hHc hs0 hGH ?_ hHd
      rw [mem_closedBall] at hz
      linarith
    have h2 : t / 2 * c ≤ (t - 1 / 2) * ddbar Gs z :=
      mul_le_mul (by linarith) h1 hc.le htm
    have h3 : (0 : ℝ) ≤ 1 / 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by positivity
    rw [hφd]
    linarith
  · refine ⟨(t - 1 / 2) * (Real.log 4 + M) + Real.log 2, fun z ↦ ?_⟩
    have h1 : Gs z ≤ Real.posLog (‖z‖ ^ 2) + (Real.log 4 + M) := by
      refine mollify_le_of_le hGc hs0 fun y hy ↦ (hGlog y).trans ?_
      have h : Real.posLog (‖y‖ ^ 2) ≤ Real.log 4 + Real.posLog (‖z‖ ^ 2) := by
        have hy' : ‖y‖ ≤ ‖z‖ + 1 := by
          rw [mem_ball, dist_eq_norm] at hy
          linarith [norm_le_norm_add_norm_sub' y z]
        have h2 : ‖y‖ ^ 2 ≤ 4 * max 1 (‖z‖ ^ 2) := by
          have := pow_le_pow_left₀ (norm_nonneg _) hy' 2
          nlinarith [le_max_left 1 (‖z‖ ^ 2), le_max_right 1 (‖z‖ ^ 2),
            sq_nonneg (‖z‖ - 1)]
        rw [Real.posLog_eq_log_max_one (sq_nonneg _), Real.posLog_eq_log_max_one (sq_nonneg _),
          ← Real.log_mul (by norm_num) (lt_max_of_lt_left one_pos).ne']
        exact Real.log_le_log (lt_max_of_lt_left one_pos)
          (max_le (by linarith [le_max_left 1 (‖z‖ ^ 2)]) h2)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 htm
    have h3 : L z ≤ Real.posLog (‖z‖ ^ 2) + Real.log 2 := log_one_add_le_posLog (sq_nonneg _)
    simp only [hφ]
    linarith [Real.log_nonneg (one_le_two (α := ℝ))]

end IsAdmissible

/-! ### The projection estimate -/

/-- `∂̄ψ` and `∂∂̄ψ` vanish off a compact set outside which `ψ` is constant. -/
private theorem dbar_eq_zero_of_eq_const {D : Set ℂ} (hD : IsClosed D) {ψ : ℂ → ℝ} {m : ℝ}
    (hψm : ∀ z ∉ D, ψ z = m) {z : ℂ} (hz : z ∉ D) :
    dbar (cplx ψ) z = 0 ∧ ddbar ψ z = 0 := by
  have he : ψ =ᶠ[𝓝 z] fun _ ↦ m := by
    filter_upwards [hD.isOpen_compl.mem_nhds hz] with w hw using hψm w hw
  have he' : cplx ψ =ᶠ[𝓝 z] fun _ ↦ (m : ℂ) := he.fun_comp Complex.ofReal
  exact ⟨by rw [dbar_congr he', dbar_const], by rw [ddbar_congr he, ddbar_const]⟩

/-- `∂̄ ((g - p) e^ψ) = (∂̄g + (g - p) ∂̄ψ) e^ψ`. -/
private theorem dbar_sub_mul_cexp {g : ℂ → ℂ} {ψ : ℂ → ℝ} (p : Polynomial ℂ) {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hψ : DifferentiableAt ℝ (cplx ψ) z) :
    dbar (fun w ↦ (g w - p.eval w) * Complex.exp (cplx ψ w)) z =
      (dbar g z + (g z - p.eval z) * dbar (cplx ψ) z) * Complex.exp (cplx ψ z) := by
  have hp : DifferentiableAt ℝ (fun w ↦ p.eval w) z := p.differentiableAt.restrictScalars ℝ
  rw [dbar_mul (f := fun w ↦ g w - p.eval w) (hg.sub hp) hψ.cexp, dbar_cexp hψ,
    dbar_sub hg hp, dbar_eq_zero_of_differentiableAt p.differentiableAt]
  ring

/-- A solution of the `∂̄`-equation which is close to `-p e^m` at infinity is a polynomial of
degree `< t`. -/
private theorem exists_polynomial_of_integrable_sub {t m C' R : ℝ} (ht : 0 ≤ t) {φ ψ : ℂ → ℝ}
    (hφlog : ∀ z, φ z ≤ t * Real.posLog (‖z‖ ^ 2) + C') {G H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {p : Polynomial ℂ} (hp : p ∈ Polynomial.degreeLT ℂ ⌈t⌉₊)
    (hψm : ∀ z ∉ closedBall (0 : ℂ) R, ψ z = m)
    (hG : ∀ z ∉ closedBall (0 : ℂ) R, G z = -p.eval z * Complex.exp m)
    (hN : Integrable fun z ↦ ‖G z - H z‖ ^ 2 * Real.exp (-(φ z + ψ z))) :
    ∃ r ∈ Polynomial.degreeLT ℂ ⌈t⌉₊, ∀ z, H z = r.eval z := by
  set u : ℂ → ℂ := fun z ↦ H z + p.eval z * Complex.exp m with hu
  have hudiff : Differentiable ℂ u := hH.add (p.differentiable.mul_const _)
  have huint : IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-t - 1)) (closedBall 0 R)ᶜ := by
    refine (hN.const_mul (Real.exp (C' + m))).integrableOn.mono' ?_ ?_
    · have := hudiff.continuous
      exact ((this.norm.pow 2).mul (Continuous.rpow_const (by fun_prop) fun z ↦
        Or.inl (by positivity : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0))).aestronglyMeasurable
    refine (ae_restrict_mem measurableSet_closedBall.compl).mono fun z hz ↦ ?_
    have e : ‖u z‖ = ‖G z - H z‖ := by
      rw [← norm_neg (G z - H z), hG z hz, hu]
      ring_nf
    have hw : (1 + ‖z‖ ^ 2) ^ (-t - 1) ≤
        Real.exp (C' + m) * Real.exp (-(φ z + ψ z)) := by
      have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left (posLog_le_log_one_add (sq_nonneg ‖z‖)) ht
      have h3 : 0 ≤ Real.log (1 + ‖z‖ ^ 2) :=
        Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
      rw [Real.rpow_def_of_pos h1, ← Real.exp_add, Real.exp_le_exp, hψm z hz]
      linarith [hφlog z]
    rw [Real.norm_of_nonneg (by positivity), e]
    exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨q, hq, huq⟩ := exists_polynomial_of_integrableOn hudiff huint
  refine ⟨q - Complex.exp m • p, sub_mem hq (Submodule.smul_mem _ _ hp), fun z ↦ ?_⟩
  rw [Polynomial.eval_sub, Polynomial.eval_smul, ← huq, smul_eq_mul, hu]
  ring

/-- A continuous nonnegative function with a smaller lower integral is integrable. -/
private theorem integrable_of_lintegral_le {N F : ℂ → ℝ} (hN : Continuous N) (hN0 : ∀ z, 0 ≤ N z)
    (hF : Integrable F) (hF0 : ∀ z, 0 ≤ F z)
    (h : ∫⁻ z, ENNReal.ofReal (N z) ≤ ∫⁻ z, ENNReal.ofReal (F z)) :
    Integrable N ∧ ∫ z, N z ≤ ∫ z, F z := by
  rw [← ofReal_integral_eq_lintegral_ofReal hF (.of_forall hF0)] at h
  have hNi : Integrable N := (lintegral_ofReal_ne_top_iff_integrable hN.aestronglyMeasurable
    (.of_forall hN0)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  rw [← ofReal_integral_eq_lintegral_ofReal hNi (.of_forall hN0),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hF0)] at h
  exact ⟨hNi, h⟩

/-- Hörmander's theorem with the weight `φ + ψ`, applied to `(g - p) e^ψ`. The solution is a
polynomial of degree `< t`. -/
private theorem exists_polynomial_hormander {t c κ m C' R : ℝ} {D : Set ℂ} (hD : IsCompact D)
    (hDR : D ⊆ closedBall 0 R) (ht : 0 < t) (hc : 0 < c) (hκ : κ ≤ c / 2) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (hgD : tsupport g ⊆ D) {φ ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψm : ∀ z ∉ D, ψ z = m) (hψd : ∀ z, |ddbar ψ z| ≤ κ * t) (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ z, 0 < ddbar φ z) (hφD : ∀ z ∈ D, c * t ≤ ddbar φ z)
    (hφlog : ∀ z, φ z ≤ t * Real.posLog (‖z‖ ^ 2) + C') {p : Polynomial ℂ}
    (hp : p ∈ Polynomial.degreeLT ℂ ⌈t⌉₊) :
    let K : ℂ → ℝ := fun z ↦
      ‖dbar g z + (g z - p.eval z) * dbar (cplx ψ) z‖ ^ 2 * Real.exp (ψ z - φ z)
    Integrable K ∧ ∃ r ∈ Polynomial.degreeLT ℂ ⌈t⌉₊,
      let N : ℂ → ℝ := fun z ↦
        ‖(g z - p.eval z) * Complex.exp (ψ z) - r.eval z‖ ^ 2 * Real.exp (-(φ z + ψ z))
      Integrable N ∧ ∫ z, N z ≤ 2 / (c * t) * ∫ z, K z := by
  intro K
  set v : ℂ → ℂ := fun z ↦ g z - p.eval z with hv
  have hpC : ContDiff ℝ 1 fun z ↦ p.eval z :=
    (p.differentiable.contDiff (n := 1)).restrict_scalars ℝ
  have hvC : ContDiff ℝ 1 v := hg.sub hpC
  have hψ' : ContDiff ℝ 2 (cplx ψ) := Complex.ofRealCLM.contDiff.comp hψ
  have hoff : ∀ z ∉ D, dbar g z = 0 ∧ dbar (cplx ψ) z = 0 ∧ ddbar ψ z = 0 := fun z hz ↦
    ⟨dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hgD h),
      dbar_eq_zero_of_eq_const hD.isClosed hψm hz⟩
  have hKc : Continuous K := by
    have h1 := continuous_dbar hg
    have h2 := continuous_dbar (hψ'.of_le one_le_two)
    have := hvC.continuous
    have h4 := hψ.continuous
    have h5 := hφ.continuous
    fun_prop
  have hKi : Integrable K :=
    (hKc.continuousOn.integrableOn_compact hD).integrable_of_forall_notMem_eq_zero fun z hz ↦ by
      simp [K, (hoff z hz).1, (hoff z hz).2.1]
  refine ⟨hKi, ?_⟩
  set G : ℂ → ℂ := fun z ↦ v z * Complex.exp (cplx ψ z) with hGdef
  set Λ : ℂ → ℝ := ddbar fun z ↦ φ z + ψ z
  have hΛ (z) : Λ z = ddbar φ z + ddbar ψ z := ddbar_add hφ.contDiffAt hψ.contDiffAt
  have hΛD : ∀ z ∈ D, c * t / 2 ≤ Λ z := fun z hz ↦ by
    have h1 := (abs_le.1 (hψd z)).1
    have h2 := mul_le_mul_of_nonneg_right hκ ht.le
    rw [hΛ]
    linarith [hφD z hz]
  have hΛ0 (z) : 0 < Λ z := by
    by_cases hz : z ∈ D
    · exact (by positivity : 0 < c * t / 2).trans_le (hΛD z hz)
    · rw [hΛ, (hoff z hz).2.2, add_zero]; exact hφ0 z
  have hΛc : Continuous Λ :=
    continuousOn_univ.1 (continuousOn_ddbar isOpen_univ (hφ.add hψ).contDiffOn)
  have hGC : ContDiff ℝ 1 G := hvC.mul (hψ'.of_le one_le_two).cexp
  have hdG (z) : dbar G z =
      (dbar g z + v z * dbar (cplx ψ) z) * Complex.exp (cplx ψ z) :=
    dbar_sub_mul_cexp p (hg.contDiffAt.differentiableAt one_ne_zero)
      (hψ'.contDiffAt.differentiableAt two_ne_zero)
  have hnexp (z) : ‖Complex.exp (cplx ψ z)‖ = Real.exp (ψ z) := by
    rw [cplx_apply, Complex.norm_exp_ofReal]
  set F : ℂ → ℝ := fun z ↦ ‖dbar G z‖ ^ 2 * Real.exp (-(φ z + ψ z)) / Λ z with hF
  have hF0 (z) : 0 ≤ F z := div_nonneg (by positivity) (hΛ0 z).le
  have hFK (z) : F z ≤ 2 / (c * t) * K z := by
    have e : F z = K z / Λ z := by
      have e' : Real.exp (ψ z) ^ 2 * Real.exp (-(φ z + ψ z)) = Real.exp (ψ z - φ z) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      simp only [hF, K, hdG, norm_mul, hnexp, mul_pow, mul_assoc, e', hv]
    have hK0 : 0 ≤ K z := by positivity
    by_cases hz : z ∈ D
    · rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (hΛ0 z) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (hΛD z hz) hK0]
    · have : K z = 0 := by simp [K, (hoff z hz).1, (hoff z hz).2.1]
      rw [e, this, zero_div, mul_zero]
  have hFc : Continuous F := by
    have h1 := continuous_dbar hGC
    have h4 := hψ.continuous
    have h5 := hφ.continuous
    exact (by fun_prop : Continuous fun z ↦ ‖dbar G z‖ ^ 2 * Real.exp (-(φ z + ψ z))).div hΛc
      fun z ↦ (hΛ0 z).ne'
  have hFi : Integrable F := (hKi.const_mul (2 / (c * t))).mono' hFc.aestronglyMeasurable
    (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hF0 z)]; exact hFK z)
  obtain ⟨H, hH, hHle⟩ := exists_differentiableOn_setLIntegral_sub_le (Ω := univ)
    (ψ := fun z ↦ φ z + ψ z) (Λ := Λ) isOpen_univ (hφ.add hψ).contDiffOn hΛc.continuousOn
    (fun z _ ↦ hΛ0 z) (fun _ _ ↦ le_rfl) hGC.contDiffOn
    (by rw [setLIntegral_univ]; exact hFi.lintegral_lt_top)
  rw [setLIntegral_univ, setLIntegral_univ] at hHle
  rw [differentiableOn_univ] at hH
  set N : ℂ → ℝ := fun z ↦ ‖G z - H z‖ ^ 2 * Real.exp (-(φ z + ψ z))
  have hNc : Continuous N := by
    have h1 := hGC.continuous
    have h2 := hH.continuous
    have h4 := hψ.continuous
    have h5 := hφ.continuous
    fun_prop
  obtain ⟨hNi, hNF⟩ := integrable_of_lintegral_le hNc (fun z ↦ by positivity) hFi hF0 hHle
  have hNle : ∫ z, N z ≤ 2 / (c * t) * ∫ z, K z :=
    hNF.trans ((integral_mono hFi (hKi.const_mul _) hFK).trans_eq (integral_const_mul _ _))
  -- the solution is a polynomial
  obtain ⟨r, hr, hHr⟩ := exists_polynomial_of_integrable_sub (R := R) (m := m) (G := G) ht.le
    hφlog hH hp (fun z hz ↦ hψm z fun h ↦ hz (hDR h)) (fun z hz ↦ by
      have hzD : z ∉ D := fun h ↦ hz (hDR h)
      have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hzD (hgD h)
      simp only [hGdef, hv, hgz, cplx_apply, hψm z hzD, zero_sub]) hNi
  refine ⟨r, hr, ?_⟩
  simp only [← hHr]
  exact ⟨hNi, hNle⟩

private theorem expWeight_nonneg' (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) : 0 ≤ expWeight Q t z := by
  unfold expWeight; split_ifs <;> positivity

/-- `|a e^{-tQ/2}|² = |a|² e^{-tQ}`. -/
private theorem norm_mul_expWeight_sq (Q : ℂ → WithTop ℝ) (t : ℝ) (a : ℂ) (z : ℂ) :
    ‖a * (expWeight Q (t / 2) z : ℂ)‖ ^ 2 = ‖a‖ ^ 2 * expWeight Q t z := by
  rw [norm_mul, mul_pow, Complex.norm_of_nonneg (expWeight_nonneg' _ _ _),
    sq (expWeight Q _ _), expWeight_mul, add_halves]

private theorem continuousOn_expWeight (hQ : IsAdmissible Q) :
    ∃ U : Set ℂ, IsOpen U ∧ droplet Q ⊆ U ∧ (∀ z ∈ U, Q z ≠ ⊤) ∧
      ∀ s : ℝ, ContinuousOn (expWeight Q s) U := by
  obtain ⟨U, hU, hSU, htop, hC, -⟩ := hQ.smooth
  refine ⟨U, hU, hSU, htop, fun s ↦ ?_⟩
  have h : ContinuousOn (fun z ↦ Real.exp (-(s * finitePart Q z))) U := by
    have := hC.continuousOn
    fun_prop
  exact h.congr fun z hz ↦ by rw [expWeight, ite_eq_right (htop z hz)]

/-- `g e^{-tQ/2}` is square integrable if `g` is continuous with support in the droplet. -/
private theorem memLp_mul_expWeight (hQ : IsAdmissible Q) {g : ℂ → ℂ} (hg : Continuous g)
    {D : Set ℂ} (hD : IsCompact D) (hDS : D ⊆ droplet Q) (hgD : tsupport g ⊆ D) (s : ℝ) :
    MemLp (fun z ↦ g z * (expWeight Q s z : ℂ)) 2 areaMeasure := by
  obtain ⟨U, hU, hSU, -, hWc⟩ := continuousOn_expWeight hQ
  have hfc : Continuous fun z ↦ g z * (expWeight Q s z : ℂ) := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hg.continuousAt.mul
        (Complex.continuous_ofReal.continuousAt.comp ((hWc s).continuousAt (hU.mem_nhds hz)))
    · have h0 : g =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hSU (hDS (hgD h)))
      refine (continuousAt_const (y := (0 : ℂ))).congr (h0.mono fun w hw ↦ ?_)
      simp [hw]
  have hfs : HasCompactSupport fun z ↦ g z * (expWeight Q s z : ℂ) :=
    (HasCompactSupport.of_support_subset_isCompact hD
      ((subset_tsupport g).trans hgD)).mul_right
  exact (hfc.memLp_of_hasCompactSupport (μ := volume) hfs).smul_measure ENNReal.ofReal_ne_top

/-- Square integrability for `dA` and for the Lebesgue measure are the same. -/
private theorem memLp_volume_of_areaMeasure {F : ℂ → ℂ} (hF : MemLp F 2 areaMeasure) :
    MemLp F 2 volume := by
  have hπ : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h := hF.smul_measure (c := (ENNReal.ofReal Real.pi⁻¹)⁻¹) (ENNReal.inv_ne_top.2 hπ)
  rwa [areaMeasure, smul_smul, ENNReal.inv_mul_cancel hπ ENNReal.ofReal_ne_top, one_smul] at h

private theorem integral_eq_zero_of_ip_areaMeasure {f g : ℂ → ℂ} (h : ip areaMeasure f g = 0) :
    ∫ z, f z * conj (g z) = 0 := by
  rw [ip, areaMeasure, integral_smul_measure, smul_eq_zero] at h
  refine h.resolve_left ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  positivity

private theorem integrable_norm_dbar_sq {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) {D : Set ℂ}
    (hD : IsCompact D) (hgD : tsupport g ⊆ D) {W ψ : ℂ → ℝ} (hW : ContinuousOn W D)
    (hψ : Continuous ψ) : Integrable fun z ↦ ‖dbar g z‖ ^ 2 * W z * Real.exp (ψ z) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := D)
    (ContinuousOn.integrableOn_compact hD ?_) fun z hz ↦ by
      simp [dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hgD h)]
  exact (((continuous_dbar hg).norm.pow 2).continuousOn.mul hW).mul hψ.rexp.continuousOn

/-- A function which is constant off a compact set is bounded, so `e^{σψ}` preserves
integrability. -/
private theorem integrable_mul_exp {D : Set ℂ} (hD : IsCompact D) {ψ : ℂ → ℝ} {m : ℝ}
    (hψ : Continuous ψ) (hψm : ∀ z ∉ D, ψ z = m) {F : ℂ → ℝ} (hF : Integrable F) {σ : ℝ}
    (hσ : |σ| ≤ 1) : Integrable fun z ↦ F z * Real.exp (σ * ψ z) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ z, |ψ z| ≤ B := by
    obtain ⟨B, hB⟩ := hD.exists_bound_of_continuousOn hψ.continuousOn
    refine ⟨max B |m|, fun z ↦ ?_⟩
    by_cases hz : z ∈ D
    · exact (hB z hz).trans (le_max_left _ _)
    · rw [hψm z hz]; exact le_max_right _ _
  refine hF.mul_bdd (c := Real.exp B) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (hB z)

/-- The bound of the right hand side of Hörmander's theorem. -/
private theorem integral_dbar_add_le {D : Set ℂ} (hD : IsClosed D) {g v : ℂ → ℂ} {ψ φ W : ℂ → ℝ}
    {m κ t C : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hψm : ∀ z ∉ D, ψ z = m)
    (hψ1 : ∀ z, ‖dbar (cplx ψ) z‖ ^ 2 ≤ κ * t) (hdg : ∀ z ∉ D, dbar g z = 0)
    (hW : ∀ z, 0 ≤ W z) (hφ : ∀ z ∈ D, Real.exp (-φ z) ≤ Real.exp C * W z)
    (hKi : Integrable fun z ↦ ‖dbar g z + v z * dbar (cplx ψ) z‖ ^ 2 * Real.exp (ψ z - φ z))
    (hYi : Integrable fun z ↦ ‖dbar g z‖ ^ 2 * W z * Real.exp (ψ z))
    (hXi : Integrable fun z ↦ ‖v z‖ ^ 2 * W z * Real.exp (ψ z)) :
    ∫ z, ‖dbar g z + v z * dbar (cplx ψ) z‖ ^ 2 * Real.exp (ψ z - φ z) ≤
      2 * Real.exp C * ((∫ z, ‖dbar g z‖ ^ 2 * W z * Real.exp (ψ z)) +
        κ * t * ∫ z, ‖v z‖ ^ 2 * W z * Real.exp (ψ z)) := by
  have h1 := hYi.add (hXi.const_mul (κ * t))
  rw [← integral_const_mul (κ * t), ← integral_add hYi (hXi.const_mul _), ← integral_const_mul]
  refine integral_mono hKi (h1.const_mul _) fun z ↦ ?_
  have := hW z
  by_cases hz : z ∈ D
  swap
  · simp only [(dbar_eq_zero_of_eq_const hD hψm hz).1, hdg z hz, mul_zero, add_zero, norm_zero]
    rw [zero_pow two_ne_zero, zero_mul]
    positivity
  have hsum : ‖dbar g z + v z * dbar (cplx ψ) z‖ ^ 2 ≤
      2 * (‖dbar g z‖ ^ 2 + κ * t * ‖v z‖ ^ 2) := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (dbar g z) (v z * dbar (cplx ψ) z)) 2
    rw [norm_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hψ1 z) (sq_nonneg ‖v z‖)
    nlinarith [sq_nonneg (‖dbar g z‖ - ‖v z‖ * ‖dbar (cplx ψ) z‖)]
  rw [sub_eq_add_neg, Real.exp_add]
  calc _ ≤ 2 * (‖dbar g z‖ ^ 2 + κ * t * ‖v z‖ ^ 2) *
        (Real.exp (ψ z) * (Real.exp C * W z)) :=
        mul_le_mul hsum (mul_le_mul_of_nonneg_left (hφ z hz) (Real.exp_nonneg _))
          (by positivity) ((sq_nonneg _).trans hsum)
    _ = _ := by ring

/-- The orthogonality step: if `v` is orthogonal to `r`, then `|v|² e^ψ` has a smaller integral
than `|v e^ψ - r|² e^{-ψ}`. -/
private theorem integral_le_of_orthogonal {v r E : ℂ → ℂ} {ψ φ W : ℂ → ℝ} {C : ℝ}
    (hE : ∀ z, E z * E z = W z) (hEc : ∀ z, conj (E z) = E z) (hW : ∀ z, 0 ≤ W z)
    (hWφ : ∀ z, W z ≤ Real.exp C * Real.exp (-φ z))
    (hvE : MemLp (fun z ↦ v z * E z) 2 volume) (hrE : MemLp (fun z ↦ r z * E z) 2 volume)
    (horth : ∫ z, v z * E z * conj (r z * E z) = 0)
    (hXi : Integrable fun z ↦ ‖v z‖ ^ 2 * W z * Real.exp (ψ z))
    (hrr : Integrable fun z ↦ ‖r z‖ ^ 2 * W z * Real.exp (-1 * ψ z))
    (hNi : Integrable fun z ↦ ‖v z * Complex.exp (ψ z) - r z‖ ^ 2 * Real.exp (-(φ z + ψ z))) :
    ∫ z, ‖v z‖ ^ 2 * W z * Real.exp (ψ z) ≤ Real.exp C *
      ∫ z, ‖v z * Complex.exp (ψ z) - r z‖ ^ 2 * Real.exp (-(φ z + ψ z)) := by
  have hi : Integrable fun z ↦ v z * E z * conj (r z * E z) := hvE.integrable_mul hrE.star
  have hcross : Integrable fun z ↦ (v z * E z * conj (r z * E z)).re := hi.re
  have hcross0 : ∫ z, (v z * E z * conj (r z * E z)).re = 0 := by
    have h := integral_re (𝕜 := ℂ) hi
    rw [horth] at h
    simpa only [RCLike.re_to_complex, Complex.zero_re] using h
  have e (z : ℂ) : ‖v z * Complex.exp (ψ z) - r z‖ ^ 2 * (W z * Real.exp (-ψ z)) =
      ‖v z‖ ^ 2 * W z * Real.exp (ψ z) + ‖r z‖ ^ 2 * W z * Real.exp (-1 * ψ z) -
        2 * (v z * E z * conj (r z * E z)).re := by
    have h1 : (v z * E z * conj (r z * E z)).re = (v z * conj (r z)).re * W z := by
      rw [map_mul, hEc, mul_mul_mul_comm, hE, Complex.re_mul_ofReal]
    have h3 : Real.exp (ψ z) * Real.exp (-ψ z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, neg_one_mul, ← Complex.ofReal_exp, Complex.sq_norm, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      mul_right_comm (v z), Complex.re_mul_ofReal]
    linear_combination (Complex.normSq (v z) * W z * Real.exp (ψ z) -
      2 * W z * (v z * conj (r z)).re) * h3
  have hsum := (hXi.add hrr).sub (hcross.const_mul 2)
  have hle : ∫ z, ‖v z‖ ^ 2 * W z * Real.exp (ψ z) ≤
      ∫ z, ‖v z * Complex.exp (ψ z) - r z‖ ^ 2 * (W z * Real.exp (-ψ z)) := by
    simp_rw [e]
    rw [integral_sub, integral_add hXi hrr, integral_const_mul, hcross0, mul_zero, sub_zero]
    · exact le_add_of_nonneg_right (integral_nonneg fun z ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hW _)) (Real.exp_nonneg _))
    · exact hXi.add hrr
    · exact hcross.const_mul 2
  refine hle.trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hsum.congr (.of_forall fun z ↦ (e z).symm)) (hNi.const_mul _) fun z ↦ ?_
  change _ * (W z * _) ≤ Real.exp C * (_ * _)
  rw [neg_add, Real.exp_add]
  calc _ ≤ ‖v z * Complex.exp (ψ z) - r z‖ ^ 2 *
        (Real.exp C * Real.exp (-φ z) * Real.exp (-ψ z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hWφ z) (Real.exp_nonneg _))
          (sq_nonneg _)
    _ = _ := by ring

/-- The absorption of the term with `|v|²`. -/
private theorem absorb {C c κ t X Y N K : ℝ} (hc : 0 < c) (ht : 0 < t) (hX : 0 ≤ X)
    (hκ : κ ≤ c * Real.exp (-(2 * C)) / 8) (hXN : X ≤ Real.exp C * N)
    (hNK : N ≤ 2 / (c * t) * K) (hKY : K ≤ 2 * Real.exp C * (Y + κ * t * X)) :
    X ≤ 8 * Real.exp (2 * C) / c / t * Y := by
  have h1 := hXN.trans (mul_le_mul_of_nonneg_left
    (hNK.trans (mul_le_mul_of_nonneg_left hKY (by positivity))) (Real.exp_nonneg _))
  have h2 : Real.exp (2 * C) = Real.exp C * Real.exp C := by rw [two_mul, Real.exp_add]
  have h3 : κ * Real.exp (2 * C) ≤ c / 8 := by
    refine (mul_le_mul_of_nonneg_right hκ (Real.exp_nonneg (2 * C))).trans_eq ?_
    rw [Real.exp_neg]
    field_simp
  have h5 : Real.exp C * (2 / (c * t) * (2 * Real.exp C * (Y + κ * t * X))) =
      4 * Real.exp (2 * C) / c / t * Y + 4 * (κ * Real.exp (2 * C)) / c * X := by
    rw [h2]; field_simp; ring
  have h6 : 4 * (κ * Real.exp (2 * C)) / c * X ≤ 1 / 2 * X := by
    refine mul_le_mul_of_nonneg_right ?_ hX
    rw [div_le_iff₀ hc]
    linarith
  have h7 : 8 * Real.exp (2 * C) / c / t * Y = 2 * (4 * Real.exp (2 * C) / c / t * Y) := by
    ring
  linarith

namespace IsAdmissible

/-- **Weighted estimate for the projection.** Let `g` have its support in the disc `D(z₀; 3δ/4)`,
where `D(z₀; δ)` is contained in the droplet, and let `ψ` be constant off that disc, with
`|∂̄ψ|² ≤ κt` and `|∂∂̄ψ| ≤ κt`. Then `∫ |g - Pₜg|² e^{ψ-tQ} ≤ (C/t) ∫ |∂̄g|² e^{ψ-tQ}`. -/
theorem exists_projection_estimate (hQ : IsAdmissible Q) : ∃ A κ C : ℝ, 0 < A ∧ 0 < κ ∧ 0 < C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ z₀ δ, 0 < δ → closedBall z₀ δ ⊆ droplet Q → A ≤ t * δ ^ 2 →
      ∀ g : ℂ → ℂ, ContDiff ℝ 1 g → tsupport g ⊆ closedBall z₀ (3 / 4 * δ) →
      ∀ (ψ : ℂ → ℝ) (m : ℝ), ContDiff ℝ 2 ψ → (∀ z ∉ closedBall z₀ (3 / 4 * δ), ψ z = m) →
        (∀ z, ‖dbar (cplx ψ) z‖ ^ 2 ≤ κ * t) → (∀ z, |ddbar ψ z| ≤ κ * t) →
        let f : ℂ → ℂ := fun z ↦ g z * (expWeight Q (t / 2) z : ℂ)
        Integrable (fun z ↦ ‖f z - ip areaMeasure f fun w ↦ corrKernel Q t w z‖ ^ 2 *
            Real.exp (ψ z)) areaMeasure ∧
          ∫ z, ‖f z - ip areaMeasure f fun w ↦ corrKernel Q t w z‖ ^ 2 * Real.exp (ψ z)
              ∂areaMeasure ≤
            C / t * ∫ z, ‖dbar g z‖ ^ 2 * expWeight Q t z * Real.exp (ψ z) ∂areaMeasure := by
  obtain ⟨A, c, C, hA, hc, -, hw⟩ := hQ.exists_weight
  refine ⟨A, min (c / 2) (c * Real.exp (-(2 * C)) / 8), 8 * Real.exp (2 * C) / c, hA,
    lt_min (by positivity) (by positivity), by positivity,
    fun t ht z₀ δ hδ hS hAt g hg hgD ψ m hψ hψm hψ1 hψ2 ↦ ?_⟩
  intro f
  set κ := min (c / 2) (c * Real.exp (-(2 * C)) / 8)
  have ht0 : 0 < t := one_pos.trans_le ht
  obtain ⟨φ, hφ, hφ0, hφup, hφlow, -, hφd, C', hφlog⟩ := hw t ht z₀ δ hδ hS hAt z₀
  obtain ⟨U, -, hSU, hUtop, hWc⟩ := continuousOn_expWeight hQ
  set D := closedBall z₀ (3 / 4 * δ)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDS : D ⊆ droplet Q := (closedBall_subset_closedBall (by linarith)).trans hS
  set W := expWeight Q t with hWdef
  have hW0 : ∀ z, 0 ≤ W z := expWeight_nonneg' Q t
  set E : ℂ → ℂ := fun z ↦ (expWeight Q (t / 2) z : ℂ) with hE
  have hEW (a : ℂ) (z : ℂ) : ‖a * E z‖ ^ 2 = ‖a‖ ^ 2 * W z := norm_mul_expWeight_sq Q t a z
  -- the function `f` and its projection
  have hfL : MemLp f 2 areaMeasure := memLp_mul_expWeight hQ hg.continuous hD hDS hgD _
  have hH := hQ.isL2Space_weightedPoly ht0
  set P : ℂ → ℂ := fun z ↦ ip areaMeasure f fun w ↦ corrKernel Q t w z
  have hPH : P ∈ weightedPoly Q t := hH.proj_mem hfL
  obtain ⟨p, hp, hpP⟩ := Submodule.mem_map.1 hPH
  set v : ℂ → ℂ := fun z ↦ g z - p.eval z
  have hfP (z) : f z - P z = v z * E z := by
    rw [← hpP]; simp [f, v, E, sub_mul]
  have hmem (r : Polynomial ℂ) (hr : r ∈ Polynomial.degreeLT ℂ ⌈t⌉₊) :
      (fun z ↦ r.eval z * E z) ∈ weightedPoly Q t := Submodule.mem_map.2 ⟨r, hr, rfl⟩
  have hvE : MemLp (fun z ↦ v z * E z) 2 volume := by
    have h := memLp_volume_of_areaMeasure (hfL.sub (hH.memLp _ hPH))
    exact h.ae_eq (.of_forall hfP)
  have hbdd {F : ℂ → ℝ} (hF : Integrable F) (σ : ℝ) (hσ : |σ| ≤ 1) :
      Integrable fun z ↦ F z * Real.exp (σ * ψ z) :=
    integrable_mul_exp hD hψ.continuous hψm hF hσ
  have hsq {a : ℂ → ℂ} (ha : MemLp (fun z ↦ a z * E z) 2 volume) :
      Integrable fun z ↦ ‖a z‖ ^ 2 * W z :=
    ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha).congr
      (.of_forall fun z ↦ hEW _ _)
  have hXi : Integrable fun z ↦ ‖v z‖ ^ 2 * W z * Real.exp (ψ z) := by
    simpa only [one_mul] using hbdd (hsq hvE) 1 (by simp)
  set X := ∫ z, ‖v z‖ ^ 2 * W z * Real.exp (ψ z) with hX
  -- the right hand side
  set Y := ∫ z, ‖dbar g z‖ ^ 2 * W z * Real.exp (ψ z) with hY
  have hdg : ∀ z ∉ D, dbar g z = 0 := fun z hz ↦
    dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hgD h)
  have hYi : Integrable fun z ↦ ‖dbar g z‖ ^ 2 * W z * Real.exp (ψ z) :=
    integrable_norm_dbar_sq hg hD hgD ((hWc t).mono (hDS.trans hSU)) hψ.continuous
  -- Hörmander's theorem
  obtain ⟨hKi, r, hr, hNi, hNle⟩ := exists_polynomial_hormander (t := t) (c := c) (κ := κ)
    (m := m) (C' := C') (R := ‖z₀‖ + 3 / 4 * δ) hD
    (closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm])) ht0 hc
    (min_le_left _ _) hg hgD hψ hψm hψ2 hφ hφ0 hφd hφlog hp
  have hQD : ∀ z ∈ D, Real.exp (-φ z) ≤ Real.exp C * W z := fun z hz ↦ by
    rw [hWdef, expWeight, ite_eq_right (hUtop z (hSU (hDS hz))), ← Real.exp_add, Real.exp_le_exp]
    linarith [hφlow z (closedBall_subset_closedBall (by linarith) hz)]
  have hKY := integral_dbar_add_le hD.isClosed (le_min (by positivity) (by positivity) : 0 ≤ κ)
    ht0.le hψm hψ1 hdg hW0 hQD hKi hYi hXi
  -- orthogonality
  have horth : ∫ z, v z * E z * conj (r.eval z * E z) = 0 := by
    have h := hH.ip_sub_proj hfL (hmem r hr)
    change ip areaMeasure (fun z ↦ f z - P z) _ = 0 at h
    simp only [hfP] at h
    exact integral_eq_zero_of_ip_areaMeasure h
  have hXN : X ≤ Real.exp C *
      ∫ z, ‖v z * Complex.exp (ψ z) - r.eval z‖ ^ 2 * Real.exp (-(φ z + ψ z)) := by
    have hrE : MemLp (fun z ↦ r.eval z * E z) 2 volume := 
      memLp_volume_of_areaMeasure (hH.memLp _ (hmem r hr))
    refine integral_le_of_orthogonal (E := E) (fun z ↦ ?_) (fun z ↦ Complex.conj_ofReal _) hW0
      (fun z ↦ ?_) hvE hrE horth hXi (hbdd (hsq hrE) (-1) (by simp)) hNi
    · rw [hE, ← Complex.ofReal_mul, expWeight_mul, add_halves]
    · rw [hWdef, expWeight]
      split_ifs with hQz
      · positivity
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [hφup z hQz]
  -- absorption, then back to the normalized area measure
  have hX0 : 0 ≤ X := integral_nonneg fun z ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hW0 _)) (Real.exp_nonneg _)
  have hmain : X ≤ 8 * Real.exp (2 * C) / c / t * Y :=
    absorb hc ht0 hX0 (min_le_right _ _) hXN hNle hKY
  have eX (z : ℂ) : ‖f z - P z‖ ^ 2 * Real.exp (ψ z) = ‖v z‖ ^ 2 * W z * Real.exp (ψ z) := by
    rw [hfP, hEW]
  change Integrable (fun z ↦ ‖f z - P z‖ ^ 2 * Real.exp (ψ z)) areaMeasure ∧
    ∫ z, ‖f z - P z‖ ^ 2 * Real.exp (ψ z) ∂areaMeasure ≤ 8 * Real.exp (2 * C) / c / t *
      ∫ z, ‖dbar g z‖ ^ 2 * W z * Real.exp (ψ z) ∂areaMeasure
  simp_rw [eX]
  refine ⟨hXi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [areaMeasure, integral_smul_measure, integral_smul_measure, ← hX, ← hY, smul_eq_mul,
    smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hmain ENNReal.toReal_nonneg

end IsAdmissible

end WeightedFekete

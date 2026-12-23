/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Ginibre
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The limit kernel of the Ginibre potential at the boundary

The functions `Φ` (`normalCdf`) and `𝐅` (`boundaryKernel`) of Sections 8.2 and 8.3: Remark 8.3,
Lemmas 8.5 and 8.6 and formulas (8.4) and (8.9).

## Implementation notes

* Remark 8.3, Lemma 8.6 and the integrability of `|𝐅(z, ·)|²` come from the representation
  `𝐅(z, w) = ∫₀^∞ b_s(z) conj b_s(w) ds` (formula (*) of the blueprint).
* NOTEBOOK: the proof of Lemma 8.6 in the paper is not correct (formula (8.8) is false for `|Φ|²`,
  and the boundary term in (8.7) is `½ |Φ(-2 Re z)|²`); the lemma is true, and it is proved here
  with Plancherel's theorem.
* NOTEBOOK: in Lemma 8.5 the paper has `Im (z - w)` where `|Im (z - w)|` is needed.
* NOTEBOOK: in the proof of formula (8.9) the paper puts a factor `1 + o(1)` under an integral; it
  is not uniform near the boundary of the disc. Here the mass of `|𝐅(z, ·)|²` outside the disc is
  estimated directly.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ComplexConjugate ENNReal Topology

namespace WeightedFekete

/-- The entire function `Φ(z) = ½ erfc(-z/√2)`, the distribution function of the standard normal
law: `Φ(z) = ½ + (2π)^{-1/2} ∫₀^z e^{-ζ²/2} dζ`. -/
noncomputable def normalCdf (z : ℂ) : ℂ :=
  1 / 2 + (√(2 * Real.pi) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..1, z * Complex.exp (-(s * z) ^ 2 / 2)

/-- The kernel `𝐅(z, w) = e^{z w̄ - |z|²/2 - |w|²/2} Φ(-z - w̄)`. -/
noncomputable def boundaryKernel (z w : ℂ) : ℂ :=
  Complex.exp (z * conj w - ‖z‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2) * normalCdf (-z - conj w)

/-- Dawson's function. -/
noncomputable def dawson (t : ℝ) : ℝ := Real.exp (-t ^ 2) * ∫ x in (0 : ℝ)..t, Real.exp (x ^ 2)

/-! ### The distribution function of the normal law -/

/-- The derivative of the integral in the definition of `Φ`, by differentiation under the integral.
-/
private lemma hasDerivAt_integral_normalCdf (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ s in (0 : ℝ)..1, z * Complex.exp (-(s * z) ^ 2 / 2))
      (Complex.exp (-z₀ ^ 2 / 2)) z₀ := by
  have hcont : Continuous fun p : ℂ × ℝ ↦
      Complex.exp (-(p.2 * p.1) ^ 2 / 2) * (1 - (p.2 * p.1) ^ 2) := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).exists_bound_of_continuousOn hcont.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (s : ℝ) ↦ z * Complex.exp (-(s * z) ^ 2 / 2))
    (F' := fun (z : ℂ) (s : ℝ) ↦ Complex.exp (-(s * z) ^ 2 / 2) * (1 - (s * z) ^ 2))
    (bound := fun _ ↦ C) (μ := volume) (a := 0) (b := 1) (x₀ := z₀) (s := ball z₀ 1)
    (ball_mem_nhds _ one_pos)
    (.of_forall fun z ↦ (by fun_prop : Continuous fun s : ℝ ↦
      z * Complex.exp (-(s * z) ^ 2 / 2)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun s : ℝ ↦
      z₀ * Complex.exp (-(s * z₀) ^ 2 / 2)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-(s * z₀) ^ 2 / 2) * (1 - (s * z₀) ^ 2)).aestronglyMeasurable
    (.of_forall fun s hs z hz ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      exact hC (z, s) ⟨ball_subset_closedBall hz, Ioc_subset_Icc_self hs⟩)
    intervalIntegrable_const
    (.of_forall fun s _ z _ ↦ by
      have h1 : HasDerivAt (fun z : ℂ ↦ -((s : ℂ) * z) ^ 2 / 2) (-((s : ℂ) * z) * s) z := by
        refine ((((hasDerivAt_id z).const_mul (s : ℂ)).fun_pow 2).fun_neg.div_const
          2).congr_deriv ?_
        simp only [id_eq]
        ring
      exact ((hasDerivAt_id z).mul h1.cexp).congr_deriv (by simp only [id_eq]; ring))
  refine h.2.congr_deriv ?_
  have h2 (s : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp (-(s * z₀) ^ 2 / 2))
      (Complex.exp (-(s * z₀) ^ 2 / 2) * (1 - (s * z₀) ^ 2)) s := by
    have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * z₀) ^ 2 / 2) (-((s : ℂ) * z₀) * z₀) s := by
      refine (((h0.mul_const z₀).fun_pow 2).fun_neg.div_const 2).congr_deriv ?_
      ring
    exact (h0.mul h1.cexp).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h2 s)
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-(s * z₀) ^ 2 / 2) * (1 - (s * z₀) ^ 2)).intervalIntegrable _ _)]
  simp

/-- The derivative of `Φ` is the Gaussian density. -/
theorem hasDerivAt_normalCdf (z : ℂ) :
    HasDerivAt normalCdf ((√(2 * Real.pi) : ℂ)⁻¹ * Complex.exp (-z ^ 2 / 2)) z :=
  ((hasDerivAt_integral_normalCdf z).const_mul _).const_add _

/-- `Φ` is continuous. -/
@[fun_prop]
theorem continuous_normalCdf : Continuous normalCdf :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_normalCdf z).continuousAt

/-- `Φ(-z) = 1 - Φ(z)`. -/
private lemma normalCdf_neg (z : ℂ) : normalCdf (-z) = 1 - normalCdf z := by
  have h (s : ℝ) : -z * Complex.exp (-(s * -z) ^ 2 / 2) =
      -(z * Complex.exp (-(s * z) ^ 2 / 2)) := by
    rw [neg_mul, mul_neg (s : ℂ), neg_sq]
  simp only [normalCdf, h, intervalIntegral.integral_neg]
  ring

/-- The Gaussian `e^{-s²/2}` is integrable. -/
private lemma integrable_gauss : Integrable fun s : ℝ ↦ Real.exp (-s ^ 2 / 2) :=
  (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr
    (.of_forall fun s ↦ by ring_nf)

/-- The integral of the Gaussian over `(0, ∞)`. -/
private lemma integral_Ioi_gauss :
    ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2 / 2) = √(2 * Real.pi) / 2 := by
  have h := integral_gaussian_Ioi (1 / 2)
  rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at h
  rw [← h]
  exact integral_congr_ae (.of_forall fun s ↦ by ring_nf)

/-- The distribution function of the standard normal law. -/
noncomputable def stdCdf (x : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * ∫ s in Iic x, Real.exp (-s ^ 2 / 2)

/-- `Φ` is the distribution function of the standard normal law on the real line. -/
theorem normalCdf_ofReal (x : ℝ) : normalCdf x =
    (((√(2 * Real.pi))⁻¹ * ∫ s in Iic x, Real.exp (-s ^ 2 / 2) : ℝ) : ℂ) := by
  have h1 : ∫ s in (0 : ℝ)..1, (x : ℂ) * Complex.exp (-(s * x) ^ 2 / 2) =
      ((∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 2) : ℝ) : ℂ) := by
    have h := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
      (f := fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) x
    rw [zero_mul, one_mul, ← intervalIntegral.integral_const_mul] at h
    rw [← h, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun s _ ↦ by push_cast; rfl
  have h2 : ∫ s in Iic (0 : ℝ), Real.exp (-s ^ 2 / 2) = √(2 * Real.pi) / 2 := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, ← integral_Ioi_gauss]
    simp only [neg_sq]
  have h3 := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x)
    integrable_gauss.integrableOn integrable_gauss.integrableOn
  rw [normalCdf, h1, ← h3, h2]
  have h4 : (√(2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.two_pi_pos)
  push_cast
  field_simp
  ring

/-- `Φ` is real on the real line. -/
theorem normalCdf_eq_stdCdf (x : ℝ) : normalCdf x = (stdCdf x : ℂ) := normalCdf_ofReal x

/-- The real part of `Φ` on the real line. -/
theorem re_normalCdf (x : ℝ) : (normalCdf x).re = stdCdf x := by
  rw [normalCdf_eq_stdCdf, Complex.ofReal_re]

/-- `stdCdf` is the distribution function of Mathlib's standard normal law. -/
private lemma stdCdf_eq_cdf :
    stdCdf = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) := by
  funext x
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _), stdCdf, ← integral_const_mul]
  simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]

/-- `stdCdf (-x) = 1 - stdCdf x`. -/
private lemma stdCdf_neg (x : ℝ) : stdCdf (-x) = 1 - stdCdf x := by
  have h := normalCdf_neg x
  rw [← Complex.ofReal_neg, normalCdf_eq_stdCdf, normalCdf_eq_stdCdf] at h
  exact_mod_cast h

/-- The distribution function is nonnegative. -/
private lemma stdCdf_nonneg (x : ℝ) : 0 ≤ stdCdf x :=
  stdCdf_eq_cdf ▸ ProbabilityTheory.cdf_nonneg _ x

/-- The distribution function is smaller than `1`. -/
theorem stdCdf_lt_one (x : ℝ) : stdCdf x < 1 := by
  have h : 0 < stdCdf (-x) := by
    refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 Real.two_pi_pos)) ?_
    refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
      integrable_gauss.integrableOn).2 ?_
    rw [Function.support_eq_univ fun s ↦ (Real.exp_pos _).ne', univ_inter, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  linarith [stdCdf_neg x]

/-- The distribution function tends to `0` at `-∞`. -/
private lemma tendsto_stdCdf_atBot : Tendsto stdCdf atBot (𝓝 0) :=
  stdCdf_eq_cdf ▸ ProbabilityTheory.tendsto_cdf_atBot _

/-- The distribution function tends to `1` at `+∞`. -/
theorem tendsto_stdCdf_atTop : Tendsto stdCdf atTop (𝓝 1) :=
  stdCdf_eq_cdf ▸ ProbabilityTheory.tendsto_cdf_atTop _

/-! ### The representation of the kernel on a half-line -/

/-- A Gaussian bound for `e^{-(s+u)²/2}`, uniform for `|u| ≤ M`. -/
private lemma norm_exp_gauss_le {u : ℂ} {M s : ℝ} (hu : ‖u‖ ≤ M) (hs : 0 ≤ s) :
    ‖Complex.exp (-((s : ℂ) + u) ^ 2 / 2)‖ ≤
      Real.exp (3 * M ^ 2 / 2) * Real.exp (-(1 / 4) * s ^ 2) := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm u).trans hu)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm u).trans hu)
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have h3 : (-((s : ℂ) + u) ^ 2 / 2).re = -((s + u.re) ^ 2 - u.im ^ 2) / 2 := by
    simp [sq, Complex.mul_re]
  rw [h3]
  have h4 : u.im ^ 2 ≤ M ^ 2 := sq_le_sq' h2.1 h2.2
  have h5 : -M * s ≤ u.re * s := mul_le_mul_of_nonneg_right h1.1 hs
  nlinarith [sq_nonneg (s / 2 - M), sq_nonneg u.re]

/-- `s ↦ e^{-(s+u)²/2}` is integrable on `(0, ∞)`. -/
private lemma integrable_exp_gauss (u : ℂ) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (-((s : ℂ) + u) ^ 2 / 2)) (Ioi 0) := by
  refine (((integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul
    (Real.exp (3 * ‖u‖ ^ 2 / 2))).integrableOn).mono'
    (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-((s : ℂ) + u) ^ 2 / 2)).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
    norm_exp_gauss_le le_rfl (le_of_lt hs)

/-- The derivative in `u` of `∫₀^∞ e^{-(s+u)²/2} ds`. -/
private lemma hasDerivAt_integral_Ioi_gauss (u₀ : ℂ) :
    HasDerivAt (fun u : ℂ ↦ ∫ s in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) + u) ^ 2 / 2))
      (-Complex.exp (-u₀ ^ 2 / 2)) u₀ := by
  set M : ℝ := ‖u₀‖ + 1
  have hbound : IntegrableOn (fun s : ℝ ↦ Real.exp (3 * M ^ 2 / 2) *
      (s * Real.exp (-(1 / 4) * s ^ 2) + M * Real.exp (-(1 / 4) * s ^ 2))) (Ioi 0) :=
    (((integrable_mul_exp_neg_mul_sq (by norm_num)).add
      ((integrable_exp_neg_mul_sq (by norm_num)).const_mul M)).const_mul _).integrableOn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (u : ℂ) (s : ℝ) ↦ Complex.exp (-((s : ℂ) + u) ^ 2 / 2))
    (F' := fun (u : ℂ) (s : ℝ) ↦ Complex.exp (-((s : ℂ) + u) ^ 2 / 2) * -((s : ℂ) + u))
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := u₀) (s := ball u₀ 1) (ball_mem_nhds _ one_pos)
    (.of_forall fun u ↦ (integrable_exp_gauss u).aestronglyMeasurable)
    (integrable_exp_gauss u₀)
    (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-((s : ℂ) + u₀) ^ 2 / 2) * -((s : ℂ) + u₀)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) u hu ↦ by
      have huM : ‖u‖ ≤ M := by
        have := norm_le_norm_add_norm_sub' u u₀
        rw [mem_ball, dist_eq_norm] at hu
        linarith
      rw [norm_mul, norm_neg]
      refine (mul_le_mul (norm_exp_gauss_le huM hs.le) ((norm_add_le _ _).trans
        (add_le_add (Complex.norm_of_nonneg hs.le).le huM)) (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    hbound
    (.of_forall fun s u _ ↦ by
      have h1 : HasDerivAt (fun u : ℂ ↦ -((s : ℂ) + u) ^ 2 / 2) (-((s : ℂ) + u)) u := by
        refine ((((hasDerivAt_id u).const_add (s : ℂ)).fun_pow 2).fun_neg.div_const
          2).congr_deriv ?_
        simp only [id_eq]
        ring
      exact h1.cexp)
  refine h.2.congr_deriv ?_
  have h2 (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((s : ℂ) + u₀) ^ 2 / 2))
      (Complex.exp (-((s : ℂ) + u₀) ^ 2 / 2) * -((s : ℂ) + u₀)) s := by
    have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) + u₀) ^ 2 / 2) (-((s : ℂ) + u₀)) s := by
      refine (((h0.add_const u₀).fun_pow 2).fun_neg.div_const 2).congr_deriv ?_
      ring
    exact h1.cexp
  have h3 : Tendsto (fun s : ℝ ↦ Complex.exp (-((s : ℂ) + u₀) ^ 2 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s hs ↦
      norm_exp_gauss_le le_rfl hs) ?_
    rw [← mul_zero (Real.exp (3 * ‖u₀‖ ^ 2 / 2))]
    exact (Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
      (by norm_num : (-(1 / 4) : ℝ) < 0))).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ h2 s) h.1 h3]
  simp

/-- `Φ(-u)` as an integral over the half-line. -/
private lemma normalCdf_neg_eq_integral (u : ℂ) : normalCdf (-u) =
    (√(2 * Real.pi) : ℂ)⁻¹ * ∫ s in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) + u) ^ 2 / 2) := by
  set G : ℂ → ℂ := fun u ↦ normalCdf (-u) -
    (√(2 * Real.pi) : ℂ)⁻¹ * ∫ s in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) + u) ^ 2 / 2) with hG
  have hd (u : ℂ) : HasDerivAt G 0 u := by
    have h1 := (hasDerivAt_normalCdf (-u)).comp u (hasDerivAt_neg u)
    refine (h1.sub ((hasDerivAt_integral_Ioi_gauss u).const_mul _)).congr_deriv ?_
    rw [neg_sq]
    ring
  have h0 : G 0 = 0 := by
    have h1 : ∫ s in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) + 0) ^ 2 / 2) =
        ((√(2 * Real.pi) / 2 : ℝ) : ℂ) := by
      rw [← integral_Ioi_gauss, ← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun s ↦ by simp)
    have h2 : (√(2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.two_pi_pos)
    simp only [hG, h1, neg_zero]
    rw [show normalCdf 0 = 1 / 2 by simp [normalCdf], Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) u 0
  rw [h0] at h
  exact sub_eq_zero.1 h

/-- The amplitude `(2π)^{-1/4}` of the functions `b_s`. -/
private noncomputable def amp : ℝ := √(√(2 * Real.pi))⁻¹

/-- The square of `amp`. -/
private lemma amp_mul_amp : amp * amp = (√(2 * Real.pi))⁻¹ :=
  Real.mul_self_sqrt (by positivity)

/-- `amp` is nonnegative. -/
private lemma amp_nonneg : 0 ≤ amp := Real.sqrt_nonneg _

/-- The functions `b_s(z)` of formula (*): `𝐅(z, w) = ∫₀^∞ b_s(z) conj b_s(w) ds`. -/
private noncomputable def bfun (s : ℝ) (z : ℂ) : ℂ :=
  amp * Complex.exp (-(‖z‖ : ℂ) ^ 2 / 2 - z ^ 2 / 2 - s * z - (s : ℂ) ^ 2 / 4)

/-- `b_s(z)` is continuous in `s`. -/
private lemma continuous_bfun (z : ℂ) : Continuous fun s ↦ bfun s z := by
  unfold bfun
  fun_prop

/-- `b_s(z)` split in modulus and phase. -/
private lemma bfun_eq (s : ℝ) (z : ℂ) : bfun s z =
    amp * Real.exp (-(z.re + s / 2) ^ 2) * Complex.exp (-(Complex.I * (z.im * (z.re + s)))) := by
  have h : -(‖z‖ : ℂ) ^ 2 / 2 - z ^ 2 / 2 - s * z - (s : ℂ) ^ 2 / 4 =
      ((-(z.re + s / 2) ^ 2 : ℝ) : ℂ) + -(Complex.I * (z.im * (z.re + s))) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    push_cast
    linear_combination (-(z.im : ℂ) ^ 2 / 2) * Complex.I_sq
  rw [bfun, h, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc]

/-- The modulus of `b_s(z)`. -/
private lemma norm_bfun (s : ℝ) (z : ℂ) : ‖bfun s z‖ = amp * Real.exp (-(z.re + s / 2) ^ 2) := by
  have h : -(Complex.I * (z.im * (z.re + s))) = ((-(z.im * (z.re + s)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [bfun_eq, h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_mul,
    Complex.norm_of_nonneg (mul_nonneg amp_nonneg (Real.exp_pos _).le)]

/-- The square of the modulus of `b_s(z)` is a Gaussian in `s`. -/
private lemma norm_sq_bfun (s : ℝ) (z : ℂ) :
    ‖bfun s z‖ ^ 2 = (√(2 * Real.pi))⁻¹ * Real.exp (-2 * (s / 2 + z.re) ^ 2) := by
  rw [norm_bfun, mul_pow, sq amp, amp_mul_amp, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- `s ↦ |b_s(z)|²` is integrable. -/
private lemma integrable_norm_sq_bfun (z : ℂ) : Integrable fun s ↦ ‖bfun s z‖ ^ 2 := by
  simp only [norm_sq_bfun]
  exact (((integrable_exp_neg_mul_sq two_pos).comp_add_right z.re).comp_div two_ne_zero).const_mul _

/-- `s ↦ b_s(z)` is in `L²(0, ∞)`. -/
private lemma memLp_bfun (z : ℂ) :
    MemLp (fun s ↦ bfun s z) 2 (volume.restrict (Ioi 0)) :=
  (memLp_two_iff_integrable_sq_norm (continuous_bfun z).aestronglyMeasurable).2
    (integrable_norm_sq_bfun z).integrableOn

/-- `s ↦ b_s(z)` is integrable on `(0, ∞)`. -/
private lemma integrable_bfun (z : ℂ) : IntegrableOn (fun s ↦ bfun s z) (Ioi 0) := by
  have h : Integrable fun s : ℝ ↦ amp * Real.exp (-1 * (s / 2 + z.re) ^ 2) :=
    (((integrable_exp_neg_mul_sq one_pos).comp_add_right z.re).comp_div two_ne_zero).const_mul _
  refine h.integrableOn.mono' (continuous_bfun z).aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [norm_bfun]
  exact le_of_eq (by ring_nf)

/-- Formula (*). -/
private lemma boundaryKernel_eq_integral (z w : ℂ) :
    boundaryKernel z w = ∫ s in Ioi (0 : ℝ), bfun s z * conj (bfun s w) := by
  have h (s : ℝ) : bfun s z * conj (bfun s w) =
      Complex.exp (z * conj w - ‖z‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2) * (√(2 * Real.pi) : ℂ)⁻¹ *
        Complex.exp (-((s : ℂ) + (z + conj w)) ^ 2 / 2) := by
    rw [← Complex.ofReal_inv, ← amp_mul_amp, Complex.ofReal_mul]
    simp only [bfun, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_sub, map_div₀,
      map_neg, map_pow, map_ofNat]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    conv_rhs => rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp only [h]
  rw [integral_const_mul, mul_assoc, ← normalCdf_neg_eq_integral, boundaryKernel, neg_add']

/-! ### Estimates of the kernel -/

/-- `𝐅` is continuous. -/
@[fun_prop]
theorem continuous_boundaryKernel :
    Continuous fun p : ℂ × ℂ ↦ boundaryKernel p.1 p.2 := by
  unfold boundaryKernel
  fun_prop

/-- The modulus of `𝐅` is a Gaussian times `|Φ|`. -/
private lemma norm_boundaryKernel (z w : ℂ) :
    ‖boundaryKernel z w‖ = Real.exp (-‖z - w‖ ^ 2 / 2) * ‖normalCdf (-z - conj w)‖ := by
  rw [boundaryKernel, norm_mul, Complex.norm_exp]
  congr 2
  simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.sub_im]
  ring

/-- `𝐅(z, z) = Φ(-2 Re z)`. -/
private lemma boundaryKernel_self (z : ℂ) : boundaryKernel z z = stdCdf (-(2 * z.re)) := by
  have h1 : z * conj z - (‖z‖ : ℂ) ^ 2 / 2 - (‖z‖ : ℂ) ^ 2 / 2 = 0 := by
    rw [Complex.mul_conj']
    ring
  have h2 : -z - conj z = ((-(2 * z.re) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, ← neg_add', Complex.add_conj]
    push_cast
    rfl
  rw [boundaryKernel, h1, h2, Complex.exp_zero, one_mul, normalCdf_eq_stdCdf]

/-- `|𝐅(z, z)| = Φ(-2 Re z)`. -/
theorem norm_boundaryKernel_self (z : ℂ) :
    ‖boundaryKernel z z‖ = stdCdf (-(2 * z.re)) := by
  rw [boundaryKernel_self, Complex.norm_of_nonneg (stdCdf_nonneg _)]

/-- `∫₀^∞ |b_s(z)|² ds = Φ(-2 Re z)`. -/
private lemma integral_norm_sq_bfun (z : ℂ) :
    ∫ s in Ioi (0 : ℝ), ‖bfun s z‖ ^ 2 = stdCdf (-(2 * z.re)) := by
  have h := boundaryKernel_eq_integral z z
  simp only [Complex.mul_conj', boundaryKernel_self, ← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h.symm
/-- **Remark 8.3**: `|𝐅(z, w)|² ≤ 𝐅(z, z) 𝐅(w, w)`. -/
theorem norm_boundaryKernel_sq_le (z w : ℂ) :
    ‖boundaryKernel z w‖ ^ 2 ≤ ‖boundaryKernel z z‖ * ‖boundaryKernel w w‖ := by
  have hm (u : ℂ) : MemLp (fun s ↦ bfun s u) (ENNReal.ofReal 2) (volume.restrict (Ioi 0)) := by
    rw [ENNReal.ofReal_ofNat]
    exact memLp_bfun u
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hm z) (hm w)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, integral_norm_sq_bfun,
    ← norm_boundaryKernel_self] at h
  have h2 : ‖boundaryKernel z w‖ ≤ √‖boundaryKernel z z‖ * √‖boundaryKernel w w‖ := by
    refine le_trans ?_ h
    rw [boundaryKernel_eq_integral]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, RCLike.norm_conj]
  rw [← Real.sqrt_mul (norm_nonneg _)] at h2
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).1 h2

/-- **Remark 8.3**: `|𝐅| < 1`. -/
theorem norm_boundaryKernel_lt_one (z w : ℂ) : ‖boundaryKernel z w‖ < 1 := by
  have h := norm_boundaryKernel_sq_le z w
  rw [norm_boundaryKernel_self, norm_boundaryKernel_self] at h
  have h1 : stdCdf (-(2 * z.re)) * stdCdf (-(2 * w.re)) < 1 := by
    nlinarith [stdCdf_nonneg (-(2 * z.re)), stdCdf_lt_one (-(2 * z.re)),
      stdCdf_lt_one (-(2 * w.re))]
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (h.trans_lt h1)

/-- The integral of `e^{s²/2}` in terms of Dawson's function. -/
private lemma abs_integral_exp_sq_half (b : ℝ) :
    |∫ s in (0 : ℝ)..b, Real.exp (s ^ 2 / 2)| =
      √2 * (Real.exp (b ^ 2 / 2) * dawson (|b| / √2)) := by
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..|b|, Real.exp (s ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (abs_nonneg _) fun _ _ ↦ (Real.exp_pos _).le
  have h1 : |∫ s in (0 : ℝ)..b, Real.exp (s ^ 2 / 2)| =
      ∫ s in (0 : ℝ)..|b|, Real.exp (s ^ 2 / 2) := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb] at h0 ⊢
      rw [abs_of_nonneg h0]
    · have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := -b)
        (fun s : ℝ ↦ Real.exp (s ^ 2 / 2))
      simp only [neg_sq, neg_neg, neg_zero] at h2
      rw [abs_of_nonpos hb] at h0 ⊢
      rw [intervalIntegral.integral_symm, abs_neg, ← h2, abs_of_nonneg h0]
  have h3 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := |b| / √2)
    (f := fun s : ℝ ↦ Real.exp (s ^ 2 / 2)) √2
  have h4 : √2 * (|b| / √2) = |b| := by field_simp
  have h5 (x : ℝ) : (√2 * x) ^ 2 / 2 = x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have h6 : (|b| / √2) ^ 2 = b ^ 2 / 2 := by
    rw [div_pow, sq_abs, Real.sq_sqrt zero_le_two]
  rw [mul_zero, h4] at h3
  simp only [h5] at h3
  rw [h1, ← h3, dawson, ← mul_assoc (Real.exp _), ← Real.exp_add, h6, add_neg_cancel,
    Real.exp_zero, one_mul]

/-- A bound of `|Φ(a + ib)|` by integration along the vertical segment. -/
private lemma norm_normalCdf_add_mul_I_le (a b : ℝ) :
    ‖normalCdf (a + b * Complex.I)‖ ≤ 1 + (√(2 * Real.pi))⁻¹ *
      (Real.exp (-a ^ 2 / 2) * |∫ s in (0 : ℝ)..b, Real.exp (s ^ 2 / 2)|) := by
  set g : ℝ → ℂ := fun s ↦
    (√(2 * Real.pi) : ℂ)⁻¹ * Complex.exp (-(a + s * Complex.I) ^ 2 / 2) * Complex.I with hg
  have hgc : Continuous g := by fun_prop
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ normalCdf (a + s * Complex.I)) (g s) s := by
    have h0 : HasDerivAt (fun s : ℝ ↦ (a : ℂ) + s * Complex.I) Complex.I s := by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (a : ℂ)
      simpa using h
    exact (hasDerivAt_normalCdf _).comp s h0
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b) (fun s _ ↦ hd s)
    (hgc.intervalIntegrable _ _)
  rw [Complex.ofReal_zero, zero_mul, add_zero, eq_sub_iff_add_eq] at h1
  have h2 : ‖∫ s in (0 : ℝ)..b, g s‖ ≤ |∫ s in (0 : ℝ)..b,
      (√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) * Real.exp (s ^ 2 / 2)| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le (.of_forall fun s ↦ le_of_eq ?_)
      ((by fun_prop : Continuous fun s : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) *
        Real.exp (s ^ 2 / 2)).intervalIntegrable _ _)
    have h3 : (-((a : ℂ) + s * Complex.I) ^ 2 / 2).re = -a ^ 2 / 2 + s ^ 2 / 2 := by
      simp only [sq, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im,
        Complex.div_ofNat_re]
      ring
    rw [hg]
    simp only [norm_mul, norm_inv, Complex.norm_I, mul_one, Complex.norm_exp, h3, Real.exp_add,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    ring
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity), mul_assoc] at h2
  have h4 : ‖normalCdf a‖ ≤ 1 := by
    rw [normalCdf_eq_stdCdf, Complex.norm_of_nonneg (stdCdf_nonneg _)]
    exact (stdCdf_lt_one _).le
  rw [← h1]
  exact (norm_add_le _ _).trans (by linarith)

/-- Dawson's function is nonnegative on `[0, ∞)`. -/
private lemma dawson_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ dawson x :=
  mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg hx fun _ _ ↦ (Real.exp_pos _).le)
/-- **Lemma 8.5**, formula (8.5). (Dawson's function is odd, so `|Im(z - w)|` is needed.) -/
theorem lemma8_5 (z w : ℂ) : ‖boundaryKernel z w‖ ≤ Real.exp (-‖z - w‖ ^ 2 / 2) +
    Real.exp (-(z - w).re ^ 2 / 2) * (√Real.pi)⁻¹ * dawson (|(z - w).im| / √2) := by
  set a : ℝ := -(z.re + w.re) with ha
  set b : ℝ := -(z.im - w.im) with hb
  have h1 : -z - conj w = a + b * Complex.I := by
    refine Complex.ext ?_ ?_ <;> simp [ha, hb] <;> ring
  have h2 : ‖z - w‖ ^ 2 = (z - w).re ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hb, Complex.sub_im]
    ring
  have h3 : |(z - w).im| = |b| := by rw [hb, abs_neg, Complex.sub_im]
  rw [norm_boundaryKernel, h1, h3]
  refine (mul_le_mul_of_nonneg_left (norm_normalCdf_add_mul_I_le a b) (Real.exp_pos _).le).trans ?_
  rw [mul_add, mul_one, abs_integral_exp_sq_half]
  refine add_le_add le_rfl ?_
  have hD : 0 ≤ dawson (|b| / √2) := dawson_nonneg (by positivity)
  have h4 : (√(2 * Real.pi))⁻¹ * √2 = (√Real.pi)⁻¹ := by
    rw [Real.sqrt_mul zero_le_two]
    field_simp
  have h5 : Real.exp (-‖z - w‖ ^ 2 / 2) * Real.exp (b ^ 2 / 2) =
      Real.exp (-(z - w).re ^ 2 / 2) := by
    rw [← Real.exp_add, h2]
    ring_nf
  have h6 : Real.exp (-a ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
  calc _ = (Real.exp (-‖z - w‖ ^ 2 / 2) * Real.exp (b ^ 2 / 2)) * ((√(2 * Real.pi))⁻¹ * √2) *
        dawson (|b| / √2) * Real.exp (-a ^ 2 / 2) := by ring
    _ ≤ (Real.exp (-‖z - w‖ ^ 2 / 2) * Real.exp (b ^ 2 / 2)) * ((√(2 * Real.pi))⁻¹ * √2) *
        dawson (|b| / √2) * 1 := by
      exact mul_le_mul_of_nonneg_left h6 (mul_nonneg (by positivity) hD)
    _ = _ := by rw [h4, h5, mul_one]

/-- Dawson's function is at most `2 / (1 + x)` on `[0, ∞)`. -/
private lemma dawson_le {x : ℝ} (hx : 0 ≤ x) : dawson x ≤ 2 / (1 + x) := by
  have hint (c : ℝ → ℝ) (hc : Continuous c) : IntervalIntegrable c volume 0 x :=
    hc.intervalIntegrable _ _
  rw [dawson, le_div_iff₀ (by linarith)]
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) :=
    intervalIntegral.integral_nonneg hx fun _ _ ↦ (Real.exp_pos _).le
  have h1 : Real.exp (-x ^ 2) * Real.exp (x ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rcases le_total x 1 with h | h
  · have h2 : ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) ≤ ∫ _ in (0 : ℝ)..x, Real.exp (x ^ 2) :=
      intervalIntegral.integral_mono_on hx (hint _ (by fun_prop)) (hint _ continuous_const)
        fun t ht ↦ Real.exp_le_exp.2 (pow_le_pow_left₀ ht.1 ht.2 2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-x ^ 2)).le
    rw [mul_left_comm, h1, mul_one] at h3
    refine (mul_le_mul_of_nonneg_right h3 (by linarith)).trans ?_
    nlinarith
  · have h2 : ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) ≤ ∫ t in (0 : ℝ)..x, Real.exp (x * t) :=
      intervalIntegral.integral_mono_on hx (hint _ (by fun_prop)) (hint _ (by fun_prop))
        fun t ht ↦ Real.exp_le_exp.2 (by
          rw [sq]
          exact mul_le_mul_of_nonneg_right ht.2 ht.1)
    have h4 : x * ∫ t in (0 : ℝ)..x, Real.exp (x * t) = Real.exp (x ^ 2) - 1 := by
      rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero, integral_exp, Real.exp_zero, sq]
    have h5 : x * (Real.exp (-x ^ 2) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ x))
        (Real.exp_pos (-x ^ 2)).le
      rw [h4, mul_sub, mul_one, h1, mul_left_comm] at this
      linarith [Real.exp_pos (-x ^ 2)]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h5 zero_le_two).trans_eq (mul_one 2))
    have h6 := mul_nonneg (Real.exp_pos (-x ^ 2)).le h0
    nlinarith

/-- `(1 + x) e^{-x²/2} ≤ 2`. -/
private lemma one_add_mul_exp_le (x : ℝ) : (1 + x) * Real.exp (-x ^ 2 / 2) ≤ 2 := by
  have h1 : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (x ^ 2 / 2)]
  have h2 : 1 + x ≤ 2 * Real.exp (x ^ 2 / 2) := by nlinarith [sq_nonneg (x - 1)]
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h2
/-- **Lemma 8.5**, the decay. -/
theorem lemma8_5_decay : ∃ C : ℝ, ∀ z w, ‖boundaryKernel z w‖ ≤ C / (1 + ‖z - w‖) := by
  refine ⟨10, fun z w ↦ ?_⟩
  set r := ‖z - w‖ with hr
  set X := |(z - w).re| with hX
  set Y := |(z - w).im| with hY
  have hX0 : 0 ≤ X := abs_nonneg _
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hrXY : r ≤ X + Y := Complex.norm_le_abs_re_add_abs_im _
  set D := dawson (Y / √2) with hD
  have hD0 : 0 ≤ D := dawson_nonneg (by positivity)
  have hDY : (1 + Y) * D ≤ 4 := by
    have h1 : D ≤ 2 / (1 + Y / √2) := dawson_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 1 + Y ≤ 2 * (1 + Y / √2) := by
      have : Y / 2 ≤ Y / √2 := div_le_div_of_nonneg_left hY0 (by positivity)
        (Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hD0]
  have h1 := lemma8_5 z w
  rw [← sq_abs (z - w).re, ← hX, ← hY, ← hD, ← hr] at h1
  have hpi : (√Real.pi)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi]))
  have h2 : (1 + r) * (Real.exp (-X ^ 2 / 2) * D) ≤ 8 := by
    have h3 : 1 + r ≤ (1 + X) * (1 + Y) := by nlinarith [mul_nonneg hX0 hY0]
    calc _ ≤ (1 + X) * (1 + Y) * (Real.exp (-X ^ 2 / 2) * D) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ((1 + X) * Real.exp (-X ^ 2 / 2)) * ((1 + Y) * D) := by ring
      _ ≤ 2 * 4 := mul_le_mul (one_add_mul_exp_le X) hDY (by positivity) zero_le_two
      _ = 8 := by norm_num
  have h4 : Real.exp (-X ^ 2 / 2) * (√Real.pi)⁻¹ * D ≤ Real.exp (-X ^ 2 / 2) * D :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le hpi) hD0
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h4)) (by positivity)).trans ?_
  rw [mul_add]
  linarith [one_add_mul_exp_le r]

/-! ### Changes of variables -/

/-- A set integral for `dA` is `π⁻¹` times the Lebesgue integral. -/
private lemma setIntegral_areaMeasure (s : Set ℂ) (f : ℂ → ℝ) :
    ∫ z in s, f z ∂areaMeasure = Real.pi⁻¹ * ∫ z in s, f z := by
  rw [areaMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- An integral for `dA` is `π⁻¹` times the Lebesgue integral. -/
private lemma integral_areaMeasure (f : ℂ → ℝ) :
    ∫ z, f z ∂areaMeasure = Real.pi⁻¹ * ∫ z, f z := by
  rw [areaMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- The normalized area of a disc. -/
theorem areaMeasure_ball (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    areaMeasure.real (ball c R) = R ^ 2 := by
  rw [areaMeasure, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
    measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.coe_toReal, NNReal.coe_real_pi]
  field_simp

/-- The area measure is s-finite. -/
instance : SFinite areaMeasure := by
  unfold areaMeasure
  infer_instance

/-- A disc has finite area. -/
private lemma areaMeasure_ball_ne_top (c : ℂ) (R : ℝ) : areaMeasure (ball c R) ≠ ⊤ := by
  rw [areaMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- A disc has finite area. -/
theorem isFiniteMeasure_restrict_ball (c : ℂ) (R : ℝ) :
    IsFiniteMeasure (areaMeasure.restrict (ball c R)) :=
  isFiniteMeasure_restrict.2 (areaMeasure_ball_ne_top c R)

/-- The substitution `z = c + r u` in an integral over a disc. -/
theorem setIntegral_ball_comp (c : ℂ) {r R : ℝ} (hr : 0 < r) (f : ℂ → ℝ) :
    ∫ z in ball c (r * R), f z ∂areaMeasure =
      r ^ 2 * ∫ u in ball 0 R, f (c + r * u) ∂areaMeasure := by
  have hmem (u : ℂ) : c + r • u ∈ ball c (r * R) ↔ u ∈ ball 0 R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
      mem_ball_zero_iff, mul_lt_mul_iff_right₀ hr]
  have h1 : ∫ u, (ball c (r * R)).indicator f (c + r • u) =
      (r ^ 2)⁻¹ * ∫ z, (ball c (r * R)).indicator f z := by
    rw [Measure.integral_comp_smul volume (fun x ↦ (ball c (r * R)).indicator f (c + x)),
      integral_add_left_eq_self, Complex.finrank_real_complex,
      abs_of_pos (by positivity), smul_eq_mul]
  have h2 : (fun u ↦ (ball c (r * R)).indicator f (c + r • u)) =
      (ball 0 R).indicator fun u ↦ f (c + r * u) := by
    funext u
    by_cases h : u ∈ ball 0 R
    · rw [indicator_of_mem h, indicator_of_mem ((hmem u).2 h), Complex.real_smul]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hmem u).1 h)]
  rw [h2, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at h1
  rw [setIntegral_areaMeasure, setIntegral_areaMeasure, h1]
  field_simp

/-- Translation of an integral over a disc. -/
theorem setIntegral_ball_add (c : ℂ) (R : ℝ) (f : ℂ → ℝ) :
    ∫ z in ball c R, f z ∂areaMeasure = ∫ u in ball 0 R, f (c + u) ∂areaMeasure := by
  simpa using setIntegral_ball_comp c (R := R) one_pos f

/-- The substitution `w = r z` in an integral over a disc. -/
private lemma setIntegral_ball_scale (c : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (f : ℂ → ℝ) :
    ∫ z in ball c R, f (r * z) ∂areaMeasure =
      (r ^ 2)⁻¹ * ∫ z in ball (r * c) (r * R), f z ∂areaMeasure := by
  have h1 := setIntegral_ball_comp c (R := 1) hR fun z ↦ f (r * z)
  have h2 := setIntegral_ball_comp (r * c) (R := 1) (mul_pos hr hR) f
  have h3 (u : ℂ) : f (r * (c + R * u)) = f (r * c + (r * R : ℝ) * u) := by
    push_cast
    ring_nf
  rw [mul_one] at h1 h2
  rw [h1, h2]
  simp only [h3]
  field_simp

/-- Rotation invariance of the integral over the unit disc. -/
theorem setIntegral_unitBall_rotate {z₀ : ℂ} (h : ‖z₀‖ = 1) (f : ℂ → ℝ) :
    ∫ u in ball (0 : ℂ) 1, f (z₀ * u) ∂areaMeasure = ∫ u in ball 0 1, f u ∂areaMeasure := by
  set e := rotation ⟨z₀, mem_sphere_zero_iff_norm.2 h⟩
  have h2 : e ⁻¹' ball 0 1 = ball 0 1 := by
    rw [e.preimage_ball, map_zero]
  have h3 := e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    f (ball 0 1)
  rw [h2] at h3
  rw [setIntegral_areaMeasure, setIntegral_areaMeasure]
  exact congrArg (Real.pi⁻¹ * ·) h3
/-! ### Lemma 8.6 -/

/-- The function whose Fourier transform gives `y ↦ 𝐅(z, x + iy)`. -/
private noncomputable def fourierData (z : ℂ) (x : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator fun s ↦ bfun s z * (amp * Real.exp (-(x + s / 2) ^ 2) : ℝ)

/-- On a vertical line, `|𝐅(z, x + iy)|` is the modulus of a Fourier transform in `y`. -/
private lemma norm_boundaryKernel_eq_norm_fourier (z : ℂ) (x y : ℝ) :
    ‖boundaryKernel z (x + y * Complex.I)‖ =
      ‖FourierTransform.fourier (fourierData z x) (y / -(2 * Real.pi))‖ := by
  have h1 (s : ℝ) : conj (bfun s (x + y * Complex.I)) =
      (amp * Real.exp (-(x + s / 2) ^ 2) : ℝ) * Complex.exp ((x * y : ℝ) * Complex.I) *
        Complex.exp ((s * y : ℝ) * Complex.I) := by
    have hre : (x + y * Complex.I : ℂ).re = x := by simp
    have him : (x + y * Complex.I : ℂ).im = y := by simp
    rw [bfun_eq, hre, him, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.exp_conj, mul_assoc _ (Complex.exp _), ← Complex.exp_add, Complex.ofReal_mul]
    congr 2
    simp only [map_neg, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have h2 : boundaryKernel z (x + y * Complex.I) = Complex.exp ((x * y : ℝ) * Complex.I) *
      FourierTransform.fourier (fourierData z x) (y / -(2 * Real.pi)) := by
    rw [boundaryKernel_eq_integral, Real.fourier_real_eq_integral_exp_smul,
      ← integral_indicator measurableSet_Ioi, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have h3 : -2 * Real.pi * s * (y / -(2 * Real.pi)) = s * y := by
      field_simp
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · simp only [fourierData, indicator_of_mem hs, h1, h3, smul_eq_mul]
      ring
    · simp only [fourierData, indicator_of_notMem hs, smul_zero, mul_zero]
  rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `fourierData` is dominated by `b_s(z)`. -/
private lemma norm_fourierData_le (z : ℂ) (x s : ℝ) :
    ‖fourierData z x s‖ ≤ ‖(Ioi 0).indicator (fun s ↦ bfun s z) s‖ * amp := by
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · rw [fourierData, indicator_of_mem hs, indicator_of_mem hs, norm_mul,
      Complex.norm_of_nonneg (mul_nonneg amp_nonneg (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right amp_nonneg
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)))) (norm_nonneg _)
  · simp [fourierData, indicator_of_notMem hs]

/-- `fourierData` is a.e. strongly measurable. -/
private lemma aestronglyMeasurable_fourierData (z : ℂ) (x : ℝ) :
    AEStronglyMeasurable (fourierData z x) volume := by
  refine (Continuous.aestronglyMeasurable ?_).indicator measurableSet_Ioi
  exact (continuous_bfun z).mul (by fun_prop)

/-- Plancherel's theorem on a vertical line. -/
private lemma integral_norm_sq_boundaryKernel_line (z : ℂ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ ‖boundaryKernel z (x + y * Complex.I)‖ ^ 2) ∧
      ∫ y : ℝ, ‖boundaryKernel z (x + y * Complex.I)‖ ^ 2 =
        2 * Real.pi * ∫ s in Ioi (0 : ℝ),
          ‖bfun s z‖ ^ 2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-2 * (x + s / 2) ^ 2)) := by
  have hi : Integrable (fourierData z x) :=
    (((integrable_indicator_iff measurableSet_Ioi).2 (integrable_bfun z)).norm.mul_const amp).mono'
      (aestronglyMeasurable_fourierData z x) (.of_forall (norm_fourierData_le z x))
  have h2 : MemLp (fourierData z x) 2 := by
    have h : MemLp ((Ioi 0).indicator fun s ↦ bfun s z) 2 :=
      (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 (memLp_bfun z)
    refine h.of_le_mul (c := amp) (aestronglyMeasurable_fourierData z x) (.of_forall fun s ↦ ?_)
    exact (norm_fourierData_le z x s).trans_eq (mul_comm _ _)
  have hF : Integrable fun ξ ↦ ‖FourierTransform.fourier (fourierData z x) ξ‖ ^ 2 :=
    (hi.memLp_fourier_two h2).integrable_norm_pow two_ne_zero
  have hne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.2 Real.two_pi_pos.ne'
  simp only [norm_boundaryKernel_eq_norm_fourier]
  refine ⟨hF.comp_div hne, ?_⟩
  rw [Measure.integral_comp_div (fun ξ ↦ ‖FourierTransform.fourier (fourierData z x) ξ‖ ^ 2),
    hi.integral_norm_fourier_sq_eq h2, abs_neg, abs_of_pos Real.two_pi_pos, smul_eq_mul,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · have h3 : (amp * Real.exp (-(x + s / 2) ^ 2)) ^ 2 =
        (√(2 * Real.pi))⁻¹ * Real.exp (-2 * (x + s / 2) ^ 2) := by
      rw [mul_pow, sq amp, amp_mul_amp, ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    simp only [fourierData, indicator_of_mem hs]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, h3]
  · simp [fourierData, indicator_of_notMem hs]

/-- `∫ |𝐅(z, w)|² dm(w) = π Φ(-2 Re z)`, with Lebesgue measure. -/
private lemma lintegral_norm_sq_boundaryKernel (z : ℂ) :
    ∫⁻ w : ℂ, ENNReal.ofReal (‖boundaryKernel z w‖ ^ 2) =
      ENNReal.ofReal (Real.pi * stdCdf (-(2 * z.re))) := by
  set c : ℝ := (√(2 * Real.pi))⁻¹ with hc
  have hprod : ∫⁻ w : ℂ, ENNReal.ofReal (‖boundaryKernel z w‖ ^ 2) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (‖boundaryKernel z (x + y * Complex.I)‖ ^ 2) := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod _ (by
        refine Measurable.aemeasurable ?_
        have h : Continuous fun w ↦ ‖boundaryKernel z w‖ ^ 2 := by fun_prop
        exact (ENNReal.measurable_ofReal.comp h.measurable).comp
          Complex.measurableEquivRealProd.symm.measurable)]
    simp only [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  have hline (x : ℝ) : ∫⁻ y : ℝ, ENNReal.ofReal (‖boundaryKernel z (x + y * Complex.I)‖ ^ 2) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi * c * ‖bfun s z‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-2 * (x + s / 2) ^ 2)) := by
    obtain ⟨hi, he⟩ := integral_norm_sq_boundaryKernel_line z x
    have hint : IntegrableOn (fun s ↦ 2 * Real.pi * c * ‖bfun s z‖ ^ 2 *
        Real.exp (-2 * (x + s / 2) ^ 2)) (Ioi 0) := by
      refine ((integrable_norm_sq_bfun z).const_mul (2 * Real.pi * c)).integrableOn.mono'
        (by
          have := continuous_bfun z
          exact (by fun_prop : Continuous _).aestronglyMeasurable)
        (.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x + s / 2)]))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _), he,
      ← integral_const_mul]
    have h1 (s : ℝ) : 2 * Real.pi * (‖bfun s z‖ ^ 2 * (c * Real.exp (-2 * (x + s / 2) ^ 2))) =
        2 * Real.pi * c * ‖bfun s z‖ ^ 2 * Real.exp (-2 * (x + s / 2) ^ 2) := by ring
    simp only [← hc, h1]
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun s ↦ ENNReal.ofReal_mul (by positivity)
  have hx (s : ℝ) : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-2 * (x + s / 2) ^ 2)) =
      ENNReal.ofReal √(Real.pi / 2) := by
    rw [lintegral_add_right_eq_self fun x ↦ ENNReal.ofReal (Real.exp (-2 * x ^ 2)),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq two_pos)
        (.of_forall fun _ ↦ (Real.exp_pos _).le), integral_gaussian]
  have hmeas : Measurable (Function.uncurry fun x s : ℝ ↦
      ENNReal.ofReal (2 * Real.pi * c * ‖bfun s z‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-2 * (x + s / 2) ^ 2))) := by
    have := (continuous_bfun z).measurable
    fun_prop
  rw [hprod]
  simp only [hline]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hx]
  have h2 (s : ℝ) : ENNReal.ofReal (2 * Real.pi * c * ‖bfun s z‖ ^ 2) =
      ENNReal.ofReal (2 * Real.pi * c) * ENNReal.ofReal (‖bfun s z‖ ^ 2) :=
    ENNReal.ofReal_mul (by positivity)
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_bfun z).integrableOn
      (.of_forall fun _ ↦ sq_nonneg _), integral_norm_sq_bfun,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
      (stdCdf_nonneg _))]
  congr 1
  have h3 : c * √(Real.pi / 2) = 1 / 2 := by
    have h4 : √(2 * Real.pi) = 2 * √(Real.pi / 2) := by
      rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq zero_le_two]
    have h5 : √(Real.pi / 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    rw [hc, h4]
    field_simp
  linear_combination (2 * Real.pi * stdCdf (-(2 * z.re))) * h3

/-- `|𝐅(z, ·)|²` is integrable. -/
private lemma integrable_norm_sq_boundaryKernel (z : ℂ) :
    Integrable (fun w ↦ ‖boundaryKernel z w‖ ^ 2) areaMeasure := by
  have h : Integrable fun w : ℂ ↦ ‖boundaryKernel z w‖ ^ 2 := by
    refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_norm_sq_boundaryKernel]
    exact ENNReal.ofReal_lt_top
  exact h.smul_measure ENNReal.ofReal_ne_top

/-- `∫ |𝐅(z, w)|² dA(w) = Φ(-2 Re z)`. -/
private lemma integral_norm_sq_boundaryKernel (z : ℂ) :
    ∫ w, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure = stdCdf (-(2 * z.re)) := by
  rw [integral_areaMeasure, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (by fun_prop : Continuous _).aestronglyMeasurable, lintegral_norm_sq_boundaryKernel,
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (stdCdf_nonneg _)),
    inv_mul_cancel_left₀ Real.pi_pos.ne']

/-- The integrand of Lemma 8.6 is `|𝐅(√ρ z, √ρ w)|²`. -/
theorem exp_mul_norm_sq_normalCdf {ρ : ℝ} (hρ : 0 ≤ ρ) (z w : ℂ) :
    Real.exp (-(ρ * ‖z - w‖ ^ 2)) * ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 =
      ‖boundaryKernel (√ρ * z) (√ρ * w)‖ ^ 2 := by
  have h1 : -((√ρ : ℂ) * z) - conj ((√ρ : ℂ) * w) = -(√ρ * (z + conj w)) := by
    rw [map_mul, Complex.conj_ofReal]
    ring
  have h2 : ‖(√ρ : ℂ) * z - √ρ * w‖ ^ 2 = ρ * ‖z - w‖ ^ 2 := by
    rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hρ]
  rw [norm_boundaryKernel, h1, h2, mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **Lemma 8.6**. -/
theorem lemma8_6 {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    ρ ^ 2 * ∫ w, Real.exp (-(ρ * ‖z - w‖ ^ 2)) *
      ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure =
        ρ * (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re := by
  have h1 : ∫ w, ‖boundaryKernel (√ρ * z) (√ρ * w)‖ ^ 2 ∂areaMeasure =
      ρ⁻¹ * stdCdf (-(2 * ((√ρ : ℂ) * z).re)) := by
    rw [← integral_norm_sq_boundaryKernel, integral_areaMeasure, integral_areaMeasure]
    have h := Measure.integral_comp_smul (volume : Measure ℂ)
      (fun w ↦ ‖boundaryKernel (√ρ * z) w‖ ^ 2) √ρ
    simp only [Complex.real_smul, Complex.finrank_real_complex, Real.sq_sqrt hρ.le,
      abs_of_pos (inv_pos.2 hρ), smul_eq_mul] at h
    rw [h]
    ring
  simp only [exp_mul_norm_sq_normalCdf hρ.le]
  rw [h1, re_normalCdf, Complex.re_ofReal_mul, sq, mul_assoc,
    mul_inv_cancel_left₀ hρ.ne', mul_assoc]

/-! ### Formulas (8.4) and (8.9) -/

/-- The distribution function is continuous. -/
private lemma continuous_stdCdf : Continuous stdCdf := by
  have h : Continuous fun x : ℝ ↦ (normalCdf x).re := by fun_prop
  simpa only [re_normalCdf] using h

/-- The distribution function is monotone. -/
private lemma monotone_stdCdf : Monotone stdCdf :=
  stdCdf_eq_cdf ▸ ProbabilityTheory.monotone_cdf _

/-- The imaginary axis has measure zero. -/
private lemma volume_re_eq_zero : volume {u : ℂ | u.re = 0} = 0 := by
  refine Measure.addHaar_submodule volume (LinearMap.ker Complex.reLm) fun h ↦ ?_
  have h1 : (1 : ℂ) ∈ LinearMap.ker Complex.reLm := h ▸ Submodule.mem_top
  simp at h1

/-- Almost every point has nonzero real part. -/
private lemma ae_re_ne_zero : ∀ᵐ u : ℂ ∂areaMeasure, u.re ≠ 0 := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_iff]
  simpa using volume_re_eq_zero

/-- The area of a half of the unit disc. -/
private lemma integral_unitBall_indicator_re :
    ∫ u in ball (0 : ℂ) 1, (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) u.re ∂areaMeasure =
      1 / 2 := by
  set h : ℂ → ℝ := fun u ↦ (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) u.re with hh
  have := isFiniteMeasure_restrict_ball 0 1
  have hm : Measurable h := (measurable_const.indicator measurableSet_Iio).comp
    Complex.measurable_re
  have hi (g : ℂ → ℂ) (hg : Measurable g) :
      Integrable (fun u ↦ h (g u)) (areaMeasure.restrict (ball 0 1)) := by
    refine Integrable.of_bound (hm.comp hg).aestronglyMeasurable 1 (.of_forall fun u ↦ ?_)
    exact (norm_indicator_le_norm_self _ _).trans_eq norm_one
  have h1 : ∫ u in ball (0 : ℂ) 1, h (-1 * u) ∂areaMeasure = ∫ u in ball 0 1, h u ∂areaMeasure :=
    setIntegral_unitBall_rotate (by simp) h
  have h2 : ∫ u in ball (0 : ℂ) 1, (h u + h (-1 * u)) ∂areaMeasure =
      ∫ _ in ball (0 : ℂ) 1, (1 : ℝ) ∂areaMeasure := by
    refine integral_congr_ae ((ae_restrict_of_ae ae_re_ne_zero).mono fun u hu ↦ ?_)
    rcases lt_or_gt_of_ne hu with hu | hu <;> simp [hh, indicator_apply, hu, hu.not_gt]
  rw [integral_add (hi (fun u ↦ u) measurable_id) (hi (fun u ↦ -1 * u) (measurable_const_mul _)),
    h1, setIntegral_const, areaMeasure_ball 0 zero_le_one] at h2
  simp only [one_pow, smul_eq_mul, mul_one] at h2
  change ∫ u in ball (0 : ℂ) 1, h u ∂areaMeasure = 1 / 2
  linarith

/-- Formula (8.4). -/
theorem formula8_4 {ρ : ℝ} (hρ : 0 < ρ) (L : ℝ) :
    Tendsto (fun R : ℝ ↦ ρ * (∫ z in ball (-L : ℂ) R,
      (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re ∂areaMeasure) / R ^ 2) atTop (𝓝 (ρ / 2)) := by
  have := isFiniteMeasure_restrict_ball 0 1
  have h : Tendsto (fun R : ℝ ↦ ∫ u in ball (0 : ℂ) 1,
      stdCdf (-(2 * √ρ * (-L + R * u.re))) ∂areaMeasure) atTop
      (𝓝 (∫ u in ball (0 : ℂ) 1, (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) u.re ∂areaMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) (.of_forall fun R ↦ ?_)
      (.of_forall fun R ↦ .of_forall fun u ↦ ?_) (integrable_const _)
      ((ae_restrict_of_ae ae_re_ne_zero).mono fun u hu ↦ ?_)
    · exact (continuous_stdCdf.comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (stdCdf_nonneg _)]
      exact (stdCdf_lt_one _).le
    have hr : 0 < 2 * √ρ := mul_pos two_pos (Real.sqrt_pos.2 hρ)
    have he (R : ℝ) : -(2 * √ρ * (-L + R * u.re)) = 2 * √ρ * L + R * (-(2 * √ρ * u.re)) := by
      ring
    simp only [he]
    rcases lt_or_gt_of_ne hu with hu | hu
    · rw [indicator_of_mem (show u.re ∈ Iio (0 : ℝ) from hu)]
      exact tendsto_stdCdf_atTop.comp (tendsto_atTop_add_const_left _ _
        (tendsto_id.atTop_mul_const (neg_pos.2 (mul_neg_of_pos_of_neg hr hu))))
    · rw [indicator_of_notMem (show u.re ∉ Iio (0 : ℝ) from hu.not_gt)]
      exact tendsto_stdCdf_atBot.comp (tendsto_atBot_add_const_left _ _
        (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos (mul_pos hr hu))))
  rw [integral_unitBall_indicator_re] at h
  rw [show ρ / 2 = ρ * (1 / 2) by ring]
  refine (h.const_mul ρ).congr' ((eventually_gt_atTop 0).mono fun R hR ↦ ?_)
  have h1 := setIntegral_ball_comp (-L : ℂ) (R := 1) hR
    fun z ↦ (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re
  rw [mul_one] at h1
  have h2 (u : ℂ) : (-(L : ℂ) + R * u).re = -L + R * u.re := by simp
  dsimp only
  rw [h1]
  simp only [re_normalCdf, h2]
  field_simp

/-- The square of the modulus of `𝐅`. -/
private lemma norm_sq_boundaryKernel (z w : ℂ) : ‖boundaryKernel z w‖ ^ 2 =
    Real.exp (-‖z - w‖ ^ 2) * ‖normalCdf (-z - conj w)‖ ^ 2 := by
  rw [norm_boundaryKernel, mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- The mass of `|𝐅(z, ·)|²` on any set is at most `Φ(-2 Re z)`. -/
private lemma setIntegral_norm_sq_boundaryKernel_le (z : ℂ) (s : Set ℂ) :
    ∫ w in s, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ≤ stdCdf (-(2 * z.re)) :=
  (setIntegral_le_integral (integrable_norm_sq_boundaryKernel z)
    (.of_forall fun _ ↦ sq_nonneg _)).trans_eq (integral_norm_sq_boundaryKernel z)

/-- The mass of `|𝐅(z, ·)|²` on a set is integrable in `z` on a disc. -/
private lemma integrableOn_setIntegral_norm_sq_boundaryKernel (c : ℂ) (R : ℝ) (s : Set ℂ) :
    IntegrableOn (fun z ↦ ∫ w in s, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure) (ball c R)
      areaMeasure := by
  have := isFiniteMeasure_restrict_ball c R
  refine Integrable.of_bound ?_ 1 (.of_forall fun z ↦ ?_)
  · have h : Continuous fun p : ℂ × ℂ ↦ ‖boundaryKernel p.1 p.2‖ ^ 2 := by fun_prop
    exact (h.stronglyMeasurable.integral_prod_right'
      (ν := areaMeasure.restrict s)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (setIntegral_norm_sq_boundaryKernel_le z s).trans (stdCdf_lt_one _).le

/-- `e^{-|v|²}` is integrable. -/
private lemma integrable_exp_neg_norm_sq :
    Integrable (fun v : ℂ ↦ Real.exp (-‖v‖ ^ 2)) areaMeasure := by
  have h : Integrable fun v : ℂ ↦ Real.exp (-1 * ‖v‖ ^ 2) := by
    refine .of_integral_ne_zero ?_
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos]
    positivity
  simp only [neg_one_mul] at h
  exact h.smul_measure ENNReal.ofReal_ne_top

/-- The mass of the Gaussian outside large discs tends to `0`. -/
private lemma tendsto_setIntegral_exp_neg_norm_sq :
    Tendsto (fun A : ℝ ↦ ∫ v in {v : ℂ | A ≤ ‖v‖}, Real.exp (-‖v‖ ^ 2) ∂areaMeasure) atTop
      (𝓝 0) := by
  have hs (A : ℝ) : MeasurableSet {v : ℂ | A ≤ ‖v‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  simp only [← fun A ↦ integral_indicator (μ := areaMeasure)
    (f := fun v : ℂ ↦ Real.exp (-‖v‖ ^ 2)) (hs A)]
  rw [← integral_zero ℂ ℝ (μ := areaMeasure)]
  refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ Real.exp (-‖v‖ ^ 2))
    (.of_forall fun A ↦ (integrable_exp_neg_norm_sq.indicator (hs A)).aestronglyMeasurable)
    (.of_forall fun A ↦ .of_forall fun v ↦ ?_) integrable_exp_neg_norm_sq
    (.of_forall fun v ↦ ?_)
  · exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (Real.exp_pos _).le)
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop ‖v‖).mono fun A hA ↦ ?_)
    exact (indicator_of_notMem (show v ∉ {v : ℂ | A ≤ ‖v‖} from not_le.2 hA) _).symm

/-- The mass of `|𝐅(z, ·)|²` far from `z`, for `Re z` negative. -/
private lemma setIntegral_far_norm_sq_boundaryKernel_le (z : ℂ) (A : ℝ) :
    ∫ w in {w | A ≤ ‖w - z‖}, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ≤
      2 * (∫ v in {v : ℂ | A ≤ ‖v‖}, Real.exp (-‖v‖ ^ 2) ∂areaMeasure) +
        2 * stdCdf (2 * z.re) := by
  set s : Set ℂ := {w | A ≤ ‖w - z‖} with hs
  have hsm : MeasurableSet s :=
    (isClosed_le continuous_const (by fun_prop : Continuous fun w ↦ ‖w - z‖)).measurableSet
  have htm : MeasurableSet {v : ℂ | A ≤ ‖v‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hshift : ∫ w in s, Real.exp (-‖z - w‖ ^ 2) ∂areaMeasure =
      ∫ v in {v : ℂ | A ≤ ‖v‖}, Real.exp (-‖v‖ ^ 2) ∂areaMeasure := by
    rw [← integral_indicator hsm, ← integral_indicator htm, integral_areaMeasure,
      integral_areaMeasure, ← integral_add_left_eq_self _ z]
    refine congrArg _ (integral_congr_ae (.of_forall fun v ↦ ?_))
    simp [hs, indicator_apply]
  have hi1 : Integrable (fun w ↦ Real.exp (-‖z - w‖ ^ 2)) areaMeasure := by
    have h := (integrable_exp_neg_norm_sq.smul_measure (c := ENNReal.ofReal Real.pi)
      ENNReal.ofReal_ne_top)
    have h1 : ENNReal.ofReal Real.pi • areaMeasure = volume := by
      rw [areaMeasure, smul_smul, ← ENNReal.ofReal_mul Real.pi_pos.le,
        mul_inv_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_smul]
    rw [h1] at h
    exact (h.comp_sub_left z).smul_measure ENNReal.ofReal_ne_top
  have hneg : Integrable (fun w ↦ ‖boundaryKernel (-z) (-w)‖ ^ 2) areaMeasure := by
    have h : Integrable fun w ↦ ‖boundaryKernel (-z) w‖ ^ 2 := by
      refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
        lintegral_norm_sq_boundaryKernel]
      exact ENNReal.ofReal_lt_top
    exact h.comp_neg.smul_measure ENNReal.ofReal_ne_top
  have hnegint : ∫ w, ‖boundaryKernel (-z) (-w)‖ ^ 2 ∂areaMeasure = stdCdf (2 * z.re) := by
    rw [integral_areaMeasure, integral_neg_eq_self fun w ↦ ‖boundaryKernel (-z) w‖ ^ 2,
      ← integral_areaMeasure, integral_norm_sq_boundaryKernel, Complex.neg_re, mul_neg, neg_neg]
  have hpt (w : ℂ) : ‖boundaryKernel z w‖ ^ 2 ≤
      2 * Real.exp (-‖z - w‖ ^ 2) + 2 * ‖boundaryKernel (-z) (-w)‖ ^ 2 := by
    have h1 : normalCdf (-z - conj w) = 1 - normalCdf (z + conj w) := by
      rw [← normalCdf_neg, neg_add']
    have h2 : ‖-z - -w‖ = ‖z - w‖ := by rw [← norm_neg]; ring_nf
    have h3 : - -z - conj (-w) = z + conj w := by rw [map_neg, neg_neg, sub_neg_eq_add]
    have h4 : ‖(1 : ℂ) - normalCdf (z + conj w)‖ ^ 2 ≤
        2 + 2 * ‖normalCdf (z + conj w)‖ ^ 2 := by
      have h := norm_sub_le (1 : ℂ) (normalCdf (z + conj w))
      rw [norm_one] at h
      nlinarith [norm_nonneg ((1 : ℂ) - normalCdf (z + conj w)),
        sq_nonneg (1 - ‖normalCdf (z + conj w)‖)]
    rw [norm_sq_boundaryKernel, norm_sq_boundaryKernel, h1, h2, h3]
    exact (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans_eq (by ring)
  refine (setIntegral_mono (integrable_norm_sq_boundaryKernel z).integrableOn
    ((hi1.const_mul 2).add (hneg.const_mul 2)).integrableOn hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi1.const_mul 2).integrableOn (hneg.const_mul 2).integrableOn,
    integral_const_mul, integral_const_mul, hshift, ← hnegint]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hneg (.of_forall fun _ ↦ sq_nonneg _)) zero_le_two)

/-- The mass of `|𝐅(z, ·)|²` far from `z` is small if `|Re z|` is large. -/
private lemma exists_far_norm_sq_boundaryKernel_le {ε : ℝ} (hε : 0 < ε) : ∃ A B : ℝ, 0 ≤ A ∧
    0 ≤ B ∧ ∀ z : ℂ, B ≤ |z.re| →
      ∫ w in {w | A ≤ ‖w - z‖}, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ≤ ε := by
  have h1 : Tendsto (fun B : ℝ ↦ stdCdf (-(2 * B))) atTop (𝓝 0) :=
    tendsto_stdCdf_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  obtain ⟨B, hB, hB0⟩ := ((h1.eventually_le_const (by positivity : 0 < ε / 4)).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨A, hA, hA0⟩ := ((tendsto_setIntegral_exp_neg_norm_sq.eventually_le_const
    (by positivity : 0 < ε / 4)).and (eventually_ge_atTop 0)).exists
  refine ⟨A, B, hA0, hB0, fun z hz ↦ ?_⟩
  rcases le_abs.1 hz with h | h
  · exact (setIntegral_norm_sq_boundaryKernel_le z _).trans
      ((monotone_stdCdf (by linarith)).trans (hB.trans (by linarith)))
  · have h2 : stdCdf (2 * z.re) ≤ ε / 4 := (monotone_stdCdf (by linarith)).trans hB
    exact (setIntegral_far_norm_sq_boundaryKernel_le z A).trans (by linarith)

/-- The area of a rectangle of width `2B` and height `2R` is at most `2BR`. -/
private lemma areaMeasure_strip_le {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    areaMeasure (Complex.measurableEquivRealProd ⁻¹' (Ioo (-B) B ×ˢ Ioo (-R) R)) ≤
      ENNReal.ofReal (2 * B * R) := by
  rw [areaMeasure, smul_apply, smul_eq_mul,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.pi⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos Real.two_le_pi
  have h2 : 0 ≤ (B - -B) * (R - -R) := mul_nonneg (by linarith) (by linarith)
  exact (mul_le_mul_of_nonneg_right h1 h2).trans_eq (by ring)

/-- The estimate behind formula (8.9), for `ρ = 1`. -/
private lemma setIntegral_setIntegral_compl_le {c A B ε R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hε : 0 ≤ ε) (hAR : A ≤ R)
    (h : ∀ z : ℂ, B ≤ |z.re| →
      ∫ w in {w | A ≤ ‖w - z‖}, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ≤ ε) :
    ∫ z in ball (c : ℂ) R, ∫ w in (ball (c : ℂ) R)ᶜ, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure
      ∂areaMeasure ≤ (2 * A + 2 * B) * R + ε * R ^ 2 := by
  have hR : 0 ≤ R := hA.trans hAR
  have := isFiniteMeasure_restrict_ball c R
  set D := ball (c : ℂ) R with hD
  set D' := ball (c : ℂ) (R - A) with hD'
  set T := Complex.measurableEquivRealProd ⁻¹' (Ioo (-B) B ×ˢ Ioo (-R) R) with hT
  have hTm : MeasurableSet T := Complex.measurableEquivRealProd.measurable
    (measurableSet_Ioo.prod measurableSet_Ioo)
  have hi (s : Set ℂ) (hs : MeasurableSet s) :
      Integrable (s.indicator fun _ ↦ (1 : ℝ)) (areaMeasure.restrict D) :=
    (integrable_const _).indicator hs
  have hsum : Integrable (fun z ↦ D'ᶜ.indicator (fun _ ↦ (1 : ℝ)) z +
      T.indicator (fun _ ↦ 1) z + ε) (areaMeasure.restrict D) :=
    ((hi _ measurableSet_ball.compl).add (hi _ hTm)).add (integrable_const _)
  have hpt : ∀ z ∈ D, ∫ w in Dᶜ, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ≤
      D'ᶜ.indicator (fun _ ↦ (1 : ℝ)) z + T.indicator (fun _ ↦ 1) z + ε := by
    intro z hz
    have h1 : ∫ w in Dᶜ, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ≤ 1 :=
      (setIntegral_norm_sq_boundaryKernel_le z _).trans (stdCdf_lt_one _).le
    have h0 (s : Set ℂ) : 0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) z :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    by_cases hz' : z ∈ D'
    swap
    · rw [indicator_of_mem (show z ∈ D'ᶜ from hz')]
      linarith [h0 T]
    by_cases hzB : |z.re| < B
    · have hzT : z ∈ T := by
        have h2 : |z.im| < R := by
          refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hz)
          simpa using Complex.abs_im_le_norm (z - c)
        rw [hT, mem_preimage, Complex.measurableEquivRealProd_apply]
        exact ⟨abs_lt.1 hzB, abs_lt.1 h2⟩
      rw [indicator_of_mem hzT]
      linarith [h0 D'ᶜ]
    · have hsub : Dᶜ ⊆ {w | A ≤ ‖w - z‖} := fun w hw ↦ by
        rw [hD, mem_compl_iff, mem_ball, not_lt] at hw
        rw [hD', mem_ball] at hz'
        rw [mem_ofPred_eq, ← dist_eq_norm]
        linarith [dist_triangle w z c]
      have h2 := setIntegral_mono_set (integrable_norm_sq_boundaryKernel z).integrableOn
        (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ hw ↦ hsub hw)
      linarith [h z (not_lt.1 hzB), h0 D'ᶜ, h0 T]
  refine (setIntegral_mono_on (integrableOn_setIntegral_norm_sq_boundaryKernel _ _ _) hsum
    measurableSet_ball hpt).trans ?_
  have h12 : Integrable (fun z ↦ D'ᶜ.indicator (fun _ ↦ (1 : ℝ)) z + T.indicator (fun _ ↦ 1) z)
      (areaMeasure.restrict D) := (hi _ measurableSet_ball.compl).add (hi _ hTm)
  rw [integral_add h12 (integrable_const _),
    integral_add (hi _ measurableSet_ball.compl) (hi _ hTm), integral_indicator_const _
    measurableSet_ball.compl, integral_indicator_const _ hTm, setIntegral_const,
    areaMeasure_ball _ hR]
  simp only [smul_eq_mul, mul_one]
  have h1 : (areaMeasure.restrict D).real D'ᶜ = R ^ 2 - (R - A) ^ 2 := by
    rw [measureReal_restrict_apply measurableSet_ball.compl, inter_comm, ← sdiff_eq,
      measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball
        (areaMeasure_ball_ne_top _ _), areaMeasure_ball _ hR, areaMeasure_ball _ (sub_nonneg.2 hAR)]
  have h2 : (areaMeasure.restrict D).real T ≤ 2 * B * R := by
    rw [measureReal_restrict_apply hTm]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (measure_mono inter_subset_left).trans (areaMeasure_strip_le hB hR)
  rw [h1]
  nlinarith [sq_nonneg A]

/-- The interaction of a large disc with its complement is `o(R²)`. -/
private lemma tendsto_setIntegral_setIntegral_compl (c : ℝ) :
    Tendsto (fun R : ℝ ↦ (∫ z in ball (c : ℂ) R, ∫ w in (ball (c : ℂ) R)ᶜ,
      ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ∂areaMeasure) / R ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun R ↦ ha.trans_le
    (div_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)),
    fun ε hε ↦ ?_⟩
  obtain ⟨A, B, hA, hB, h⟩ := exists_far_norm_sq_boundaryKernel_le (half_pos hε)
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0,
    eventually_gt_atTop ((2 * A + 2 * B) / (ε / 2))] with R hAR hR0 hR
  rw [div_lt_iff₀ (half_pos hε)] at hR
  rw [div_lt_iff₀ (by positivity)]
  refine (setIntegral_setIntegral_compl_le (c := c) hA hB (half_pos hε).le hAR h).trans_lt ?_
  nlinarith [mul_lt_mul_of_pos_right hR hR0]

/-- Formula (8.9). -/
theorem formula8_9 {ρ : ℝ} (hρ : 0 < ρ) (L : ℝ) :
    Tendsto (fun R : ℝ ↦ (ρ * (∫ z in ball (-L : ℂ) R,
      (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re ∂areaMeasure) -
        ρ ^ 2 * ∫ z in ball (-L : ℂ) R, ∫ w in ball (-L : ℂ) R, Real.exp (-(ρ * ‖z - w‖ ^ 2)) *
          ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure ∂areaMeasure) / R ^ 2)
      atTop (𝓝 0) := by
  have hr : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hsq : √ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have h := ((tendsto_setIntegral_setIntegral_compl (-(√ρ * L))).comp
    (tendsto_id.const_mul_atTop hr)).const_mul ρ
  rw [mul_zero] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun R hR ↦ ?_)
  set D' := ball ((-(√ρ * L) : ℝ) : ℂ) (√ρ * R) with hD'
  have hc : (√ρ : ℂ) * -(L : ℂ) = ((-(√ρ * L) : ℝ) : ℂ) := by
    push_cast
    ring
  have h1 : ρ * ∫ z in ball (-L : ℂ) R, (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re
      ∂areaMeasure = ∫ z in D', stdCdf (-(2 * z.re)) ∂areaMeasure := by
    have h := setIntegral_ball_scale (-L : ℂ) hr hR fun z ↦ stdCdf (-(2 * z.re))
    simp only [Complex.re_ofReal_mul, ← mul_assoc (2 : ℝ), hc, hsq, ← hD'] at h
    simp only [re_normalCdf]
    rw [h, mul_inv_cancel_left₀ hρ.ne']
  have h2 : ρ ^ 2 * ∫ z in ball (-L : ℂ) R, ∫ w in ball (-L : ℂ) R,
      Real.exp (-(ρ * ‖z - w‖ ^ 2)) * ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure
        ∂areaMeasure = ∫ z in D', ∫ w in D', ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure
          ∂areaMeasure := by
    have hin (z : ℂ) := setIntegral_ball_scale (-L : ℂ) hr hR
      fun w ↦ ‖boundaryKernel (√ρ * z) w‖ ^ 2
    have hout := setIntegral_ball_scale (-L : ℂ) hr hR
      fun z ↦ ∫ w in D', ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure
    simp only [hc, hsq, ← hD'] at hin hout
    simp only [exp_mul_norm_sq_normalCdf hρ.le, hin]
    rw [integral_const_mul, hout]
    field_simp
  have h3 : ∫ z in D', stdCdf (-(2 * z.re)) ∂areaMeasure -
      ∫ z in D', ∫ w in D', ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ∂areaMeasure =
      ∫ z in D', ∫ w in D'ᶜ, ‖boundaryKernel z w‖ ^ 2 ∂areaMeasure ∂areaMeasure := by
    have := isFiniteMeasure_restrict_ball ((-(√ρ * L) : ℝ) : ℂ) (√ρ * R)
    have hg : Integrable (fun z : ℂ ↦ stdCdf (-(2 * z.re))) (areaMeasure.restrict D') := by
      refine Integrable.of_bound (continuous_stdCdf.comp (by fun_prop)).aestronglyMeasurable 1
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (stdCdf_nonneg _)]
      exact (stdCdf_lt_one _).le
    rw [← integral_sub hg (integrableOn_setIntegral_norm_sq_boundaryKernel _ _ _)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only
    rw [sub_eq_iff_eq_add', integral_add_compl measurableSet_ball
      (integrable_norm_sq_boundaryKernel z), integral_norm_sq_boundaryKernel]
  simp only [Function.comp_apply, id_eq, ← hD']
  rw [h1, h2, h3, mul_pow, hsq]
  field_simp

end WeightedFekete

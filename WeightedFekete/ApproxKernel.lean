/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Projection
import AnalysisToolkit.Complex.Polar
import AnalysisToolkit.Complex.Wirtinger.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The approximate kernel

Lemma 7.4 with an arbitrary scale `δ` (Appendix of the paper).

## Outline of the proof

Let `χ` be a radial cut-off around `z`, equal to `1` for `|ζ - z| ≤ 5δ/4` and to `0` for
`|ζ - z| ≥ 7δ/5`, and let `k = χ conj 𝐊#ₜ(z, ·)`.

1. For `f ∈ H̃ₜ`, `⟨f, k⟩` is almost `f(z)`: by Taylor's formula `f conj k` is, up to an error, a
   holomorphic function times a radial weight, and the mean value property applies.
2. With `f = 𝐊ₜ(·, w)` this says that `𝐊ₜ(z, w)` is almost `conj (Pₜk)(w)`.
3. By Hörmander's estimate for the projection, `k - Pₜk` is small in `L²`, and by Lemma 2.9 it is
   small at `w`.

## Implementation notes

* In Step 1 the factor `e^ε`, `ε = O(tδ³)`, is replaced by `1` inside the integral, and the error is
  estimated with the Cauchy–Schwarz inequality. NOTEBOOK: the paper takes `1 + O(nδ³)` out of a
  complex integral, which is not allowed.
* NOTEBOOK: in the appendix of the paper there must be no bar inside `ψ` in `k_z#` and `𝐊#`,
  `𝐊#(z, w)` contains the conjugate of `k_z#(w)`, the factor `ρ` is missing in the exponent, and the
  base point is `z` throughout.
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped ComplexConjugate Topology

namespace WeightedFekete

/-- The approximate kernel `𝐊#ₜ(z, w) = t ΔQ(z) exp (t conj ψ(z, w) - t (Q(z) + Q(w))/2)`, where
`ψ(z, w) = Q(z) + ∂Q(z)(w - z) + ½ ∂²Q(z)(w - z)²`. -/
noncomputable def approxKernel (Q : ℂ → WithTop ℝ) (t : ℝ) (z w : ℂ) : ℂ :=
  t * lap Q z * Complex.exp (t * conj ((finitePart Q z : ℂ) + holPart Q z w) -
    t * (finitePart Q z + finitePart Q w) / 2)

variable {Q : ℂ → WithTop ℝ}

/-! ### Gaussian integrals and mean values against radial weights -/

private theorem integral_areaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ z, f z ∂areaMeasure = Real.pi⁻¹ • ∫ z, f z := by
  rw [areaMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

private theorem memLp_areaMeasure {f : ℂ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    MemLp f 2 areaMeasure :=
  (hf.memLp_of_hasCompactSupport hs).smul_measure ENNReal.ofReal_ne_top

private theorem integrable_areaMeasure {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : Integrable f) : Integrable f areaMeasure :=
  hf.smul_measure ENNReal.ofReal_ne_top

private theorem integral_gaussian (z : ℂ) {a : ℝ} (ha : 0 < a) :
    ∫ w, Real.exp (-(a * ‖w - z‖ ^ 2)) ∂areaMeasure = a⁻¹ := by
  rw [integral_areaMeasure, integral_sub_right_eq_self fun w : ℂ ↦ Real.exp (-(a * ‖w‖ ^ 2))]
  simp_rw [← neg_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha, Complex.finrank_real_complex]
  rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, smul_eq_mul]
  field_simp

private theorem integrable_gaussian (z : ℂ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun w ↦ Real.exp (-(a * ‖w - z‖ ^ 2))) areaMeasure :=
  .of_integral_ne_zero (by rw [integral_gaussian z ha]; positivity)

/-- The mean value property of an entire function against a radial weight. -/
private theorem integral_mul_radial {u : ℂ → ℂ} (hu : Differentiable ℂ u) (z : ℂ) {w : ℝ → ℝ}
    (hw : Continuous w) {R : ℝ} (hR : ∀ s, R < |s| → w s = 0) :
    ∫ x, u x * (w ‖x - z‖ : ℂ) = u z * ∫ x, (w ‖x - z‖ : ℂ) := by
  have hsupp : HasCompactSupport fun x : ℂ ↦ (w ‖x - z‖ : ℂ) := by
    refine HasCompactSupport.intro (isCompact_closedBall z R) fun x hx ↦ ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    rw [hR _ (by rwa [abs_norm]), Complex.ofReal_zero]
  have hc : Continuous fun x : ℂ ↦ (w ‖x - z‖ : ℂ) := by fun_prop
  have h1 : Integrable fun x : ℂ ↦ (w ‖x - z‖ : ℂ) := hc.integrable_of_hasCompactSupport hsupp
  have h2 : Integrable fun x : ℂ ↦ u x * (w ‖x - z‖ : ℂ) :=
    (hu.continuous.mul hc).integrable_of_hasCompactSupport hsupp.mul_left
  rw [integral_eq_integral_circleAverage z h2, integral_eq_integral_circleAverage z h1,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hsphere : ∀ x ∈ sphere z |s|, ‖x - z‖ = |s| := fun x hx ↦ by
    rwa [mem_sphere, dist_eq_norm] at hx
  have e1 : Real.circleAverage (fun x ↦ u x * (w ‖x - z‖ : ℂ)) z s = (w |s| : ℂ) * u z := by
    rw [Real.circleAverage_congr_sphere (f₂ := fun x ↦ (w |s| : ℂ) • u x) fun x hx ↦ by
      simp only [hsphere x hx, smul_eq_mul, mul_comm], Real.circleAverage_fun_smul,
      DiffContOnCl.circleAverage hu.diffContOnCl, smul_eq_mul]
  have e2 : Real.circleAverage (fun x ↦ (w ‖x - z‖ : ℂ)) z s = (w |s| : ℂ) := by
    rw [Real.circleAverage_congr_sphere (f₂ := fun _ ↦ (w |s| : ℂ)) fun x hx ↦ by
      simp only [hsphere x hx], Real.circleAverage_const]
  simp only [e1, e2, Complex.real_smul]
  ring

/-! ### The radial cut-off -/

/-- The profile of the cut-off: `1` for `s ≤ 5δ/4` and `0` for `s ≥ 7δ/5`. -/
private noncomputable def cutProfile (δ s : ℝ) : ℝ :=
  Real.smoothTransition ((49 / 25 - s ^ 2 / δ ^ 2) / (49 / 25 - 25 / 16))

private theorem cutProfile_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (h : s ≤ 5 / 4 * δ) :
    cutProfile δ s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : s ^ 2 / δ ^ 2 ≤ 25 / 16 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [le_div_iff₀ (by norm_num)]; linarith

private theorem cutProfile_of_ge {δ s : ℝ} (hδ : 0 < δ) (h : 7 / 5 * δ ≤ s) :
    cutProfile δ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 49 / 25 ≤ s ^ 2 / δ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

private theorem exists_abs_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have h1 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hz : ∀ x ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition x = 0 := fun x hx ↦ by
    rcases not_and_or.1 hx with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h1.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1)
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM x hx).trans (le_max_left _ _)
  · simp [hz x hx]

private theorem contDiff_cutoff (z : ℂ) (δ : ℝ) :
    ContDiff ℝ 1 fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ) := by
  refine Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp ?_)
  exact (contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)).div_const _

/-- `|∂̄χ| ≤ M / δ`, and `∂̄χ` lives on the annulus `5δ/4 ≤ |x - z| ≤ 7δ/5`. -/
private theorem exists_norm_dbar_cutoff_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : ℂ) (δ : ℝ), 0 < δ → ∀ x,
    ‖dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x‖ ≤ M / δ ∧
      (dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x ≠ 0 →
        5 / 4 * δ ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 7 / 5 * δ) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨4 * M, by positivity, fun z δ hδ x ↦ ?_⟩
  have hann : dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x ≠ 0 →
      5 / 4 * δ ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 7 / 5 * δ := by
    refine fun h ↦ ⟨not_lt.1 fun hlt ↦ h ?_, not_lt.1 fun hlt ↦ h ?_⟩
    · have : (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) =ᶠ[𝓝 x] fun _ ↦ 1 := by
        have ho : IsOpen {y : ℂ | ‖y - z‖ < 5 / 4 * δ} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds hlt] with y hy
        rw [cutProfile_of_le hδ (norm_nonneg _) (le_of_lt hy), Complex.ofReal_one]
      rw [dbar_congr this, dbar_const]
    · have : (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        have ho : IsOpen {y : ℂ | 7 / 5 * δ < ‖y - z‖} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [ho.mem_nhds hlt] with y hy
        rw [cutProfile_of_ge hδ (le_of_lt hy), Complex.ofReal_zero]
      rw [dbar_congr this, dbar_const]
  refine ⟨?_, hann⟩
  by_cases h0 : dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x = 0
  · rw [h0, norm_zero]; positivity
  set G : ℝ → ℝ := fun s ↦ Real.smoothTransition ((49 / 25 - s / δ ^ 2) / (49 / 25 - 25 / 16))
  have hd : HasDerivAt G (deriv Real.smoothTransition
      ((49 / 25 - ‖x - z‖ ^ 2 / δ ^ 2) / (49 / 25 - 25 / 16)) *
        (-(1 / δ ^ 2) / (49 / 25 - 25 / 16))) (‖x - z‖ ^ 2) := by
    have h1 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    exact ((h1.differentiable one_ne_zero _).hasDerivAt).comp _
      ((((hasDerivAt_id _).div_const (δ ^ 2)).const_sub _).div_const _)
  have he : dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x =
      ((deriv G (‖x - z‖ ^ 2) : ℝ) : ℂ) * (x - z) := by
    rw [← dbar_cplx_comp_norm_sq (w := x - z) hd.differentiableAt]
    exact dbar_comp_sub (cplx fun u ↦ G (‖u‖ ^ 2)) z x
  rw [he, norm_mul, Complex.norm_real, hd.deriv, Real.norm_eq_abs, abs_mul]
  have hc : |-(1 / δ ^ 2) / (49 / 25 - 25 / 16)| = 400 / 159 / δ ^ 2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / δ ^ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 25 - 25 / 16)]
    ring
  rw [hc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hM _) (by positivity)) (hann h0).2
    (norm_nonneg _) (by positivity)).trans ?_
  rw [show M * (400 / 159 / δ ^ 2) * (7 / 5 * δ) = (560 / 159 * M) / δ by field_simp; ring]
  gcongr
  linarith

/-! ### The approximate kernel -/

private theorem differentiable_holPart (Q : ℂ → WithTop ℝ) (z : ℂ) :
    Differentiable ℂ (holPart Q z) := by
  unfold holPart; fun_prop

/-- The conjugate of the approximate kernel is holomorphic times `e^{-tQ(w)/2}`. -/
private theorem conj_approxKernel (Q : ℂ → WithTop ℝ) (t : ℝ) (z w : ℂ) :
    conj (approxKernel Q t z w) = t * lap Q z *
      Complex.exp (t * finitePart Q z / 2 + t * holPart Q z w) *
        (Real.exp (-(t / 2 * finitePart Q w)) : ℂ) := by
  rw [approxKernel, Complex.ofReal_exp]
  simp only [map_mul, map_sub, map_div₀, map_add, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_conj, map_ofNat]
  rw [mul_assoc (_ * _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem expWeight_of_ne_top {w : ℂ} (hw : Q w ≠ ⊤) (s : ℝ) :
    expWeight Q s w = Real.exp (-(s * finitePart Q w)) := ite_eq_right hw

private theorem mem_weightedPoly_iff {t : ℝ} {f : ℂ → ℂ} :
    f ∈ weightedPoly Q t ↔ ∃ p ∈ Polynomial.degreeLT ℂ ⌈t⌉₊,
      (fun w ↦ p.eval w * (expWeight Q (t / 2) w : ℂ)) = f :=
  Submodule.mem_map

/-- Cauchy–Schwarz against a Gaussian. -/
private theorem integral_norm_mul_gaussian_le {f : ℂ → ℂ} (hf : MemLp f 2 areaMeasure) (z : ℂ)
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun x ↦ ‖f x‖ * Real.exp (-(T * ‖x - z‖ ^ 2 / 2))) areaMeasure ∧
      ∫ x, ‖f x‖ * Real.exp (-(T * ‖x - z‖ ^ 2 / 2)) ∂areaMeasure ≤
        √(∫ x, ‖f x‖ ^ 2 ∂areaMeasure) * √T⁻¹ := by
  set g : ℂ → ℝ := fun x ↦ Real.exp (-(T * ‖x - z‖ ^ 2 / 2)) with hg
  have hg2 : (fun x ↦ g x ^ 2) = fun x ↦ Real.exp (-(T * ‖x - z‖ ^ 2)) := by
    funext x
    rw [hg, ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  have hgm : MemLp g 2 areaMeasure := by
    refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2 ?_
    rw [hg2]; exact integrable_gaussian z hT
  refine ⟨hf.norm.integrable_mul hgm, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := areaMeasure) Real.HolderConjugate.two_two
    (f := fun x ↦ ‖f x‖) (g := g) (.of_forall fun x ↦ norm_nonneg _)
    (.of_forall fun x ↦ (Real.exp_pos _).le) (by simpa using hf.norm) (by simpa using hgm)
  simp only [Real.rpow_two] at h
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hg2, integral_gaussian z hT] at h

/-- The Gaussian cut off at radius `5δ/4` has almost mass one. -/
private theorem exists_integral_cutoff_gaussian (z : ℂ) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * Real.exp (-(T * (5 / 4 * δ) ^ 2 / 2)) ∧
      T * ∫ x, cutProfile δ ‖x - z‖ * Real.exp (-(T * ‖x - z‖ ^ 2)) ∂areaMeasure = 1 - θ := by
  set e : ℂ → ℝ := fun x ↦ Real.exp (-(T * ‖x - z‖ ^ 2))
  set χ : ℂ → ℝ := fun x ↦ cutProfile δ ‖x - z‖ with hχ
  have h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hei : Integrable e areaMeasure := integrable_gaussian z hT
  have hχc : Continuous χ :=
    Complex.continuous_re.comp (contDiff_cutoff z δ).continuous
  have hχe : Integrable (fun x ↦ χ x * e x) areaMeasure :=
    hei.bdd_mul (c := 1) hχc.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
  have hsub : Integrable (fun x ↦ (1 - χ x) * e x) areaMeasure := by
    simp_rw [sub_mul, one_mul]; exact hei.sub hχe
  refine ⟨T * ∫ x, (1 - χ x) * e x ∂areaMeasure, ?_, ?_, ?_⟩
  · exact mul_nonneg hT.le (integral_nonneg fun x ↦
      mul_nonneg (sub_nonneg.2 (h01 x).2) (Real.exp_pos _).le)
  · have hT2 : 0 < T / 2 := half_pos hT
    have hle : ∀ x, (1 - χ x) * e x ≤
        Real.exp (-(T * (5 / 4 * δ) ^ 2 / 2)) * Real.exp (-(T / 2 * ‖x - z‖ ^ 2)) := by
      intro x
      by_cases hx : ‖x - z‖ ≤ 5 / 4 * δ
      · rw [hχ]
        simp only [cutProfile_of_le hδ (norm_nonneg _) hx, sub_self, zero_mul]
        positivity
      · have h2 : (5 / 4 * δ) ^ 2 ≤ ‖x - z‖ ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) (not_le.1 hx).le 2
        refine (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [(h01 x).1])).trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith
    have h := integral_mono hsub ((integrable_gaussian z hT2).const_mul _) hle
    rw [integral_const_mul, integral_gaussian z hT2] at h
    refine (mul_le_mul_of_nonneg_left h hT.le).trans (le_of_eq ?_)
    field_simp
  · simp_rw [sub_mul, one_mul]
    rw [integral_sub hei hχe, integral_gaussian z hT, mul_sub, mul_inv_cancel₀ hT.ne']
    ring

/-! ### Step 1: testing against the cut-off of the approximate kernel -/

/-- The error in Taylor's formula of order two for `Q` at `z`. -/
private noncomputable def taylorRem (Q : ℂ → WithTop ℝ) (z x : ℂ) : ℝ :=
  finitePart Q x - finitePart Q z - 2 * (holPart Q z x).re - lap Q z * ‖x - z‖ ^ 2

private theorem abs_mul_taylorRem_le {t K δ : ℝ} {z x : ℂ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (hx : ‖x - z‖ ≤ 7 / 5 * δ) (hR : |taylorRem Q z x| ≤ K * ‖x - z‖ ^ 3) :
    |t * taylorRem Q z x| ≤ 3 * K * (t * δ ^ 3) := by
  have h1 : ‖x - z‖ ^ 3 ≤ 3 * δ ^ 3 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 3).trans ?_
    nlinarith [pow_nonneg hδ 3]
  rw [abs_mul, abs_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left h1 hK)) ht).trans_eq
    (by ring)

/-- The main term of `f conj k`, for `f = p e^{-tQ/2}` and `k = χ conj 𝐊#(z, ·)`: the exponential
of the Taylor remainder is replaced by `1`. -/
private noncomputable def mainTerm (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) (δ : ℝ)
    (p : Polynomial ℂ) (x : ℂ) : ℂ :=
  ((t * lap Q z : ℝ) : ℂ) * Complex.exp (-(t * finitePart Q z / 2)) *
    (p.eval x * Complex.exp (-(t * holPart Q z x)) *
      ((cutProfile δ ‖x - z‖ * Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2)) : ℝ) : ℂ))

private theorem mul_conj_eq_mainTerm {t δ : ℝ} {z x : ℂ} (hx : Q x ≠ ⊤) (p : Polynomial ℂ) :
    p.eval x * (expWeight Q (t / 2) x : ℂ) * conj (cutProfile δ ‖x - z‖ * (t * lap Q z *
        Complex.exp (t * finitePart Q z / 2 + t * holPart Q z x)) *
          (expWeight Q (t / 2) x : ℂ)) =
      mainTerm Q t z δ p x * Complex.exp (-(t * taylorRem Q z x : ℝ)) := by
  have hsum : holPart Q z x + conj (holPart Q z x) = 2 * ((holPart Q z x).re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have hexp : (Real.exp (-(t / 2 * finitePart Q x)) : ℂ) *
      Complex.exp (t * finitePart Q z / 2 + t * conj (holPart Q z x)) *
      (Real.exp (-(t / 2 * finitePart Q x)) : ℂ) =
      Complex.exp (-(t * finitePart Q z / 2)) * Complex.exp (-(t * holPart Q z x)) *
      (Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2)) : ℂ) *
        Complex.exp (-(t * taylorRem Q z x : ℝ)) := by
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [taylorRem]
    push_cast
    linear_combination (t : ℂ) * hsum
  rw [expWeight_of_ne_top hx, mainTerm]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_add, map_div₀, map_ofNat]
  push_cast at hexp ⊢
  linear_combination (p.eval x * (cutProfile δ ‖x - z‖ : ℂ) * ((t : ℂ) * lap Q z)) * hexp

private theorem norm_mainTerm_le {t δ : ℝ} {z x : ℂ} (hx : Q x ≠ ⊤) (hT : 0 ≤ t * lap Q z)
    (p : Polynomial ℂ) :
    ‖mainTerm Q t z δ p x‖ ≤ t * lap Q z * (‖p.eval x * (expWeight Q (t / 2) x : ℂ)‖ *
      Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2 / 2))) * Real.exp (t * taylorRem Q z x / 2) := by
  have hw1 : 0 ≤ cutProfile δ ‖x - z‖ := Real.smoothTransition.nonneg _
  have hw2 : cutProfile δ ‖x - z‖ ≤ 1 := Real.smoothTransition.le_one _
  have heq : ‖mainTerm Q t z δ p x‖ = cutProfile δ ‖x - z‖ * (t * lap Q z *
      (‖p.eval x * (expWeight Q (t / 2) x : ℂ)‖ *
        Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2 / 2))) * Real.exp (t * taylorRem Q z x / 2)) := by
    have hexp : Real.exp (-(t * finitePart Q z / 2)) * Real.exp (-(t * (holPart Q z x).re)) *
        Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2)) = Real.exp (-(t / 2 * finitePart Q x)) *
          Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2 / 2)) * Real.exp (t * taylorRem Q z x / 2) := by
      simp only [← Real.exp_add]
      congr 1
      rw [taylorRem]; ring
    have hn1 : ‖Complex.exp (-(t * finitePart Q z / 2))‖ =
        Real.exp (-(t * finitePart Q z / 2)) := by
      rw [Complex.norm_exp]; congr 1; simp
    have hn2 : ‖Complex.exp (-(t * holPart Q z x))‖ =
        Real.exp (-(t * (holPart Q z x).re)) := by
      rw [Complex.norm_exp]; simp
    rw [mainTerm]
    simp only [norm_mul _ (_ : ℂ), Complex.norm_real, Real.norm_of_nonneg hT,
      Real.norm_of_nonneg (mul_nonneg hw1 (Real.exp_pos _).le), hn1, hn2,
      Real.norm_of_nonneg (Real.exp_pos (-(t / 2 * finitePart Q x))).le,
      expWeight_of_ne_top hx]
    linear_combination (t * lap Q z * ‖p.eval x‖ * cutProfile δ ‖x - z‖) * hexp
  rw [heq]
  exact mul_le_of_le_one_left (by positivity) hw2

private theorem norm_cexp_neg_sub_one_le (x : ℝ) :
    ‖Complex.exp (-(x : ℂ)) - 1‖ ≤ |x| * Real.exp |x| := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(x : ℂ)) 1
  simpa using this

/-- The pointwise bound of the error `f conj k - main`. -/
private theorem norm_sub_mainTerm_le {t K δ : ℝ} {z x : ℂ} (ht : 0 < t) (hK : 0 ≤ K)
    (hδ : 0 < δ) (h3 : t * δ ^ 3 ≤ 1) (hΔ : 0 < lap Q z) (hx : ‖x - z‖ ≤ 7 / 5 * δ)
    (hQx : Q x ≠ ⊤) (hR : |taylorRem Q z x| ≤ K * ‖x - z‖ ^ 3) (p : Polynomial ℂ) :
    ‖mainTerm Q t z δ p x * Complex.exp (-(t * taylorRem Q z x : ℝ)) - mainTerm Q t z δ p x‖ ≤
      t * lap Q z * (3 * K * Real.exp (9 / 2 * K)) * (t * δ ^ 3) *
        (‖p.eval x * (expWeight Q (t / 2) x : ℂ)‖ *
          Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2 / 2))) := by
  have hT0 : 0 < t * lap Q z := mul_pos ht hΔ
  have hte := abs_mul_taylorRem_le ht.le hK hδ.le hx hR
  have hte' : |t * taylorRem Q z x| ≤ 3 * K :=
    hte.trans (mul_le_of_le_one_right (by positivity) h3)
  have hexp1 : ‖Complex.exp (-(t * taylorRem Q z x : ℝ)) - 1‖ ≤
      3 * K * (t * δ ^ 3) * Real.exp (3 * K) :=
    (norm_cexp_neg_sub_one_le _).trans (mul_le_mul hte (Real.exp_le_exp.2 hte')
      (Real.exp_pos _).le (by positivity))
  have hexp2 : Real.exp (t * taylorRem Q z x / 2) ≤ Real.exp (3 / 2 * K) :=
    Real.exp_le_exp.2 (by linarith [le_abs_self (t * taylorRem Q z x)])
  rw [← mul_sub_one, norm_mul]
  refine (mul_le_mul ((norm_mainTerm_le hQx hT0.le p).trans
    (mul_le_mul_of_nonneg_left hexp2 (by positivity))) hexp1 (norm_nonneg _)
      (by positivity)).trans_eq ?_
  have h92 : Real.exp (9 / 2 * K) = Real.exp (3 / 2 * K) * Real.exp (3 * K) := by
    rw [← Real.exp_add]; ring_nf
  rw [h92]
  ring

/-- The main term has almost the integral `f(z)`, by the mean value property. -/
private theorem exists_integral_mainTerm {t δ : ℝ} {z : ℂ} (ht : 0 < t) (hδ : 0 < δ)
    (hz : Q z ≠ ⊤) (hΔ : 0 < lap Q z) (p : Polynomial ℂ) :
    Integrable (mainTerm Q t z δ p) areaMeasure ∧ ∃ θ : ℝ, 0 ≤ θ ∧
      θ ≤ 2 * Real.exp (-(t * lap Q z * (5 / 4 * δ) ^ 2 / 2)) ∧
      ∫ x, mainTerm Q t z δ p x ∂areaMeasure =
        p.eval z * (expWeight Q (t / 2) z : ℂ) * (1 - θ : ℝ) := by
  have hT0 : 0 < t * lap Q z := mul_pos ht hΔ
  set u : ℂ → ℂ := fun x ↦ p.eval x * Complex.exp (-(t * holPart Q z x)) with hu
  have hud : Differentiable ℂ u :=
    p.differentiable.mul ((differentiable_holPart Q z).const_mul (t : ℂ)).neg.cexp
  set w : ℝ → ℝ := fun s ↦ cutProfile δ s * Real.exp (-(t * lap Q z * s ^ 2)) with hw
  have hwc : Continuous w := by
    refine Continuous.mul ?_ (by fun_prop)
    exact Real.smoothTransition.continuous.comp (by fun_prop)
  have hw0 : ∀ s, 7 / 5 * δ < |s| → w s = 0 := fun s hs ↦ by
    have : cutProfile δ s = cutProfile δ |s| := by simp only [cutProfile, sq_abs]
    simp [hw, this, cutProfile_of_ge hδ hs.le]
  have hmain : mainTerm Q t z δ p = fun x ↦
      (((t * lap Q z : ℝ) : ℂ) * Complex.exp (-(t * finitePart Q z / 2))) *
        (u x * (w ‖x - z‖ : ℂ)) := rfl
  have hint : Integrable (mainTerm Q t z δ p) areaMeasure := by
    rw [hmain]
    refine integrable_areaMeasure (Integrable.const_mul ?_ _)
    refine (hud.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall z (7 / 5 * δ)) fun x hx ↦ ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    change u x * (w ‖x - z‖ : ℂ) = 0
    rw [hw0 _ (by rwa [abs_norm]), Complex.ofReal_zero, mul_zero]
  obtain ⟨θ, hθ0, hθ, hmass⟩ := exists_integral_cutoff_gaussian z hδ hT0
  refine ⟨hint, θ, hθ0, hθ, ?_⟩
  have hfz : p.eval z * (expWeight Q (t / 2) z : ℂ) =
      p.eval z * Complex.exp (-(t * finitePart Q z / 2)) := by
    rw [expWeight_of_ne_top hz]; push_cast; ring_nf
  have huz : u z = p.eval z := by simp [hu, holPart]
  rw [← hmass, hfz, hmain, integral_const_mul,
    integral_areaMeasure (fun x ↦ u x * (w ‖x - z‖ : ℂ)), integral_mul_radial hud z hwc hw0,
    integral_areaMeasure (fun x ↦ cutProfile δ ‖x - z‖ * Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2))),
    integral_complex_ofReal, huz]
  simp only [hw, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- **Step 1** of Lemma 7.4: `⟨f, χ conj 𝐊#(z, ·)⟩` is almost `f(z)`. -/
private theorem norm_sub_ip_le {t K δ : ℝ} {z : ℂ} (ht : 0 < t) (hK : 0 ≤ K) (hδ : 0 < δ)
    (h3 : t * δ ^ 3 ≤ 1) (hz : Q z ≠ ⊤) (hΔ : 0 < lap Q z)
    (hT : ∀ x, ‖x - z‖ ≤ 7 / 5 * δ → Q x ≠ ⊤ ∧ |taylorRem Q z x| ≤ K * ‖x - z‖ ^ 3)
    {f k : ℂ → ℂ} (hf : f ∈ weightedPoly Q t) (hfm : MemLp f 2 areaMeasure)
    (hkm : MemLp k 2 areaMeasure)
    (hk : ∀ x, k x = cutProfile δ ‖x - z‖ * (t * lap Q z *
      Complex.exp (t * finitePart Q z / 2 + t * holPart Q z x)) * (expWeight Q (t / 2) x : ℂ)) :
    ‖f z - ip areaMeasure f k‖ ≤
      ‖f z‖ * (2 * Real.exp (-(t * lap Q z * (5 / 4 * δ) ^ 2 / 2))) +
        3 * K * Real.exp (9 / 2 * K) * √(t * lap Q z) * (t * δ ^ 3) *
          √(∫ x, ‖f x‖ ^ 2 ∂areaMeasure) := by
  obtain ⟨p, -, rfl⟩ := mem_weightedPoly_iff.1 hf
  have hT0 : 0 < t * lap Q z := mul_pos ht hΔ
  obtain ⟨hmaini, θ, hθ0, hθ, hmainv⟩ := exists_integral_mainTerm ht hδ hz hΔ p
  set M₁ : ℝ := 3 * K * Real.exp (9 / 2 * K)
  have herr : ∀ x, ‖p.eval x * (expWeight Q (t / 2) x : ℂ) * conj (k x) -
      mainTerm Q t z δ p x‖ ≤ t * lap Q z * M₁ * (t * δ ^ 3) *
        (‖p.eval x * (expWeight Q (t / 2) x : ℂ)‖ *
          Real.exp (-(t * lap Q z * ‖x - z‖ ^ 2 / 2))) := by
    intro x
    by_cases hx : ‖x - z‖ ≤ 7 / 5 * δ
    · obtain ⟨hQx, hR⟩ := hT x hx
      rw [hk, mul_conj_eq_mainTerm hQx]
      exact norm_sub_mainTerm_le ht hK hδ h3 hΔ hx hQx hR p
    · have h0 : cutProfile δ ‖x - z‖ = 0 := cutProfile_of_ge hδ (not_le.1 hx).le
      have h1 : k x = 0 := by rw [hk, h0]; simp
      have h2 : mainTerm Q t z δ p x = 0 := by simp [mainTerm, h0]
      rw [h1, h2, map_zero, mul_zero, sub_zero, norm_zero]
      positivity
  obtain ⟨hgi, hCS⟩ := integral_norm_mul_gaussian_le hfm z hT0
  have hfk : Integrable (fun x ↦ p.eval x * (expWeight Q (t / 2) x : ℂ) * conj (k x))
      areaMeasure := hfm.integrable_mul hkm.star
  have herrint : ‖ip areaMeasure (fun x ↦ p.eval x * (expWeight Q (t / 2) x : ℂ)) k -
      ∫ x, mainTerm Q t z δ p x ∂areaMeasure‖ ≤ M₁ * √(t * lap Q z) * (t * δ ^ 3) *
        √(∫ x, ‖p.eval x * (expWeight Q (t / 2) x : ℂ)‖ ^ 2 ∂areaMeasure) := by
    rw [ip, ← integral_sub hfk hmaini]
    refine (norm_integral_le_of_norm_le (hgi.const_mul _) (.of_forall herr)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hCS (by positivity)).trans_eq ?_
    have hsq : t * lap Q z * √(t * lap Q z)⁻¹ = √(t * lap Q z) := by
      rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
    linear_combination (M₁ * (t * δ ^ 3) *
      √(∫ x, ‖p.eval x * (expWeight Q (t / 2) x : ℂ)‖ ^ 2 ∂areaMeasure)) * hsq
  set I := ip areaMeasure (fun x ↦ p.eval x * (expWeight Q (t / 2) x : ℂ)) k
  set F : ℂ := p.eval z * (expWeight Q (t / 2) z : ℂ)
  have hsplit : F - I = F * (θ : ℂ) - (I - ∫ x, mainTerm Q t z δ p x ∂areaMeasure) := by
    rw [hmainv]; push_cast; ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ herrint)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ0]
  exact mul_le_mul_of_nonneg_left hθ (norm_nonneg _)

/-! ### The cut-off of the approximate kernel -/

/-- The smooth factor `g` of `χ conj 𝐊#(z, ·) = g e^{-tQ/2}`. -/
private noncomputable def cutHol (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) (δ : ℝ) (x : ℂ) : ℂ :=
  cutProfile δ ‖x - z‖ * (t * lap Q z *
    Complex.exp (t * finitePart Q z / 2 + t * holPart Q z x))

private theorem differentiable_cutHol_factor (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) :
    Differentiable ℂ fun x ↦ (t * lap Q z : ℂ) *
      Complex.exp (t * finitePart Q z / 2 + t * holPart Q z x) :=
  (((differentiable_holPart Q z).const_mul (t : ℂ)).const_add _).cexp.const_mul _

private theorem contDiff_cutHol (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) (δ : ℝ) :
    ContDiff ℝ 1 (cutHol Q t z δ) :=
  (contDiff_cutoff z δ).mul
    (((differentiable_cutHol_factor Q t z).contDiff (n := 1)).restrict_scalars ℝ)

private theorem cutHol_eq_zero {t δ : ℝ} {z x : ℂ} (hδ : 0 < δ) (hx : 7 / 5 * δ < ‖x - z‖) :
    cutHol Q t z δ x = 0 := by
  simp [cutHol, cutProfile_of_ge hδ hx.le]

private theorem tsupport_cutHol_subset {t δ : ℝ} {z : ℂ} (hδ : 0 < δ) :
    tsupport (cutHol Q t z δ) ⊆ closedBall z (7 / 5 * δ) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  exact not_lt.1 fun h ↦ hx (cutHol_eq_zero hδ h)

/-- `χ conj 𝐊#(z, ·)` is square integrable. -/
private theorem memLp_cutHol_mul_expWeight {t δ : ℝ} {z : ℂ} (hδ : 0 < δ) {U : Set ℂ}
    (hU : IsOpen U) (hcont : ContinuousOn (finitePart Q) U) (htop : ∀ x ∈ U, Q x ≠ ⊤)
    (hsub : ∀ x, ‖x - z‖ < 2 * δ → x ∈ U) :
    MemLp (fun x ↦ cutHol Q t z δ x * (expWeight Q (t / 2) x : ℂ)) 2 areaMeasure := by
  refine memLp_areaMeasure (continuous_iff_continuousAt.2 fun x ↦ ?_)
    (HasCompactSupport.intro (isCompact_closedBall z (7 / 5 * δ)) fun x hx ↦ ?_)
  swap
  · rw [mem_closedBall, dist_eq_norm, not_le] at hx
    simp [cutHol_eq_zero hδ hx]
  by_cases hx : ‖x - z‖ < 2 * δ
  · have hxU : x ∈ U := hsub x hx
    have heq : (fun y ↦ (expWeight Q (t / 2) y : ℂ)) =ᶠ[𝓝 x]
        fun y ↦ (Real.exp (-(t / 2 * finitePart Q y)) : ℂ) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      rw [expWeight_of_ne_top (htop y hy)]
    refine (contDiff_cutHol Q t z δ).continuous.continuousAt.mul
      (ContinuousAt.congr ?_ heq.symm)
    exact Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (hcont.continuousAt (hU.mem_nhds hxU))).neg)
  · have ho : IsOpen {y : ℂ | 7 / 5 * δ < ‖y - z‖} := isOpen_lt continuous_const (by fun_prop)
    have heq : (fun x ↦ cutHol Q t z δ x * (expWeight Q (t / 2) x : ℂ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [ho.mem_nhds (show 7 / 5 * δ < ‖x - z‖ by linarith [not_lt.1 hx])] with y hy
      simp [cutHol_eq_zero hδ hy]
    exact continuousAt_const.congr heq.symm

/-! ### Step 3: the projection estimate for the cut-off of the approximate kernel -/

/-- The pointwise bound of `|∂̄g|² e^{-tQ}` for `g e^{-tQ/2} = χ conj 𝐊#(z, ·)`. -/
private theorem norm_dbar_sq_mul_expWeight_le {t K c₀ δ M : ℝ} {z : ℂ} (ht : 0 < t)
    (hK : 0 ≤ K) (hδ : 0 < δ) (h3 : t * δ ^ 3 ≤ 1) (hΔ : 0 < lap Q z) (hΔ0 : c₀ ≤ lap Q z)
    (hT : ∀ x, ‖x - z‖ ≤ 7 / 5 * δ → Q x ≠ ⊤ ∧ |taylorRem Q z x| ≤ K * ‖x - z‖ ^ 3)
    (hχ : ∀ x, ‖dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x‖ ≤ M / δ ∧
      (dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x ≠ 0 →
        5 / 4 * δ ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 7 / 5 * δ)) (x : ℂ) :
    ‖dbar (cutHol Q t z δ) x‖ ^ 2 * expWeight Q t x ≤
      (M / δ) ^ 2 * (t * lap Q z) ^ 2 * Real.exp (3 * K) * Real.exp (-(c₀ * t * δ ^ 2 / 2)) *
        Real.exp (-(t * lap Q z / 2 * ‖x - z‖ ^ 2)) := by
  set T : ℝ := t * lap Q z with hTdef
  have hT0 : 0 < T := mul_pos ht hΔ
  set B : ℝ := (M / δ) ^ 2 * T ^ 2 * Real.exp (3 * K) * Real.exp (-(c₀ * t * δ ^ 2 / 2))
    with hB
  unfold cutHol
  have hh : DifferentiableAt ℂ (fun x ↦ (t * lap Q z : ℂ) *
      Complex.exp (t * finitePart Q z / 2 + t * holPart Q z x)) x :=
    ((((differentiable_holPart Q z).const_mul (t : ℂ)).const_add _).cexp.const_mul _) x
  rw [dbar_mul ((contDiff_cutoff z δ).differentiable one_ne_zero x) (hh.restrictScalars ℝ),
    dbar_eq_zero_of_differentiableAt hh, mul_zero, add_zero]
  by_cases h0 : dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x = 0
  · rw [h0, zero_mul, norm_zero, zero_pow two_ne_zero, zero_mul]
    positivity
  obtain ⟨hlo, hhi⟩ := (hχ x).2 h0
  obtain ⟨hQx, hR⟩ := hT x hhi
  set e : ℝ := taylorRem Q z x with hedef
  have hte : |t * e| ≤ 3 * K :=
    (abs_mul_taylorRem_le ht.le hK hδ.le hhi hR).trans (mul_le_of_le_one_right (by positivity) h3)
  have hn : ‖(t * lap Q z : ℂ) * Complex.exp (t * finitePart Q z / 2 + t * holPart Q z x)‖ =
      T * Real.exp (t * finitePart Q z / 2 + t * (holPart Q z x).re) := by
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, ← hTdef, Real.norm_of_nonneg hT0.le,
      Complex.norm_exp]
    simp
  have hexp : Real.exp (t * finitePart Q z / 2 + t * (holPart Q z x).re) ^ 2 *
      Real.exp (-(t * finitePart Q x)) =
        Real.exp (-(t * e)) * Real.exp (-(T * ‖x - z‖ ^ 2)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hedef, taylorRem, hTdef]; push_cast; ring
  have he1 : Real.exp (-(t * e)) ≤ Real.exp (3 * K) :=
    Real.exp_le_exp.2 (by linarith [neg_le_abs (t * e)])
  have he2 : Real.exp (-(T * ‖x - z‖ ^ 2)) ≤
      Real.exp (-(c₀ * t * δ ^ 2 / 2)) * Real.exp (-(T / 2 * ‖x - z‖ ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (5 / 4 * δ) ^ 2 ≤ ‖x - z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h4 : c₀ * t * δ ^ 2 ≤ T * ‖x - z‖ ^ 2 := by
      rw [hTdef, mul_comm c₀ t]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ0 ht.le) (by nlinarith) (by positivity)
        (by positivity)
    linarith
  rw [norm_mul, hn, expWeight_of_ne_top hQx]
  calc (‖dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x‖ *
          (T * Real.exp (t * finitePart Q z / 2 + t * (holPart Q z x).re))) ^ 2 *
        Real.exp (-(t * finitePart Q x))
      = ‖dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x‖ ^ 2 * T ^ 2 *
          (Real.exp (-(t * e)) * Real.exp (-(T * ‖x - z‖ ^ 2))) := by
        rw [← hexp]; ring
    _ ≤ (M / δ) ^ 2 * T ^ 2 * (Real.exp (3 * K) *
          (Real.exp (-(c₀ * t * δ ^ 2 / 2)) * Real.exp (-(T / 2 * ‖x - z‖ ^ 2)))) := by
        gcongr
        exact (hχ x).1
    _ = B * Real.exp (-(T / 2 * ‖x - z‖ ^ 2)) := by rw [hB]; ring

/-- `∫ |∂̄g|² e^{-tQ} ≤ C t² e^{-ctδ²}` for `g e^{-tQ/2} = χ conj 𝐊#(z, ·)`. -/
private theorem integral_norm_dbar_le {t K c₀ δ M : ℝ} {z : ℂ} (ht : 0 < t) (hK : 0 ≤ K)
    (hδ : 0 < δ) (h2 : 1 ≤ t * δ ^ 2) (h3 : t * δ ^ 3 ≤ 1)
    (hΔ : 0 < lap Q z) (hΔ0 : c₀ ≤ lap Q z) (hΔK : lap Q z ≤ K)
    (hT : ∀ x, ‖x - z‖ ≤ 7 / 5 * δ → Q x ≠ ⊤ ∧ |taylorRem Q z x| ≤ K * ‖x - z‖ ^ 3)
    (hχ : ∀ x, ‖dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x‖ ≤ M / δ ∧
      (dbar (fun x : ℂ ↦ (cutProfile δ ‖x - z‖ : ℂ)) x ≠ 0 →
        5 / 4 * δ ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 7 / 5 * δ)) :
    ∫ x, ‖dbar (cutHol Q t z δ) x‖ ^ 2 * expWeight Q t x ∂areaMeasure ≤
      2 * M ^ 2 * K * Real.exp (3 * K) * t ^ 2 * Real.exp (-(c₀ * t * δ ^ 2 / 2)) := by
  set T : ℝ := t * lap Q z
  have hT0 : 0 < T := mul_pos ht hΔ
  have hT2 : 0 < T / 2 := half_pos hT0
  set B : ℝ := (M / δ) ^ 2 * T ^ 2 * Real.exp (3 * K) * Real.exp (-(c₀ * t * δ ^ 2 / 2))
    with hB
  refine (integral_mono_of_nonneg (.of_forall fun x ↦ ?_)
    ((integrable_gaussian z hT2).const_mul B)
    (.of_forall (norm_dbar_sq_mul_expWeight_le ht hK hδ h3 hΔ hΔ0 hT hχ))).trans ?_
  · have : 0 ≤ expWeight Q t x := by
      unfold expWeight; split
      exacts [le_rfl, (Real.exp_pos _).le]
    positivity
  rw [integral_const_mul, integral_gaussian z hT2]
  have hδ2 : (1 : ℝ) / δ ^ 2 ≤ t := by rwa [div_le_iff₀ (by positivity)]
  have hTK : T ≤ t * K := mul_le_mul_of_nonneg_left hΔK ht.le
  have hBT : B * (T / 2)⁻¹ = 2 * M ^ 2 * (T * (1 / δ ^ 2)) * Real.exp (3 * K) *
      Real.exp (-(c₀ * t * δ ^ 2 / 2)) := by
    rw [hB]; field_simp
  rw [hBT]
  calc 2 * M ^ 2 * (T * (1 / δ ^ 2)) * Real.exp (3 * K) * Real.exp (-(c₀ * t * δ ^ 2 / 2))
      ≤ 2 * M ^ 2 * (t * K * t) * Real.exp (3 * K) * Real.exp (-(c₀ * t * δ ^ 2 / 2)) := by
        gcongr
    _ = _ := by ring

/-- `‖𝐊ₜ(·, w)‖ ≤ C √t` for `w` in the droplet. -/
private theorem sqrt_integral_norm_corrKernel_sq_le {t C : ℝ} {w : ℂ} (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hH : IsL2Space areaMeasure (weightedPoly Q t))
    (hpt : ∀ f ∈ weightedPoly Q t, ‖f w‖ ^ 2 ≤ C ^ 2 * t * ∫ y, ‖f y‖ ^ 2 ∂areaMeasure) :
    √(∫ x, ‖corrKernel Q t x w‖ ^ 2 ∂areaMeasure) ≤ C * √t := by
  have h1 : ‖corrKernel Q t w w‖ ≤ C ^ 2 * t := hH.norm_kernel_self_le (by positivity) hpt
  have h2 : ∫ x, ‖corrKernel Q t x w‖ ^ 2 ∂areaMeasure = ‖corrKernel Q t w w‖ := by
    have h := hH.integral_norm_kernel_sq w
    have h' : ∀ x, ‖corrKernel Q t x w‖ = ‖kernel areaMeasure (weightedPoly Q t) w x‖ :=
      fun x ↦ by
        rw [← RCLike.norm_conj]
        exact congrArg _ (hH.conj_kernel x w)
    simp_rw [h']
    rw [← h, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun x ↦ by positivity)]
  rw [h2, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt ht]
  exact h1

/-- `tδ³ ≤ 1` and `tδ² ≥ 2/r` give `2δ ≤ r`. -/
private theorem two_mul_le_of_le {t δ r : ℝ} (hr : 0 < r) (hδ : 0 < δ) (h3 : t * δ ^ 3 ≤ 1)
    (h : 2 / r ≤ t * δ ^ 2) : 2 * δ ≤ r := by
  have h2 : δ * (2 / r) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h hδ.le).trans (le_of_eq_of_le (by ring) h3)
  rw [mul_div_assoc', div_le_one hr] at h2
  linarith

private theorem mem_of_norm_sub_lt {S : Set ℂ} {x z : ℂ} (h : ‖x - z‖ < infDist z Sᶜ) :
    x ∈ S := by
  by_contra hx
  have := infDist_le_dist_of_mem (x := z) (show x ∈ Sᶜ from hx)
  rw [dist_comm, dist_eq_norm] at this
  linarith

namespace IsAdmissible

/-- The projection estimate without the additional weight (`ψ = 0`). -/
private theorem exists_integral_norm_sub_proj_le (hQ : IsAdmissible Q) : ∃ A C : ℝ, 0 < A ∧
    0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ z δ, 0 < δ → closedBall z δ ⊆ droplet Q → A ≤ t * δ ^ 2 →
      ∀ g : ℂ → ℂ, ContDiff ℝ 1 g → tsupport g ⊆ closedBall z (3 / 4 * δ) →
        let k : ℂ → ℂ := fun x ↦ g x * (expWeight Q (t / 2) x : ℂ)
        Integrable (fun x ↦ ‖k x - ip areaMeasure k fun y ↦ corrKernel Q t y x‖ ^ 2)
            areaMeasure ∧
          ∫ x, ‖k x - ip areaMeasure k fun y ↦ corrKernel Q t y x‖ ^ 2 ∂areaMeasure ≤
            C / t * ∫ x, ‖dbar g x‖ ^ 2 * expWeight Q t x ∂areaMeasure := by
  obtain ⟨A, κ, C, hA, hκ, hC, hproj⟩ := hQ.exists_projection_estimate
  refine ⟨A, C, hA, hC, fun t ht z δ hδ hball hAt g hg hgs ↦ ?_⟩
  have h0 : cplx (fun _ : ℂ ↦ (0 : ℝ)) = fun _ ↦ 0 := by funext _; simp [cplx]
  have h := hproj t ht z δ hδ hball hAt g hg hgs (fun _ ↦ 0) 0 contDiff_const (fun _ _ ↦ rfl)
    (fun x ↦ by
      rw [h0, dbar_const, norm_zero, zero_pow two_ne_zero]
      positivity) (fun x ↦ by rw [ddbar_const, abs_zero]; positivity)
  simpa only [Real.exp_zero, mul_one] using h

/-- Lemma 2.9 at the point `w`, for a function which near `w` is holomorphic times
`e^{-tQ/2}`. -/
private theorem norm_sq_le_of_holomorphic_near {t K r₀ : ℝ} {w : ℂ} (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hsm : ContDiffOn ℝ 2 (finitePart Q) (ball w r₀))
    (htop : ∀ x ∈ ball w r₀, Q x ≠ ⊤) (hlap : ∀ x ∈ ball w r₀, lap Q x ≤ K)
    {u v : ℂ → ℂ} (hv : Differentiable ℂ v)
    (huv : ∀ x ∈ ball w (r₀ / √t), u x = v x * (expWeight Q (t / 2) x : ℂ))
    (hint : Integrable (fun x ↦ ‖u x‖ ^ 2) areaMeasure) :
    ‖u w‖ ^ 2 ≤ Real.exp K * t / r₀ ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂areaMeasure := by
  have ht0 : 0 < t := one_pos.trans_le ht
  set ρ : ℝ := r₀ / √t with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ ≤ r₀ := div_le_self hr₀.le (Real.one_le_sqrt.2 ht)
  have hρ2 : ρ ^ 2 = r₀ ^ 2 / t := by rw [hρ, div_pow, Real.sq_sqrt ht0.le]
  have hsub : ball w ρ ⊆ ball w r₀ := ball_subset_ball hρr
  have heq : ∀ x ∈ ball w ρ, ‖v x‖ ^ 2 * Real.exp (-(t * finitePart Q x)) = ‖u x‖ ^ 2 := by
    intro x hx
    rw [huv x hx, expWeight_of_ne_top (htop x (hsub hx)), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  have h29 := norm_sq_mul_exp_le_setIntegral (q := finitePart Q) (z := w) (r := ρ) (K := K)
    (t := t) hρ0 ht0.le hK (hsm.mono hsub) (fun x hx ↦ hlap x (hsub hx)) hv.differentiableOn
    (hint.integrableOn.congr_fun (fun x hx ↦ (heq x hx).symm) measurableSet_ball)
  rw [heq w (mem_ball_self hρ0), setIntegral_congr_fun measurableSet_ball heq] at h29
  have hfac : Real.exp (t * K * ρ ^ 2) / ρ ^ 2 ≤ Real.exp K * t / r₀ ^ 2 := by
    have h1 : t * K * (r₀ ^ 2 / t) ≤ K := by
      rw [mul_comm t K, mul_assoc, mul_div_cancel₀ _ ht0.ne']
      exact mul_le_of_le_one_right hK (pow_le_one₀ hr₀.le hr₀1)
    rw [hρ2, div_div_eq_mul_div]
    gcongr
  exact h29.trans (mul_le_mul hfac (setIntegral_le_integral hint
    (.of_forall fun y ↦ by positivity)) (integral_nonneg fun y ↦ by positivity) (by positivity))

/-- **Step 3** of Lemma 7.4: `χ conj 𝐊#(z, ·)` is almost equal to its projection at the points
near `z`. -/
private theorem exists_norm_sub_proj_le (hQ : IsAdmissible Q) {r₀ c₀ K : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hc₀ : 0 < c₀) (hK : 0 < K)
    (hsm : ContDiffOn ℝ 3 (finitePart Q) (thickening (4 * r₀) (droplet Q)))
    (hloc : ∀ z ∈ thickening (4 * r₀) (droplet Q), Q z ≠ ⊤ ∧ |finitePart Q z| ≤ K ∧
      c₀ ≤ lap Q z ∧ lap Q z ≤ K) :
    ∃ A E : ℝ, 0 < A ∧ 0 ≤ E ∧ ∀ t : ℝ, 1 ≤ t → ∀ z δ, 0 < δ → A ≤ t * δ ^ 2 →
      16 ≤ t * δ ^ 2 → t * δ ^ 3 ≤ 1 → 2 * δ ≤ r₀ → z ∈ droplet Q →
      (∀ x, ‖x - z‖ < 2 * δ → x ∈ droplet Q) →
      (∀ x, ‖x - z‖ ≤ 7 / 5 * δ → Q x ≠ ⊤ ∧ |taylorRem Q z x| ≤ K * ‖x - z‖ ^ 3) →
      ∀ w, ‖w - z‖ ≤ δ →
        let k : ℂ → ℂ := fun x ↦ cutHol Q t z δ x * (expWeight Q (t / 2) x : ℂ)
        ‖k w - ip areaMeasure k fun y ↦ corrKernel Q t y w‖ ≤
          E * (t * Real.exp (-(c₀ / 4 * t * δ ^ 2))) := by
  obtain ⟨A, C, hA, hC, hproj⟩ := hQ.exists_integral_norm_sub_proj_le
  obtain ⟨M, -, hχ⟩ := exists_norm_dbar_cutoff_le
  set D : ℝ := C * (2 * M ^ 2 * K * Real.exp (3 * K)) with hDdef
  set E : ℝ := √(Real.exp K * D) / r₀ with hEdef
  refine ⟨A, E, hA, by positivity, ?_⟩
  intro t ht z δ hδ hAt h16 h3 hδr hz hsub hT w hwz
  dsimp only
  have ht0 : 0 < t := one_pos.trans_le ht
  have hnear : ∀ y ∈ droplet Q, ∀ x, ‖x - y‖ < 4 * r₀ → x ∈ thickening (4 * r₀) (droplet Q) :=
    fun y hy x hx ↦ mem_thickening_iff.2 ⟨y, hy, by rwa [dist_eq_norm]⟩
  obtain ⟨-, -, hΔ0, hΔK⟩ := hloc z (hnear z hz z (by simpa using by positivity))
  have hΔ : 0 < lap Q z := hc₀.trans_le hΔ0
  have hwS : w ∈ droplet Q := hsub w (by linarith)
  set k : ℂ → ℂ := fun x ↦ cutHol Q t z δ x * (expWeight Q (t / 2) x : ℂ) with hkdef
  set P : ℂ → ℂ := fun x ↦ ip areaMeasure k fun y ↦ corrKernel Q t y x
  have hkm : MemLp k 2 areaMeasure :=
    memLp_cutHol_mul_expWeight hδ isOpen_thickening hsm.continuousOn
      (fun x hx ↦ (hloc x hx).1) (fun x hx ↦ hnear z hz x (by linarith))
  have hball : closedBall z (19 / 10 * δ) ⊆ droplet Q := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx
    exact hsub x (by linarith)
  have hApt : A ≤ t * (19 / 10 * δ) ^ 2 :=
    hAt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (by linarith) 2) ht0.le)
  obtain ⟨hint, hle⟩ := hproj t ht z (19 / 10 * δ) (by positivity) hball hApt _
    (contDiff_cutHol Q t z δ)
    ((tsupport_cutHol_subset hδ).trans (closedBall_subset_closedBall (by linarith)))
  have hdbar := integral_norm_dbar_le (z := z) ht0 hK.le hδ (by linarith) h3 hΔ hΔ0 hΔK hT
    (hχ z δ hδ)
  have hL2 : ∫ x, ‖k x - P x‖ ^ 2 ∂areaMeasure ≤ D * t * Real.exp (-(c₀ * t * δ ^ 2 / 2)) := by
    refine hle.trans ((mul_le_mul_of_nonneg_left hdbar (by positivity)).trans_eq ?_)
    rw [hDdef]; field_simp
  obtain ⟨p, -, hp⟩ := mem_weightedPoly_iff.1
    ((hQ.isL2Space_weightedPoly ht0).proj_mem hkm)
  have h4 : 4 ≤ δ * √t := by
    have h5 := Real.sqrt_le_sqrt h16
    rw [Real.sqrt_mul ht0.le, Real.sqrt_sq hδ.le,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h5
    rwa [mul_comm]
  have hρδ : r₀ / √t ≤ δ / 4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 ht0)]; linarith
  have hbn : ∀ x ∈ ball w r₀, x ∈ thickening (4 * r₀) (droplet Q) := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    exact hnear w hwS x (by linarith)
  set v : ℂ → ℂ := fun x ↦ (t * lap Q z : ℂ) *
    Complex.exp (t * finitePart Q z / 2 + t * holPart Q z x) - p.eval x with hv
  have huv : ∀ x ∈ ball w (r₀ / √t), k x - P x = v x * (expWeight Q (t / 2) x : ℂ) := by
    intro x hx
    have hx' : ‖x - z‖ ≤ 5 / 4 * δ := by
      rw [mem_ball, dist_eq_norm] at hx
      linarith [norm_sub_le_norm_sub_add_norm_sub x w z]
    have hPx : P x = p.eval x * (expWeight Q (t / 2) x : ℂ) := (congrFun hp x).symm
    rw [hPx]
    simp only [hkdef, cutHol, hv, cutProfile_of_le hδ (norm_nonneg _) hx']
    push_cast; ring
  have h29 := norm_sq_le_of_holomorphic_near (u := fun x ↦ k x - P x) ht hK.le hr₀ hr₀1
    ((hsm.mono hbn).of_le (by norm_num)) (fun x hx ↦ (hloc x (hbn x hx)).1)
    (fun x hx ↦ (hloc x (hbn x hx)).2.2.2)
    ((differentiable_cutHol_factor Q t z).sub p.differentiable) huv hint
  have hfin : ‖k w - P w‖ ^ 2 ≤ (E * (t * Real.exp (-(c₀ / 4 * t * δ ^ 2)))) ^ 2 := by
    have hE2 : E ^ 2 = Real.exp K * D / r₀ ^ 2 := by
      rw [hEdef, div_pow, Real.sq_sqrt (by positivity)]
    have he2 : Real.exp (-(c₀ / 4 * t * δ ^ 2)) ^ 2 = Real.exp (-(c₀ * t * δ ^ 2 / 2)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    refine h29.trans ((mul_le_mul_of_nonneg_left hL2 (by positivity)).trans_eq ?_)
    rw [mul_pow, mul_pow, hE2, he2]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hfin

/-- The size of the functions of `H̃ₜ` on the droplet, from Lemma 2.9. -/
private theorem exists_norm_sq_le_mul_integral (hQ : IsAdmissible Q) : ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ f ∈ weightedPoly Q t, ∀ x ∈ droplet Q,
      ‖f x‖ ^ 2 ≤ C ^ 2 * t * ∫ y, ‖f y‖ ^ 2 ∂areaMeasure := by
  obtain ⟨r₁, C₁, hr₁, hC₁, h29⟩ := hQ.exists_norm_sq_le_setIntegral_ball
  set r₂ : ℝ := min r₁ 1
  have hr₂ : 0 < r₂ := lt_min hr₁ one_pos
  refine ⟨√C₁ / r₂, div_pos (Real.sqrt_pos.2 hC₁) hr₂, fun t ht f hf x hx ↦ ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have h1 : r₂ / √t ≤ r₁ := (div_le_self hr₂.le (Real.one_le_sqrt.2 ht)).trans (min_le_left _ _)
  have h2 : t * (r₂ / √t) ^ 2 ≤ 1 := by
    rw [div_pow, Real.sq_sqrt ht0.le, mul_div_cancel₀ _ ht0.ne']
    exact pow_le_one₀ hr₂.le (min_le_right _ _)
  refine (h29 t ht0 f hf x (self_subset_cthickening _ hx) _ (by positivity) h1 h2).trans ?_
  have h3 : C₁ / (r₂ / √t) ^ 2 = (√C₁ / r₂) ^ 2 * t := by
    rw [div_pow, div_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt hC₁.le]
    field_simp
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_le_integral
    (((hQ.isL2Space_weightedPoly ht0).memLp f hf).integrable_norm_pow two_ne_zero)
    (.of_forall fun y ↦ by positivity)

/-- **Lemma 7.4** with an arbitrary scale `δ`. -/
theorem exists_norm_corrKernel_sub_approxKernel_le (hQ : IsAdmissible Q) : ∃ A c C : ℝ, 0 < A ∧
    0 < c ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ δ > 0, A ≤ t * δ ^ 2 → t * δ ^ 3 ≤ 1 →
      ∀ z ∈ droplet Q, 2 * δ ≤ infDist z (droplet Q)ᶜ → ∀ w ∈ closedBall z δ,
        ‖corrKernel Q t z w - approxKernel Q t z w‖ ≤
          C * (t ^ 2 * δ ^ 3 + t * Real.exp (-(c * t * δ ^ 2))) := by
  obtain ⟨r₀, c₀, K, hr₀, hr₀1, hc₀, hK, hsm, hloc, htay⟩ := hQ.exists_local_bounds
  obtain ⟨C₀, hC₀, hpt⟩ := hQ.exists_norm_sq_le_mul_integral
  obtain ⟨Ap, E, hAp, hE, hstep3⟩ :=
    hQ.exists_norm_sub_proj_le hr₀ hr₀1 hc₀ hK hsm hloc
  set F : ℝ := C₀ * (3 * K * Real.exp (9 / 2 * K) * √K) with hFdef
  have hF : 0 ≤ F := by positivity
  set A : ℝ := max Ap (max 16 (2 / r₀))
  have hA : 0 < A := lt_max_of_lt_left hAp
  refine ⟨A, c₀ / 4, F + 2 * C₀ ^ 2 + E + 1, hA, by positivity, by positivity, ?_⟩
  intro t ht δ hδ hAt h3 z hz hzd w hw
  have ht0 : 0 < t := one_pos.trans_le ht
  have h16 : 16 ≤ t * δ ^ 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hAt
  have hδr : 2 * δ ≤ r₀ :=
    two_mul_le_of_le hr₀ hδ h3 (((le_max_right _ _).trans (le_max_right _ _)).trans hAt)
  have hsub : ∀ x, ‖x - z‖ < 2 * δ → x ∈ droplet Q := fun x hx ↦
    mem_of_norm_sub_lt (hx.trans_le hzd)
  have hwz : ‖w - z‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hw
  have hwS : w ∈ droplet Q := hsub w (by linarith)
  have hnear : ∀ y ∈ droplet Q, ∀ x, ‖x - y‖ < 4 * r₀ → x ∈ thickening (4 * r₀) (droplet Q) :=
    fun y hy x hx ↦ mem_thickening_iff.2 ⟨y, hy, by rwa [dist_eq_norm]⟩
  obtain ⟨hzQ, -, hΔ0, hΔK⟩ := hloc z (hnear z hz z (by simpa using by positivity))
  have hΔ : 0 < lap Q z := hc₀.trans_le hΔ0
  have hT : ∀ x, ‖x - z‖ ≤ 7 / 5 * δ → Q x ≠ ⊤ ∧ |taylorRem Q z x| ≤ K * ‖x - z‖ ^ 3 :=
    fun x hx ↦ by
      refine ⟨(hloc x (hnear z hz x (by linarith))).1, ?_⟩
      have := (htay z (self_subset_cthickening _ hz) x
        (by rw [mem_closedBall, dist_eq_norm]; linarith)).2.2.1
      rwa [dist_eq_norm] at this
  -- the kernel as a member of the space
  have hH := hQ.isL2Space_weightedPoly ht0
  set f : ℂ → ℂ := fun x ↦ corrKernel Q t x w with hfdef
  have hf : f ∈ weightedPoly Q t := hH.kernel_mem w
  have hfn : √(∫ x, ‖f x‖ ^ 2 ∂areaMeasure) ≤ C₀ * √t :=
    sqrt_integral_norm_corrKernel_sq_le ht0.le hC₀.le hH fun g hg ↦ hpt t ht g hg w hwS
  -- Steps 1 and 2
  set k : ℂ → ℂ := fun x ↦ cutHol Q t z δ x * (expWeight Q (t / 2) x : ℂ) with hkdef
  have hkm : MemLp k 2 areaMeasure :=
    memLp_cutHol_mul_expWeight hδ isOpen_thickening hsm.continuousOn
      (fun x hx ↦ (hloc x hx).1) (fun x hx ↦ hnear z hz x (by linarith))
  have h1 := norm_sub_ip_le ht0 hK.le hδ h3 hzQ hΔ hT hf (hH.memLp f hf) hkm
    (fun x ↦ rfl)
  set P : ℂ → ℂ := fun x ↦ ip areaMeasure k fun y ↦ corrKernel Q t y x with hPdef
  have hPw : conj (ip areaMeasure f k) = P w := by
    simp only [hPdef, ip]
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [hfdef, mul_comm])
  have h2 : ‖corrKernel Q t z w - conj (P w)‖ ≤
      F * (t ^ 2 * δ ^ 3) + 2 * C₀ ^ 2 * (t * Real.exp (-(c₀ / 4 * t * δ ^ 2))) := by
    rw [← hPw, Complex.conj_conj]
    refine h1.trans ?_
    have hfz : ‖f z‖ ≤ C₀ * √t * (C₀ * √t) := by
      have h := hpt t ht f hf z hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hfn (by positivity))
      rw [← Real.sqrt_le_sqrt_iff (by positivity)] at h
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC₀.le] at h
    have he : Real.exp (-(t * lap Q z * (5 / 4 * δ) ^ 2 / 2)) ≤
        Real.exp (-(c₀ / 4 * t * δ ^ 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have : t * c₀ * δ ^ 2 ≤ t * lap Q z * δ ^ 2 := by gcongr
      nlinarith [mul_pos (mul_pos ht0 hc₀) (pow_pos hδ 2)]
    have hss : √t * √t = t := Real.mul_self_sqrt ht0.le
    have hsT : √(t * lap Q z) ≤ √K * √t := by
      rw [mul_comm (√K), ← Real.sqrt_mul ht0.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΔK ht0.le)
    have hmain : ‖f z‖ * (2 * Real.exp (-(t * lap Q z * (5 / 4 * δ) ^ 2 / 2))) ≤
        2 * C₀ ^ 2 * (t * Real.exp (-(c₀ / 4 * t * δ ^ 2))) := by
      refine (mul_le_mul hfz (mul_le_mul_of_nonneg_left he zero_le_two) (by positivity)
        (by positivity)).trans_eq ?_
      linear_combination (2 * C₀ ^ 2 * Real.exp (-(c₀ / 4 * t * δ ^ 2))) * hss
    have herr : 3 * K * Real.exp (9 / 2 * K) * √(t * lap Q z) * (t * δ ^ 3) *
        √(∫ x, ‖f x‖ ^ 2 ∂areaMeasure) ≤ F * (t ^ 2 * δ ^ 3) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsT
        (by positivity)) (by positivity)) hfn (by positivity) (by positivity)).trans_eq ?_
      rw [hFdef]
      linear_combination (3 * K * Real.exp (9 / 2 * K) * √K * C₀ * (t * δ ^ 3)) * hss
    linarith
  -- Step 3
  have h3' : ‖k w - P w‖ ≤ E * (t * Real.exp (-(c₀ / 4 * t * δ ^ 2))) :=
    hstep3 t ht z δ hδ ((le_max_left _ _).trans hAt) h16 h3 hδr hz hsub hT w hwz
  -- conclusion
  have hkw : k w = conj (approxKernel Q t z w) := by
    have h1 : cutProfile δ ‖w - z‖ = 1 := cutProfile_of_le hδ (norm_nonneg _) (by linarith)
    have hwQ := (hloc w (hnear z hz w (by linarith))).1
    rw [conj_approxKernel, hkdef]
    simp only [cutHol, h1, expWeight_of_ne_top hwQ, Complex.ofReal_one, one_mul]
  have h4 : ‖conj (P w) - approxKernel Q t z w‖ = ‖k w - P w‖ := by
    rw [hkw, ← RCLike.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (conj (P w)) _).trans ?_
  rw [h4]
  refine (add_le_add h2 h3').trans ?_
  have hX : 0 ≤ t ^ 2 * δ ^ 3 := by positivity
  have hY : 0 ≤ t * Real.exp (-(c₀ / 4 * t * δ ^ 2)) := by positivity
  nlinarith [mul_nonneg hF hY, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₀ ^ 2) hX,
    mul_nonneg hE hX]

end IsAdmissible

end WeightedFekete

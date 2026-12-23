/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Projection
import AnalysisToolkit.Complex.Polar
import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Off-diagonal damping of the correlation kernel in `L²`

The first half of Lemma 2.10 (ii). It follows from the weighted estimate for the projection: a
bump `g` at `z` with `Pₜg = 𝐊ₜ(·, z)`, and a weight `e^ψ` with `ψ` of size `√t r` off the disc
`D(z; r)`.

## Implementation notes

* The bump is `π` times the toolkit's `mollifierKernel`; its mean value property is proved in polar
  coordinates.
* Of the weight `ψ` only two properties are used besides the bounds on its derivatives: it is at
  most `2` on the support of `g`, and it is a constant `≥ k√t δ` off `D(z; 3δ/4)`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace WeightedFekete.IsAdmissible

open AnalysisToolkit
open scoped ComplexConjugate ContDiff

variable {Q : ℂ → WithTop ℝ}

/-! ### A radial bump -/

/-- The integral of a holomorphic function against a radial weight with compact support is the
value at the centre times the mass of the weight. -/
private theorem integral_mul_radial {F : ℂ → ℂ} (hF : Differentiable ℂ F) {k : ℂ → ℝ}
    (hk : Continuous k) (hks : HasCompactSupport k) (hrad : ∀ x y, ‖x‖ = ‖y‖ → k x = k y)
    (z : ℂ) : ∫ w, F w * (k (w - z) : ℂ) = F z * ∫ w, (k (w - z) : ℂ) := by
  have hks' : HasCompactSupport fun w ↦ (k (w - z) : ℂ) :=
    (hks.comp_homeomorph (Homeomorph.subRight z)).comp_left Complex.ofReal_zero
  have hk' : Continuous fun w ↦ (k (w - z) : ℂ) := by fun_prop
  have h1 : Integrable fun w ↦ F w * (k (w - z) : ℂ) :=
    (hF.continuous.mul hk').integrable_of_hasCompactSupport hks'.mul_left
  have h2 : Integrable fun w ↦ (k (w - z) : ℂ) := hk'.integrable_of_hasCompactSupport hks'
  have hav (G : ℂ → ℂ) (hG : Differentiable ℂ G) (r : ℝ) (hr : 0 < r) :
      Real.circleAverage (fun w ↦ G w * (k (w - z) : ℂ)) z r = (k r : ℂ) * G z := by
    have h3 : Real.circleAverage (fun w ↦ G w * (k (w - z) : ℂ)) z r =
        Real.circleAverage (fun w ↦ (k r : ℂ) • G w) z r := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      rw [mem_sphere_iff_norm, abs_of_pos hr] at hw
      rw [smul_eq_mul, mul_comm, hrad (w - z) r (by simp [hw, abs_of_pos hr])]
    rw [h3, Real.circleAverage_fun_smul, hG.diffContOnCl.circleAverage, smul_eq_mul]
  rw [integral_eq_integral_circleAverage z h1, integral_eq_integral_circleAverage z h2,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have h4 := hav (fun _ ↦ 1) (differentiable_const 1) r hr
  simp only [one_mul, mul_one] at h4
  simp only [hav F hF r hr, h4, Complex.real_smul]
  ring

/-- A smooth bump of radius `s` and mass `1` for `dA`, which has the mean value property. -/
private theorem exists_bump : ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 < s → ∀ z : ℂ, ∃ β : ℂ → ℝ,
    ContDiff ℝ 1 β ∧ (∀ w, 0 ≤ β w ∧ β w ≤ B / s ^ 2) ∧
    (∀ w, ‖dbar (cplx β) w‖ ≤ B / s ^ 3) ∧ (∀ w, s ≤ dist w z → β w = 0) ∧
    ∀ F : ℂ → ℂ, Differentiable ℂ F → ∫ w, F w * (β w : ℂ) ∂areaMeasure = F z := by
  set β₁ : ℂ → ℝ := fun w ↦ Real.pi * mollifierKernel 1 w with hβ₁
  have hβ₁c : ContDiff ℝ 1 β₁ :=
    contDiff_const.mul ((contDiff_mollifierKernel 1).of_le (by simp))
  have hβ₁s : HasCompactSupport (cplx β₁) :=
    hasCompactSupport_cplx (hasCompactSupport_mollifierKernel one_pos).mul_left
  obtain ⟨B, hB⟩ := (hasCompactSupport_dbar hβ₁s).exists_bound_of_continuous
    (continuous_dbar (contDiff_cplx hβ₁c))
  refine ⟨max B 4, lt_max_of_lt_right four_pos, fun s hs z ↦ ?_⟩
  set β : ℂ → ℝ := fun w ↦ Real.pi * mollifierKernel s (w - z) with hβ
  have hβc : ContDiff ℝ 1 β := contDiff_const.mul
    (((contDiff_mollifierKernel s).of_le (by simp)).comp (contDiff_id.sub contDiff_const))
  have hscale : cplx β = fun w ↦ (((s ^ 2)⁻¹ : ℝ) : ℂ) * cplx β₁ ((w - z) / s) := by
    funext w
    have h := mollifierKernel_scale 1 hs (w - z)
    rw [mul_one] at h
    simp only [cplx_apply, hβ, hβ₁, h]
    push_cast
    ring
  refine ⟨β, hβc, fun w ↦ ⟨mul_nonneg Real.pi_nonneg (mollifierKernel_nonneg hs _), ?_⟩,
    fun w ↦ ?_, fun w hw ↦ ?_, fun F hF ↦ ?_⟩
  · have h1 := mollifierKernel_le_indicator hs (w - z)
    have h2 : (ball (0 : ℂ) s).indicator (1 : ℂ → ℝ) (w - z) ≤ 1 :=
      indicator_le_self' (fun _ _ ↦ zero_le_one) _
    calc β w ≤ Real.pi * (4 / (Real.pi * s ^ 2) * 1) :=
          mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) Real.pi_nonneg
      _ = 4 / s ^ 2 := by field_simp
      _ ≤ max B 4 / s ^ 2 := by gcongr; exact le_max_right _ _
  · have hh : DifferentiableAt ℂ (fun w : ℂ ↦ (w - z) / s) w := by fun_prop
    have hd : deriv (fun w : ℂ ↦ (w - z) / s) w = (s : ℂ)⁻¹ := by
      rw [deriv_div_const, deriv_sub_const, deriv_id'', one_div]
    rw [hscale, dbar_const_mul, dbar_comp_of_differentiableAt
      (((contDiff_cplx hβ₁c).differentiable one_ne_zero) _) hh, hd]
    simp only [norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (sq_nonneg s)]
    calc (s ^ 2)⁻¹ * (‖dbar (cplx β₁) ((w - z) / s)‖ * s⁻¹)
        ≤ (s ^ 2)⁻¹ * (max B 4 * s⁻¹) := by
          gcongr
          exact (hB _).trans (le_max_left _ _)
      _ = max B 4 / s ^ 3 := by field_simp
  · rw [dist_eq_norm] at hw
    simp [hβ, mollifierKernel_eq_zero hs hw]
  · have hrad (x y : ℂ) (h : ‖x‖ = ‖y‖) : mollifierKernel s x = mollifierKernel s y := by
      simp only [mollifierKernel, averagingKernel, radialKernel, h]
    have h := integral_mul_radial hF (contDiff_mollifierKernel s).continuous
      (hasCompactSupport_mollifierKernel hs) hrad z
    rw [integral_complex_ofReal, integral_mollifierKernel_sub hs, Complex.ofReal_one,
      mul_one] at h
    rw [areaMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    have h' : (fun w ↦ F w * (β w : ℂ)) =
        fun w ↦ (Real.pi : ℂ) * (F w * (mollifierKernel s (w - z) : ℂ)) := by
      funext w
      simp only [hβ]
      push_cast
      ring
    rw [h', integral_const_mul, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ Real.pi_ne_zero, Complex.ofReal_one, one_mul]

/-! ### The damping weight -/

/-- A smooth function with derivative in `[0, 1]`, equal to the identity near `0` and constant on
`[5/8, ∞)`. -/
private noncomputable def ramp (x : ℝ) : ℝ := ∫ τ in (0 : ℝ)..x, smoothCutoff (1 / 2) (5 / 8) τ

private theorem hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (smoothCutoff (1 / 2) (5 / 8) x) x :=
  (contDiff_smoothCutoff (1 / 2) (5 / 8)).continuous.integral_hasStrictDerivAt 0 x |>.hasDerivAt

private theorem contDiff_ramp : ContDiff ℝ 2 ramp := by
  have h : deriv ramp = smoothCutoff (1 / 2) (5 / 8) := funext fun x ↦ (hasDerivAt_ramp x).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_ramp x).differentiableAt, by simp,
    h ▸ (contDiff_smoothCutoff _ _).of_le (by simp)⟩

private theorem ramp_le {x : ℝ} (hx : 0 ≤ x) : ramp x ≤ x := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    ((contDiff_smoothCutoff (1 / 2) (5 / 8)).continuous.intervalIntegrable _ _)
    (intervalIntegrable_const (c := (1 : ℝ))) fun τ _ ↦ (smoothCutoff_mem_Icc _ _ τ).2
  simpa [ramp] using h

private theorem ramp_of_ge {x : ℝ} (hx : 5 / 8 ≤ x) : ramp x = ramp (5 / 8) := by
  have hi (a b : ℝ) : IntervalIntegrable (smoothCutoff (1 / 2) (5 / 8)) volume a b :=
    (contDiff_smoothCutoff _ _).continuous.intervalIntegrable _ _
  have h0 : ∫ τ in (5 / 8 : ℝ)..x, smoothCutoff (1 / 2) (5 / 8) τ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    intro τ hτ
    rw [uIcc_of_le hx] at hτ
    exact smoothCutoff_of_ge (by norm_num) hτ.1
  rw [ramp, ramp, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (5 / 8)) (hi _ x), h0,
    add_zero]

private theorem half_le_ramp : 1 / 2 ≤ ramp (5 / 8) := by
  have hi (a b : ℝ) : IntervalIntegrable (smoothCutoff (1 / 2) (5 / 8)) volume a b :=
    (contDiff_smoothCutoff _ _).continuous.intervalIntegrable _ _
  have h1 : ∫ τ in (0 : ℝ)..1 / 2, smoothCutoff (1 / 2) (5 / 8) τ = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    intro τ hτ
    rw [uIcc_of_le (by norm_num)] at hτ
    exact smoothCutoff_of_le (by norm_num) hτ.2
  have h2 : 0 ≤ ∫ τ in (1 / 2 : ℝ)..5 / 8, smoothCutoff (1 / 2) (5 / 8) τ :=
    intervalIntegral.integral_nonneg (by norm_num) fun τ _ ↦ (smoothCutoff_mem_Icc _ _ τ).1
  rw [ramp, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi _ _), h1]
  linarith

/-- The derivative of a smooth cut-off is bounded. -/
private theorem exists_abs_deriv_cutoff_le : ∃ B : ℝ, 0 < B ∧
    ∀ x, |deriv (smoothCutoff (1 / 2) (5 / 8)) x| ≤ B := by
  have hc : Continuous (deriv (smoothCutoff (1 / 2) (5 / 8))) :=
    (contDiff_smoothCutoff _ _).continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 5 / 8)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (1 / 2 : ℝ) (5 / 8)
  · exact (hB x hx).trans (le_max_left _ _)
  have h0 : deriv (smoothCutoff (1 / 2) (5 / 8)) x = 0 := by
    rcases not_and_or.1 hx with h | h
    · have : smoothCutoff (1 / 2) (5 / 8) =ᶠ[𝓝 x] fun _ ↦ 1 :=
        eventually_of_mem (Iio_mem_nhds (not_le.1 h)) fun y hy ↦
          smoothCutoff_of_le (by norm_num) (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have : smoothCutoff (1 / 2) (5 / 8) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        eventually_of_mem (Ioi_mem_nhds (not_le.1 h)) fun y hy ↦
          smoothCutoff_of_ge (by norm_num) (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  rw [h0, abs_zero]
  positivity

/-- The first two derivatives of the profile `y ↦ a δ Θ(√(s² + y) / δ)`. -/
private theorem deriv_profile {a s δ y : ℝ} (hδ : 0 < δ) (hy : 0 < s ^ 2 + y) :
    let G : ℝ → ℝ := fun y ↦ a * δ * ramp (√(s ^ 2 + y) / δ)
    ContDiffAt ℝ 2 G y ∧
      deriv G y = a * smoothCutoff (1 / 2) (5 / 8) (√(s ^ 2 + y) / δ) / (2 * √(s ^ 2 + y)) ∧
      deriv (deriv G) y = a * (deriv (smoothCutoff (1 / 2) (5 / 8)) (√(s ^ 2 + y) / δ) /
          (4 * √(s ^ 2 + y) ^ 2 * δ) -
        smoothCutoff (1 / 2) (5 / 8) (√(s ^ 2 + y) / δ) / (4 * √(s ^ 2 + y) ^ 3)) := by
  intro G
  set χ := smoothCutoff (1 / 2) (5 / 8) with hχ
  have hR (x : ℝ) (hx : 0 < s ^ 2 + x) :
      HasDerivAt (fun y ↦ √(s ^ 2 + y)) (1 / (2 * √(s ^ 2 + x))) x :=
    ((hasDerivAt_id x).const_add (s ^ 2)).sqrt hx.ne'
  have hG (x : ℝ) (hx : 0 < s ^ 2 + x) :
      HasDerivAt G (a * χ (√(s ^ 2 + x) / δ) / (2 * √(s ^ 2 + x))) x := by
    have hRx : √(s ^ 2 + x) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    refine (((hasDerivAt_ramp _).comp x ((hR x hx).div_const δ)).const_mul (a * δ)).congr_deriv ?_
    rw [← hχ]
    field_simp
  have hRy : √(s ^ 2 + y) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  refine ⟨?_, (hG y hy).deriv, ?_⟩
  · exact contDiffAt_const.mul (contDiff_ramp.contDiffAt.comp y
      (((contDiffAt_const.add contDiffAt_id).sqrt hy.ne').div_const δ))
  have hev : deriv G =ᶠ[𝓝 y] fun x ↦ a * χ (√(s ^ 2 + x) / δ) / (2 * √(s ^ 2 + x)) := by
    have ho : IsOpen {x : ℝ | 0 < s ^ 2 + x} := isOpen_lt continuous_const (by fun_prop)
    exact eventually_of_mem (ho.mem_nhds hy) fun x hx ↦ (hG x hx).deriv
  have hχd : HasDerivAt χ (deriv χ (√(s ^ 2 + y) / δ)) (√(s ^ 2 + y) / δ) :=
    (((contDiff_smoothCutoff _ _).differentiable (by simp)) _).hasDerivAt
  have h := ((hχd.comp y ((hR y hy).div_const δ)).const_mul a).div
    ((hR y hy).const_mul 2) (mul_ne_zero two_ne_zero hRy)
  rw [hev.deriv_eq]
  refine h.deriv.trans ?_
  simp only [Function.comp_apply]
  field_simp
  ring

private theorem abs_cutoff_le_one (x : ℝ) : |smoothCutoff (1 / 2) (5 / 8) x| ≤ 1 := by
  have h := smoothCutoff_mem_Icc (1 / 2) (5 / 8) x
  exact abs_le.2 ⟨by linarith [h.1], h.2⟩

private theorem le_sqrt_add_sq (s : ℝ) (w : ℂ) :
    s ≤ √(s ^ 2 + ‖w‖ ^ 2) ∧ ‖w‖ ≤ √(s ^ 2 + ‖w‖ ^ 2) :=
  ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The size of `∂̄ψ`. -/
private theorem norm_dbar_profile_le {a s δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hs : 0 < s)
    (z w : ℂ) :
    ‖dbar (cplx fun w ↦ a * δ * ramp (√(s ^ 2 + ‖w - z‖ ^ 2) / δ)) w‖ ≤ a / 2 := by
  set G : ℝ → ℝ := fun y ↦ a * δ * ramp (√(s ^ 2 + y) / δ)
  have hpos : 0 < s ^ 2 + ‖w - z‖ ^ 2 := by positivity
  have e : cplx (fun w ↦ G (‖w - z‖ ^ 2)) = fun w ↦ cplx (fun u ↦ G (‖u‖ ^ 2)) (w - z) := rfl
  rw [e, dbar_comp_sub, dbar_cplx_comp_norm_sq
    ((deriv_profile (a := a) hδ hpos).1.differentiableAt two_ne_zero),
    (deriv_profile (a := a) hδ hpos).2.1]
  have hR := le_sqrt_add_sq s (w - z)
  set R := √(s ^ 2 + ‖w - z‖ ^ 2)
  have : 0 < R := hs.trans_le hR.1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg ha,
    abs_of_pos (show 0 < 2 * R by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc a * |smoothCutoff (1 / 2) (5 / 8) (R / δ)| * ‖w - z‖ ≤ a * 1 * R := by
        gcongr
        exacts [abs_cutoff_le_one _, hR.2]
    _ = a / 2 * (2 * R) := by ring

/-- The size of `∂∂̄ψ`. -/
private theorem abs_ddbar_profile_le {a s δ B : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hs : 0 < s)
    (hB : ∀ x, |deriv (smoothCutoff (1 / 2) (5 / 8)) x| ≤ B) (z w : ℂ) :
    |ddbar (fun w ↦ a * δ * ramp (√(s ^ 2 + ‖w - z‖ ^ 2) / δ)) w| ≤
      a / (2 * s) + a * (B / (4 * δ) + 1 / (4 * s)) := by
  set G : ℝ → ℝ := fun y ↦ a * δ * ramp (√(s ^ 2 + y) / δ)
  have hpos : 0 < s ^ 2 + ‖w - z‖ ^ 2 := by positivity
  have e := ddbar_comp_sub (fun u ↦ G (‖u‖ ^ 2)) z w
  rw [e, ddbar_comp_norm_sq (deriv_profile (a := a) hδ hpos).1,
    (deriv_profile (a := a) hδ hpos).2.1, (deriv_profile (a := a) hδ hpos).2.2]
  have hR := le_sqrt_add_sq s (w - z)
  have hyR : ‖w - z‖ ^ 2 ≤ √(s ^ 2 + ‖w - z‖ ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hpos.le]
    exact le_add_of_nonneg_left (sq_nonneg _)
  set R := √(s ^ 2 + ‖w - z‖ ^ 2)
  have hR0 : 0 < R := hs.trans_le hR.1
  set y := ‖w - z‖ ^ 2
  have : 0 ≤ y := sq_nonneg _
  set c1 := smoothCutoff (1 / 2) (5 / 8) (R / δ)
  set c2 := deriv (smoothCutoff (1 / 2) (5 / 8)) (R / δ)
  have h1 : |a * c1 / (2 * R)| ≤ a / (2 * s) := by
    rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos (show 0 < 2 * R by positivity)]
    exact div_le_div₀ ha (mul_le_of_le_one_right ha (abs_cutoff_le_one _)) (by positivity)
      (by linarith [hR.1])
  have h2 : |y * (a * (c2 / (4 * R ^ 2 * δ) - c1 / (4 * R ^ 3)))| ≤
      a * (B / (4 * δ) + 1 / (4 * s)) := by
    have e2 : y * (a * (c2 / (4 * R ^ 2 * δ) - c1 / (4 * R ^ 3))) =
        a * (y / R ^ 2) * (c2 / (4 * δ) - c1 / (4 * R)) := by
      field_simp
    rw [e2, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (show 0 ≤ y / R ^ 2 by positivity)]
    refine mul_le_mul (mul_le_of_le_one_right ha ((div_le_one (by positivity)).2 hyR))
      ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) ha
    · rw [abs_div, abs_of_pos (show 0 < 4 * δ by positivity)]
      exact div_le_div_of_nonneg_right (hB _) (by positivity)
    · rw [abs_div, abs_of_pos (show 0 < 4 * R by positivity)]
      exact div_le_div₀ zero_le_one (abs_cutoff_le_one _) (by positivity) (by linarith [hR.1])
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The weight `ψ`: it is of size `√t δ` off the disc `D(z; 3δ/4)`, bounded on `D(z; 1/√t)`, and
its derivatives are small compared with `t`. -/
private theorem exists_damping {κ : ℝ} (hκ : 0 < κ) : ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, 0 < t →
    ∀ (z : ℂ) (δ : ℝ), 4 / √t ≤ δ → ∃ (ψ : ℂ → ℝ) (m : ℝ), ContDiff ℝ 2 ψ ∧
      (∀ w ∉ closedBall z (3 / 4 * δ), ψ w = m) ∧ (∀ w, ‖dbar (cplx ψ) w‖ ^ 2 ≤ κ * t) ∧
      (∀ w, |ddbar ψ w| ≤ κ * t) ∧ k * √t * δ ≤ m ∧ ∀ w, dist w z ≤ 1 / √t → ψ w ≤ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_deriv_cutoff_le
  set k := min 1 (min κ (4 * κ / (B + 3)))
  have hk0 : 0 < k := lt_min one_pos (lt_min hκ (by positivity))
  have hk1 : k ≤ 1 := min_le_left _ _
  have hkκ : k ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hkB : k * (B + 3) ≤ 4 * κ := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨k / 2, by positivity, fun t ht z δ hδ4 ↦ ?_⟩
  set s := 1 / √t with hs
  have hst : √t = 1 / s := by rw [hs, one_div_one_div]
  have hs0 : 0 < s := by rw [hs]; have := Real.sqrt_pos.2 ht; positivity
  have ht' : t = 1 / s ^ 2 := by rw [hs, div_pow, one_pow, Real.sq_sqrt ht.le, one_div_one_div]
  have hsδ : 4 * s ≤ δ := by rw [hs, mul_one_div]; exact hδ4
  have hδ : 0 < δ := by linarith
  set a := k * √t with ha
  have ha0 : 0 < a := by rw [ha]; have := Real.sqrt_pos.2 ht; positivity
  set G : ℝ → ℝ := fun y ↦ a * δ * ramp (√(s ^ 2 + y) / δ) with hG
  have hpos (w : ℂ) : 0 < s ^ 2 + ‖w‖ ^ 2 := by positivity
  have hGc (w : ℂ) : ContDiffAt ℝ 2 G (‖w‖ ^ 2) := (deriv_profile (a := a) hδ (hpos w)).1
  have hF : ContDiff ℝ 2 fun w : ℂ ↦ G (‖w‖ ^ 2) :=
    contDiff_iff_contDiffAt.2 fun w ↦
      ContDiffAt.comp w (f := fun w : ℂ ↦ ‖w‖ ^ 2) (hGc w) (contDiff_norm_sq ℝ).contDiffAt
  have hR (w : ℂ) : s ≤ √(s ^ 2 + ‖w‖ ^ 2) ∧ ‖w‖ ≤ √(s ^ 2 + ‖w‖ ^ 2) :=
    ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩
  refine ⟨fun w ↦ G (‖w - z‖ ^ 2), a * δ * ramp (5 / 8), hF.comp (contDiff_id.sub contDiff_const),
    fun w hw ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm, not_le] at hw
    have h : 5 / 8 ≤ √(s ^ 2 + ‖w - z‖ ^ 2) / δ := by
      rw [le_div_iff₀ hδ]
      linarith [(hR (w - z)).2]
    simp only [hG, ramp_of_ge h]
  · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_dbar_profile_le ha0.le hδ hs0 z w) 2).trans ?_
    rw [ha, div_pow, mul_pow, Real.sq_sqrt ht.le]
    have hk2 : k ^ 2 ≤ κ := (sq_le hk0.le hk1).trans hkκ
    nlinarith [mul_le_mul_of_nonneg_right hk2 ht.le, mul_nonneg (sq_nonneg k) ht.le]
  · refine (abs_ddbar_profile_le ha0.le hδ hs0 hB z w).trans ?_
    have hBδ : B / (4 * δ) ≤ B / (4 * s) :=
      div_le_div_of_nonneg_left hB0.le (by positivity) (by linarith)
    refine (show _ ≤ a / (2 * s) + a * (B / (4 * s) + 1 / (4 * s)) by gcongr).trans ?_
    have e3 : a / (2 * s) + a * (B / (4 * s) + 1 / (4 * s)) = k * (B + 3) / 4 * t := by
      rw [ha, hst, ht']
      field_simp
      ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right (by linarith) ht.le
  · have h := mul_le_mul_of_nonneg_left half_le_ramp (mul_nonneg ha0.le hδ.le)
    refine le_trans (le_of_eq ?_) h
    rw [ha]
    ring
  · rw [dist_eq_norm] at hw
    have hR2 : √(s ^ 2 + ‖w - z‖ ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]
    calc G (‖w - z‖ ^ 2) ≤ a * δ * (√(s ^ 2 + ‖w - z‖ ^ 2) / δ) :=
          mul_le_mul_of_nonneg_left (ramp_le (by positivity)) (by positivity)
      _ = a * √(s ^ 2 + ‖w - z‖ ^ 2) := by field_simp
      _ ≤ a * (2 * s) := by gcongr
      _ = 2 * k := by rw [ha, hst]; field_simp
      _ ≤ 2 := by linarith

/-! ### The function whose projection is the kernel -/

/-- The function `g = e^{-tQ(z)/2} conj(e^{-tH_z}) β e^{tQ}`. -/
private noncomputable def peak (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) (β : ℂ → ℝ) (w : ℂ) : ℂ :=
  (Real.exp (-(t * finitePart Q z / 2)) : ℂ) * (cplx β w *
    Complex.exp ((t : ℂ) * (cplx (finitePart Q) w - conj (holPart Q z w))))

private theorem norm_peak {t : ℝ} {z w : ℂ} {β : ℂ → ℝ} (hβ : 0 ≤ β w) :
    ‖peak Q t z β w‖ = Real.exp (-(t * finitePart Q z / 2)) *
      (β w * Real.exp (t * (finitePart Q w - (holPart Q z w).re))) := by
  rw [peak, norm_mul, norm_mul, cplx_apply, cplx_apply, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg hβ, Complex.norm_exp,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.conj_re]

private theorem differentiable_holPart (z : ℂ) : Differentiable ℂ (holPart Q z) := by
  unfold holPart
  fun_prop

private theorem deriv_holPart (z w : ℂ) : deriv (holPart Q z) w =
    dz (cplx (finitePart Q)) z + dz (dz (cplx (finitePart Q))) z * (w - z) := by
  have h := (hasDerivAt_id w).sub_const z
  have h2 := (h.const_mul (dz (cplx (finitePart Q)) z)).add
    ((h.fun_pow 2).const_mul (dz (dz (cplx (finitePart Q))) z / 2))
  refine h2.deriv.trans ?_
  simp
  ring

private theorem dbar_peak {t : ℝ} {z w : ℂ} {β : ℂ → ℝ} (hβ : DifferentiableAt ℝ β w)
    (hq : DifferentiableAt ℝ (finitePart Q) w) :
    dbar (peak Q t z β) w = (Real.exp (-(t * finitePart Q z / 2)) : ℂ) *
      (Complex.exp ((t : ℂ) * (cplx (finitePart Q) w - conj (holPart Q z w))) *
        (dbar (cplx β) w + cplx β w * ((t : ℂ) *
          conj (dz (cplx (finitePart Q)) w - deriv (holPart Q z) w)))) := by
  have hH : DifferentiableAt ℝ (holPart Q z) w :=
    (differentiable_holPart z w).restrictScalars ℝ
  have hcH : DifferentiableAt ℝ (fun w ↦ conj (holPart Q z w)) w := hH.conj_comp
  have hcq : DifferentiableAt ℝ (cplx (finitePart Q)) w :=
    Complex.ofRealCLM.differentiableAt.comp w hq
  have hcβ : DifferentiableAt ℝ (cplx β) w := Complex.ofRealCLM.differentiableAt.comp w hβ
  have he : DifferentiableAt ℝ (fun w ↦ (t : ℂ) *
      (cplx (finitePart Q) w - conj (holPart Q z w))) w := (hcq.sub hcH).const_mul _
  have h1 : dbar (fun w ↦ (t : ℂ) * (cplx (finitePart Q) w - conj (holPart Q z w))) w =
      (t : ℂ) * conj (dz (cplx (finitePart Q)) w - deriv (holPart Q z) w) := by
    have e1 : dbar (fun w ↦ cplx (finitePart Q) w - conj (holPart Q z w)) w =
        dbar (cplx (finitePart Q)) w - dbar (fun w ↦ conj (holPart Q z w)) w :=
      dbar_sub hcq hcH
    rw [dbar_const_mul, e1, dbar_conj, dz_eq_deriv (differentiable_holPart z w),
      dbar_cplx_eq_conj_dz, ← map_sub]
  have h2 : dbar (fun w ↦ cplx β w * Complex.exp ((t : ℂ) *
        (cplx (finitePart Q) w - conj (holPart Q z w)))) w =
      Complex.exp ((t : ℂ) * (cplx (finitePart Q) w - conj (holPart Q z w))) *
        (dbar (cplx β) w + cplx β w * ((t : ℂ) *
          conj (dz (cplx (finitePart Q)) w - deriv (holPart Q z) w))) := by
    have e2 := dbar_mul hcβ he.cexp
    refine e2.trans ?_
    rw [dbar_cexp he, h1]
    ring
  have e3 : peak Q t z β = fun w ↦ (Real.exp (-(t * finitePart Q z / 2)) : ℂ) *
      (cplx β w * Complex.exp ((t : ℂ) * (cplx (finitePart Q) w - conj (holPart Q z w)))) := rfl
  rw [e3, dbar_const_mul, h2]

/-- Taylor's formula for `∂Q - ∂H_z`. -/
private theorem norm_dz_sub_deriv_le {K s : ℝ} {z w : ℂ} (hK : 0 ≤ K) (h0 : 0 ≤ lap Q z)
    (hlap : lap Q z ≤ K) (hd1 : dist w z ≤ 1) (hw : dist w z ≤ s)
    (h : ‖dz (cplx (finitePart Q)) w - dz (cplx (finitePart Q)) z -
      dz (dz (cplx (finitePart Q))) z * (w - z) - lap Q z * conj (w - z)‖ ≤ K * dist w z ^ 2) :
    ‖dz (cplx (finitePart Q)) w - deriv (holPart Q z) w‖ ≤ 2 * K * s := by
  set u := dz (cplx (finitePart Q)) w - deriv (holPart Q z) w with hu
  set v : ℂ := (lap Q z : ℂ) * conj (w - z) with hv
  have h2 : ‖u - v‖ ≤ K * dist w z ^ 2 := by
    refine le_of_eq_of_le (congrArg _ ?_) h
    rw [hu, hv, deriv_holPart]
    ring
  have h3 : ‖v‖ ≤ K * dist w z := by
    rw [hv, norm_mul, Complex.norm_real, RCLike.norm_conj, ← dist_eq_norm, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right hlap dist_nonneg
  calc ‖u‖ ≤ ‖u - v‖ + ‖v‖ := norm_le_norm_sub_add u v
    _ ≤ K * dist w z + K * dist w z := by
      refine add_le_add (h2.trans ?_) h3
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one dist_nonneg hd1 two_ne_zero) hK
    _ ≤ 2 * K * s := by nlinarith [mul_le_mul_of_nonneg_left hw hK]

/-- The exponents in `|∂̄g|² e^{-tQ}`. -/
private theorem sq_exp_mul_exp (t p q h N : ℝ) :
    (Real.exp (-(t * p / 2)) * (Real.exp (t * (q - h)) * N)) ^ 2 * Real.exp (-(t * q)) =
      N ^ 2 * Real.exp (t * (q - p - 2 * h)) := by
  simp only [mul_pow, ← Real.exp_natCast_mul]
  rw [show t * (q - p - 2 * h) =
    (2 : ℕ) * -(t * p / 2) + (2 : ℕ) * (t * (q - h)) + -(t * q) by push_cast; ring,
    Real.exp_add, Real.exp_add]
  ring

/-- The sizes of `g` and `∂̄g`. -/
private theorem peak_bounds (hQ : IsAdmissible Q) (B : ℝ) (hB : 0 < B) : ∃ r C : ℝ, 0 < r ∧
    0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ z ∈ droplet Q, 1 / √t ≤ r → ∀ β : ℂ → ℝ, ContDiff ℝ 1 β →
      (∀ w, 0 ≤ β w ∧ β w ≤ B / (1 / √t) ^ 2) →
      (∀ w, ‖dbar (cplx β) w‖ ≤ B / (1 / √t) ^ 3) → (∀ w, 1 / √t ≤ dist w z → β w = 0) →
      ContDiff ℝ 1 (peak Q t z β) ∧ (∀ w, β w ≠ 0 → Q w ≠ ⊤) ∧
      tsupport (peak Q t z β) ⊆ closedBall z (1 / √t) ∧
      ∀ w ∈ closedBall z (1 / √t), ‖dbar (peak Q t z β) w‖ ^ 2 * expWeight Q t w ≤ C * t ^ 3 := by
  obtain ⟨r₀, c₀, K, hr₀, hr₁, hc₀, hK, hq, hb, hT⟩ := hQ.exists_local_bounds
  set D := B + B * (2 * K) with hD
  refine ⟨r₀, D ^ 2 * Real.exp (2 * K), hr₀, by positivity,
    fun t ht z hz hsr β hβ hβ0 hβd hβs ↦ ?_⟩
  set s := 1 / √t with hs
  have ht0 : 0 < t := one_pos.trans_le ht
  have hs0 : 0 < s := by rw [hs]; have := Real.sqrt_pos.2 ht0; positivity
  have hst : t = 1 / s ^ 2 := by rw [hs, div_pow, one_pow, Real.sq_sqrt ht0.le, one_div_one_div]
  have hnear (w : ℂ) (hw : dist w z < 2 * r₀) : w ∈ thickening (4 * r₀) (droplet Q) :=
    mem_thickening_iff.2 ⟨z, hz, by linarith⟩
  have hqc (w : ℂ) (hw : dist w z < 2 * r₀) : ContDiffAt ℝ 3 (finitePart Q) w :=
    hq.contDiffAt (isOpen_thickening.mem_nhds (hnear w hw))
  have hsupp : tsupport (peak Q t z β) ⊆ closedBall z s := by
    refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
    by_contra h
    rw [mem_closedBall, not_le] at h
    exact hw (by simp [peak, cplx_apply, hβs w h.le])
  refine ⟨contDiff_iff_contDiffAt.2 fun w ↦ ?_, fun w hw ↦ ?_, hsupp, fun w hw ↦ ?_⟩
  · by_cases hw : dist w z < 2 * r₀
    · have hH : ContDiffAt ℝ 1 (holPart Q z) w :=
        ((differentiable_holPart z).contDiff.restrict_scalars ℝ).contDiffAt
      exact contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp w hβ.contDiffAt).mul
        (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
          ((hqc w hw).of_le (by norm_num))).sub
          (Complex.conjCLE.contDiff.contDiffAt.comp w hH))).cexp)
    · have h : w ∉ tsupport (peak Q t z β) := fun h ↦ by
        have := mem_closedBall.1 (hsupp h)
        exact hw (by linarith)
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 h)
  · have h : dist w z < s := not_le.1 fun h ↦ hw (hβs w h)
    exact (hb w (hnear w (by linarith))).1
  rw [mem_closedBall] at hw
  have hw2 : dist w z < 2 * r₀ := by linarith
  have hQw : Q w ≠ ⊤ := (hb w (hnear w hw2)).1
  obtain ⟨-, -, hTq, hTd, -⟩ := hT z (self_subset_cthickening _ hz) w (mem_closedBall.2
    (hw.trans hsr))
  have hlap := (hb z (mem_thickening_iff.2 ⟨z, hz, by rw [dist_self]; positivity⟩)).2.2
  have hd1 : dist w z ≤ 1 := hw.trans (hsr.trans hr₁)
  -- Taylor's formula
  have h1 := norm_dz_sub_deriv_le hK.le (hc₀.le.trans hlap.1) hlap.2 hd1 hw hTd
  have h4 : t * (finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re) ≤ 2 * K := by
    have h5 := (abs_le.1 hTq).2
    have h6 : lap Q z * dist w z ^ 2 ≤ K * s ^ 2 :=
      mul_le_mul hlap.2 (pow_le_pow_left₀ dist_nonneg hw 2) (by positivity) hK.le
    have h7 : K * dist w z ^ 3 ≤ K * s ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      exact (pow_le_pow_of_le_one dist_nonneg hd1 (by norm_num)).trans
        (pow_le_pow_left₀ dist_nonneg hw 2)
    calc t * (finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re)
        ≤ t * (2 * K * s ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ = 2 * K := by rw [hst]; field_simp
  have h8 : ‖dbar (cplx β) w + cplx β w * ((t : ℂ) *
      conj (dz (cplx (finitePart Q)) w - deriv (holPart Q z) w))‖ ≤ D / s ^ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, cplx_apply, Complex.norm_real, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (hβ0 w).1, Real.norm_of_nonneg ht0.le, hD, add_div]
    refine add_le_add (hβd w) ?_
    calc β w * (t * ‖dz (cplx (finitePart Q)) w - deriv (holPart Q z) w‖)
        ≤ B / s ^ 2 * (t * (2 * K * s)) := by
          gcongr
          exact (hβ0 w).2
      _ = B * (2 * K) / s ^ 3 := by rw [hst]; field_simp
  have hdq : DifferentiableAt ℝ (finitePart Q) w := (hqc w hw2).differentiableAt (by norm_num)
  rw [dbar_peak (hβ.differentiable one_ne_zero w) hdq, expWeight, ite_eq_right hQw, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_exp,
    Complex.re_ofReal_mul, Complex.sub_re, cplx_apply, Complex.ofReal_re, Complex.conj_re]
  set N := ‖dbar (cplx β) w + cplx β w * ((t : ℂ) *
    conj (dz (cplx (finitePart Q)) w - deriv (holPart Q z) w))‖
  rw [sq_exp_mul_exp]
  have e2 : (D / s ^ 3) ^ 2 = D ^ 2 * t ^ 3 := by rw [hst]; field_simp
  calc N ^ 2 * Real.exp (t * (finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re))
      ≤ (D / s ^ 3) ^ 2 * Real.exp (2 * K) := by gcongr
    _ = D ^ 2 * Real.exp (2 * K) * t ^ 3 := by rw [e2]; ring

/-- The projection of `g e^{-tQ/2}` is the kernel `𝐊ₜ(·, z)`. -/
private theorem ip_peak (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : Q z ≠ ⊤)
    {β : ℂ → ℝ} (hβQ : ∀ w, β w ≠ 0 → Q w ≠ ⊤)
    (hmv : ∀ F : ℂ → ℂ, Differentiable ℂ F → ∫ w, F w * (β w : ℂ) ∂areaMeasure = F z) (x : ℂ) :
    ip areaMeasure (fun w ↦ peak Q t z β w * (expWeight Q (t / 2) w : ℂ))
      (fun w ↦ corrKernel Q t w x) = corrKernel Q t x z := by
  have hH := hQ.isL2Space_weightedPoly ht
  have key : ∀ f ∈ weightedPoly Q t,
      ip areaMeasure (fun w ↦ peak Q t z β w * (expWeight Q (t / 2) w : ℂ)) f = conj (f z) := by
    intro f hf
    obtain ⟨p, -, rfl⟩ := Submodule.mem_map.1 hf
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ip]
    set F : ℂ → ℂ := fun w ↦ p.eval w * Complex.exp (-((t : ℂ) * holPart Q z w)) with hF
    have hFd : Differentiable ℂ F :=
      p.differentiable.mul ((differentiable_holPart z).const_mul _).neg.cexp
    have e (w : ℂ) : peak Q t z β w * (expWeight Q (t / 2) w : ℂ) *
        conj (p.eval w * (expWeight Q (t / 2) w : ℂ)) =
        (Real.exp (-(t * finitePart Q z / 2)) : ℂ) * conj (F w * (β w : ℂ)) := by
      by_cases hw : β w = 0
      · simp [peak, cplx_apply, hw]
      have hQw := hβQ w hw
      have he : Complex.exp ((t : ℂ) * ((finitePart Q w : ℂ) - conj (holPart Q z w))) *
          (Real.exp (-(t / 2 * finitePart Q w)) : ℂ) *
          (Real.exp (-(t / 2 * finitePart Q w)) : ℂ) =
          conj (Complex.exp (-((t : ℂ) * holPart Q z w))) := by
        rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [map_neg, map_mul, Complex.conj_ofReal]
        push_cast
        ring
      rw [peak, expWeight, ite_eq_right hQw, cplx_apply, cplx_apply]
      simp only [hF, map_mul, Complex.conj_ofReal, ← he]
      ring
    simp_rw [e]
    have h0 : holPart Q z z = 0 := by simp [holPart]
    rw [integral_const_mul, integral_conj, hmv F hFd]
    simp only [hF, h0, mul_zero, neg_zero, Complex.exp_zero, mul_one, map_mul,
      Complex.conj_ofReal, expWeight, ite_eq_right hz]
    rw [mul_comm, show t / 2 * finitePart Q z = t * finitePart Q z / 2 by ring]
  exact (key _ (hH.kernel_mem x)).trans (hH.conj_kernel z x)

/-! ### The `L²` estimate -/

/-- On the droplet `Q` is finite and equal to `Q̂`. -/
theorem finitePart_eq_of_mem_droplet {z : ℂ} (hz : z ∈ droplet Q) :
    Q z ≠ ⊤ ∧ finitePart Q z = equilibriumPotential Q z := by
  have h : Q z = (equilibriumPotential Q z : WithTop ℝ) := hz
  exact ⟨h ▸ WithTop.coe_ne_top, by rw [finitePart, h, WithTop.untopD_coe]⟩

/-- The factor `e^{-t(Q - Q̂)}` is `1` on the droplet. -/
theorem gapWeight_of_mem_droplet (t : ℝ) {z : ℂ} (hz : z ∈ droplet Q) :
    gapWeight Q t z = 1 := by
  obtain ⟨h1, h2⟩ := finitePart_eq_of_mem_droplet hz
  rw [gapWeight, ite_eq_right h1, h2, sub_self, mul_zero, neg_zero, Real.exp_zero]

/-- The total mass of `|𝐊ₜ(z, ·)|²` is at most `C t` for `z` in the droplet. -/
private theorem exists_integral_norm_corrKernel_sq_le (hQ : IsAdmissible Q) : ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ z ∈ droplet Q,
      Integrable (fun w ↦ ‖corrKernel Q t z w‖ ^ 2) areaMeasure ∧
      ∫ w, ‖corrKernel Q t z w‖ ^ 2 ∂areaMeasure ≤ C * t := by
  obtain ⟨C, hC, h⟩ := hQ.lemma2_10_i one_pos
  refine ⟨C, hC, fun t ht z hz ↦ ?_⟩
  have hH := hQ.isL2Space_weightedPoly (one_pos.trans_le ht)
  have hsymm : (fun w ↦ ‖corrKernel Q t z w‖ ^ 2) = fun w ↦ ‖corrKernel Q t w z‖ ^ 2 := by
    funext w
    rw [corrKernel, corrKernel, ← hH.conj_kernel w z, RCLike.norm_conj]
  refine ⟨hsymm ▸ (hH.memLp _ (hH.kernel_mem z)).integrable_norm_pow two_ne_zero, ?_⟩
  have h1 := h t ht z z
  rw [gapWeight_of_mem_droplet _ hz, mul_one, mul_one] at h1
  refine le_trans (le_of_eq ?_) h1
  have h2 := congrArg norm (hH.integral_norm_kernel_sq z)
  rwa [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun w ↦ by positivity)] at h2

/-- A function bounded by `M` on a disc of radius `s` and vanishing off it has integral at most
`M s²`. -/
private theorem integral_le_of_le_on_closedBall {F : ℂ → ℝ} {z : ℂ} {s M : ℝ} (hs : 0 ≤ s)
    (h0 : ∀ w, 0 ≤ F w) (h : ∀ w ∈ closedBall z s, F w ≤ M)
    (hout : ∀ w ∉ closedBall z s, F w = 0) : ∫ w, F w ∂areaMeasure ≤ M * s ^ 2 := by
  have hvol : areaMeasure (closedBall z s) = ENNReal.ofReal (s ^ 2) := by
    rw [areaMeasure, smul_apply, Complex.volume_closedBall, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_pow hs,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hint : Integrable ((closedBall z s).indicator fun _ ↦ M) areaMeasure :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
  refine (integral_mono_of_nonneg (ae_of_all _ h0) hint (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
  · by_cases hw : w ∈ closedBall z s
    · rw [indicator_of_mem hw]
      exact h w hw
    · rw [indicator_of_notMem hw, hout w hw]
  rw [integral_indicator_const _ measurableSet_closedBall, measureReal_def, hvol,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]

/-- The `L²` estimate on a large disc, `1/√t ≤ r/8`. -/
private theorem exists_setIntegral_large (hQ : IsAdmissible Q) : ∃ r₁ A c C : ℝ, 0 < r₁ ∧
    0 < A ∧ 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ z ∈ droplet Q, ∀ r : ℝ,
      r ≤ infDist z (droplet Q)ᶜ → 1 / √t ≤ r₁ → 8 ≤ √t * r → A ≤ √t * r →
      ∫ w in (ball z r)ᶜ, ‖corrKernel Q t z w‖ ^ 2 ∂areaMeasure ≤
        C * t * Real.exp (-(c * √t * r)) := by
  obtain ⟨A, κ, CP, hA, hκ, hCP, hP⟩ := hQ.exists_projection_estimate
  obtain ⟨B, hB, hbump⟩ := exists_bump
  obtain ⟨r₁, CB, hr₁, hCB, hpeak⟩ := peak_bounds hQ B hB
  obtain ⟨k, hk, hdamp⟩ := exists_damping hκ
  refine ⟨r₁, 2 * √A, k / 2, CP * (CB * Real.exp 2), hr₁, by have := Real.sqrt_pos.2 hA; positivity,
    by positivity, by positivity, fun t ht z hz r hr hsr h8 hAr ↦ ?_⟩
  set s := 1 / √t with hs
  have ht0 : 0 < t := one_pos.trans_le ht
  have hsq := Real.sqrt_pos.2 ht0
  have hs0 : 0 < s := by positivity
  have hst : s ^ 2 = 1 / t := by rw [hs, div_pow, one_pow, Real.sq_sqrt ht0.le]
  have h8s : 8 * s ≤ r := by
    rw [hs, mul_one_div, div_le_iff₀ hsq]
    linarith
  have hr0 : 0 < r := by linarith
  set δ := r / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hsub : closedBall z δ ⊆ droplet Q :=
    (closedBall_subset_ball (by linarith)).trans
      ((ball_subset_ball hr).trans ball_infDist_compl_subset)
  have htδ : A ≤ t * δ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hAr 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt ht0.le] at h
    rw [hδ]
    linarith
  obtain ⟨β, hβ, hβ0, hβd, hβs, hmv⟩ := hbump s hs0 z
  obtain ⟨hgc, hβQ, hgs, hgd⟩ := hpeak t ht z hz hsr β hβ hβ0 hβd hβs
  obtain ⟨ψ, m, hψ, hψm, hψ1, hψ2, hkm, hψs⟩ := hdamp t ht0 z δ (by
    rw [div_eq_mul_one_div, ← hs]; linarith)
  have hgs' : tsupport (peak Q t z β) ⊆ closedBall z (3 / 4 * δ) :=
    hgs.trans (closedBall_subset_closedBall (by linarith))
  have hP' := hP t ht z δ hδ0 hsub htδ _ hgc hgs' ψ m hψ hψm hψ1 hψ2
  simp only [ip_peak hQ ht0 (finitePart_eq_of_mem_droplet hz).1 hβQ hmv] at hP'
  obtain ⟨hint, hle⟩ := hP'
  -- the right hand side
  have hR : ∫ w, ‖dbar (peak Q t z β) w‖ ^ 2 * expWeight Q t w * Real.exp (ψ w) ∂areaMeasure ≤
      CB * t ^ 3 * Real.exp 2 * s ^ 2 := by
    refine integral_le_of_le_on_closedBall (z := z) hs0.le (fun w ↦ ?_) (fun w hw ↦ ?_)
      fun w hw ↦ ?_
    · have : 0 ≤ expWeight Q t w := by
        unfold expWeight
        split_ifs
        exacts [le_rfl, Real.exp_nonneg _]
      positivity
    · exact mul_le_mul (hgd w hw) (Real.exp_le_exp.2 (hψs w (mem_closedBall.1 hw)))
        (Real.exp_nonneg _) (by positivity)
    · rw [dbar_eq_zero_of_notMem_tsupport fun h ↦ hw (hgs h)]
      simp
  -- the left hand side
  have hL : (∫ w in (ball z r)ᶜ, ‖corrKernel Q t z w‖ ^ 2 ∂areaMeasure) * Real.exp m ≤
      CP / t * (CB * t ^ 3 * Real.exp 2 * s ^ 2) := by
    refine le_trans ?_ (hle.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
    rw [← integral_mul_const]
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_ball.compl fun w hw ↦ ?_))
      (setIntegral_le_integral hint (ae_of_all _ fun w ↦ by positivity))
    rw [mem_compl_iff, mem_ball, not_lt] at hw
    have hβw : β w = 0 := hβs w (by linarith)
    have hψw : ψ w = m := hψm w (by rw [mem_closedBall, not_le]; linarith)
    have hsymm : ‖corrKernel Q t z w‖ = ‖corrKernel Q t w z‖ := by
      have hH := hQ.isL2Space_weightedPoly ht0
      rw [corrKernel, corrKernel, ← hH.conj_kernel w z, RCLike.norm_conj]
    have hg0 : peak Q t z β w = 0 := by simp [peak, cplx_apply, hβw]
    simp only [hg0, zero_mul, zero_sub, norm_neg, hψw, hsymm]
  have hm : k / 2 * √t * r ≤ m := le_trans (le_of_eq (by rw [hδ]; ring)) hkm
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hm) (integral_nonneg fun w ↦
    by positivity)).trans (hL.trans (le_of_eq ?_))
  rw [hst]
  field_simp

/-- Off-diagonal damping in `L²`. -/
theorem exists_setIntegral_norm_corrKernel_sq_le (hQ : IsAdmissible Q) : ∃ c C : ℝ, 0 < c ∧
    0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ z ∈ droplet Q, ∀ r : ℝ, 0 ≤ r → r ≤ infDist z (droplet Q)ᶜ →
      ∫ w in (ball z r)ᶜ, ‖corrKernel Q t z w‖ ^ 2 ∂areaMeasure ≤
        C * t * Real.exp (-(c * √t * r)) := by
  obtain ⟨r₁, A, c, C, hr₁, -, hc, hC, hlarge⟩ := exists_setIntegral_large hQ
  obtain ⟨C₁, hC₁, htot⟩ := exists_integral_norm_corrKernel_sq_le hQ
  obtain ⟨M, hM⟩ := hQ.isBounded_droplet.subset_closedBall 0
  set A' := max (max (2 * M / r₁) A) 8
  refine ⟨c, max C (C₁ * Real.exp (c * A')), hc, lt_max_of_lt_left hC,
    fun t ht z hz r _ hr ↦ ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hsq := Real.sqrt_pos.2 ht0
  rcases le_or_gt (√t * r) A' with h | h
  · obtain ⟨hint, hle⟩ := htot t ht z hz
    refine (setIntegral_le_integral hint (ae_of_all _ fun w ↦ by positivity)).trans
      (hle.trans ?_)
    have h1 : 1 ≤ Real.exp (c * A') * Real.exp (-(c * √t * r)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, mul_assoc]
      linarith [mul_le_mul_of_nonneg_left h hc.le]
    calc C₁ * t ≤ C₁ * t * (Real.exp (c * A') * Real.exp (-(c * √t * r))) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = C₁ * Real.exp (c * A') * t * Real.exp (-(c * √t * r)) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _
  have h8 : 8 ≤ √t * r := (le_max_right _ _).trans h.le
  have hr' : 0 < r := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h8) hsq.le
  -- a disc contained in the droplet has radius at most that of the droplet
  have hrM : r ≤ 2 * M := by
    refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    rcases lt_or_ge x 0 with hx0 | hx0
    · have h0 := mem_closedBall_zero_iff.1 (hM hz)
      linarith [norm_nonneg z]
    have hmem : z + (x : ℂ) ∈ droplet Q := by
      refine ball_infDist_compl_subset (ball_subset_ball hr (mem_ball.2 ?_))
      rwa [dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg hx0]
    have h1 := mem_closedBall_zero_iff.1 (hM hmem)
    have h2 := mem_closedBall_zero_iff.1 (hM hz)
    have h3 := norm_sub_le (z + (x : ℂ)) z
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hx0] at h3
    linarith
  have hs : 1 / √t ≤ r₁ := by
    have h1 : 2 * M / r₁ ≤ √t * r := ((le_max_left _ _).trans (le_max_left _ _)).trans h.le
    rw [div_le_iff₀ hr₁] at h1
    have h2 : r * 1 ≤ r * (√t * r₁) := by
      nlinarith [hrM]
    rw [div_le_iff₀ hsq, mul_comm]
    exact le_of_mul_le_mul_left h2 hr'
  refine (hlarge t ht z hz r hr hs h8 (((le_max_right _ _).trans (le_max_left _ _)).trans
    h.le)).trans ?_
  gcongr
  exact le_max_left _ _

end WeightedFekete.IsAdmissible

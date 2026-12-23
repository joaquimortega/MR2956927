/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.BoundaryKernel
public import WeightedFekete.Density
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The Ginibre potential near the boundary of the disc

Sections 8.2 and 8.3: the limit of the correlation kernel (Lemma 8.2), the trace estimates near the
boundary and Lemma 2.6. The properties of the limit kernel `𝐅` are in
`WeightedFekete.BoundaryKernel`.

## Implementation notes

* In Lemma 8.2 the lower bound of `T_t(1 - M/√t)`, the Poisson sum at `t - M √t`, is Chernoff's
  bound `1 - e^{-M²/2}` instead of Chebyshev's bound `1 - 2/M²`.
* The convergence of the kernel is stated along an arbitrary filter with moving points; this gives
  both the local uniform convergence of Lemma 8.2 and the limits of the traces.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ComplexConjugate ENNReal Topology

namespace WeightedFekete

/-! ### The limit of the correlation kernel -/

/-- `e^{-x} ∑_{k ≤ m} x^k / k!`. -/
private noncomputable def expTail (m : ℕ) (x : ℂ) : ℂ :=
  Complex.exp (-x) * ∑ k ∈ Finset.range (m + 1), x ^ k / (m.factorial : ℂ) ^ 0 / (k.factorial : ℂ)

private lemma hasDerivAt_expTail (m : ℕ) (x : ℂ) :
    HasDerivAt (expTail m) (-(Complex.exp (-x) * (x ^ m / (m.factorial : ℂ)))) x := by
  have he : HasDerivAt (fun x : ℂ ↦ Complex.exp (-x)) (-Complex.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).cexp
  unfold expTail
  simp only [pow_zero, div_one]
  induction m with
  | zero => simpa using he
  | succ m ih =>
    have h1 : HasDerivAt (fun x : ℂ ↦ x ^ (m + 1) / ((m + 1).factorial : ℂ))
        (x ^ m / (m.factorial : ℂ)) x := by
      refine ((hasDerivAt_pow (m + 1) x).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel,
        mul_div_mul_left _ _ (by positivity)]
    have h2 := ih.add (he.mul h1)
    refine (h2.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_deriv (by ring)
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_range_succ _ (m + 1), mul_add]

/-- The Poisson sum with the powers `< t` at the point `t + √t v`. -/
private noncomputable def poisson (t : ℝ) (v : ℂ) : ℂ := expTail (⌈t⌉₊ - 1) (t + √t * v)

private lemma poisson_eq {t : ℝ} (ht : 0 < t) (v : ℂ) : poisson t v =
    Complex.exp (-(t + √t * v)) *
      ∑ k ∈ Finset.range ⌈t⌉₊, (t + √t * v) ^ k / (k.factorial : ℂ) := by
  have h : ⌈t⌉₊ - 1 + 1 = ⌈t⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.2 ht)
  simp only [poisson, expTail, pow_zero, div_one, h]

private lemma continuous_poisson (t : ℝ) : Continuous (poisson t) := by
  unfold poisson expTail
  fun_prop

/-- Stirling's formula in the form needed here. -/
private lemma tendsto_stirling :
    Tendsto (fun t : ℝ ↦ √t * Real.exp (-t) * t ^ (⌈t⌉₊ - 1) / (⌈t⌉₊ - 1).factorial) atTop
      (𝓝 (√(2 * Real.pi))⁻¹) := by
  set m : ℝ → ℕ := fun t ↦ ⌈t⌉₊ - 1
  have hmtop : Tendsto m atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp tendsto_nat_ceil_atTop
  have hmR : Tendsto (fun t ↦ (m t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hmtop
  have hθ : ∀ᶠ t : ℝ in atTop, 0 < t - m t ∧ t - m t ≤ 1 ∧ 0 < (m t : ℝ) := by
    filter_upwards [eventually_gt_atTop 0, hmR.eventually_gt_atTop 0] with t ht hm0
    have h1 : (m t : ℝ) + 1 = ⌈t⌉₊ := by
      exact_mod_cast Nat.sub_add_cancel (Nat.ceil_pos.2 ht)
    exact ⟨by linarith [Nat.ceil_lt_add_one ht.le], by linarith [Nat.le_ceil t], hm0⟩
  have hA : Tendsto (fun t ↦ √(2 * m t * Real.pi) * (m t / Real.exp 1) ^ m t /
      (m t).factorial) atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one (.of_forall fun n : ℕ ↦
      (by positivity : (n.factorial : ℝ) ≠ 0))).1 Stirling.factorial_isEquivalent_stirling.symm
    exact h.comp hmtop
  have hq : Tendsto (fun t ↦ (t - m t) / m t) atTop (𝓝 0) := by
    refine squeeze_zero' (hθ.mono fun t h ↦ div_nonneg h.1.le h.2.2.le)
      (hθ.mono fun t h ↦ ?_) (tendsto_inv_atTop_zero.comp hmR)
    rw [Function.comp_apply, ← one_div]
    exact div_le_div_of_nonneg_right h.2.1 h.2.2.le
  have hB : Tendsto (fun t ↦ √(1 + (t - m t) / m t) * (√(2 * Real.pi))⁻¹) atTop
      (𝓝 (√(2 * Real.pi))⁻¹) := by
    simpa using ((hq.const_add 1).sqrt).mul_const (√(2 * Real.pi))⁻¹
  have hC : Tendsto (fun t ↦ -(t - m t) + m t * Real.log (1 + (t - m t) / m t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [hθ, eventually_gt_atTop 0] with t h ht
    obtain ⟨h0, h1, hm0⟩ := h
    set θ := t - m t
    have htm : (m t : ℝ) + θ = t := by ring
    have hpos : 0 < 1 + θ / m t := by positivity
    have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hm0.le
    have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hpos) hm0.le
    have e1 : (m t : ℝ) * (1 + θ / m t - 1) = θ := by field_simp; ring
    have e2 : (m t : ℝ) * (1 - (1 + θ / m t)⁻¹) = θ - θ ^ 2 / t := by
      have h (k : ℝ) (hk : 0 < k) : k * (1 - (1 + θ / k)⁻¹) = θ - θ ^ 2 / (k + θ) := by
        have : k + θ ≠ 0 := by positivity
        field_simp
        ring
      rw [h _ hm0, htm]
    have e3 : θ ^ 2 / t ≤ t⁻¹ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (pow_le_one₀ h0.le h1) ht.le
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [inv_pos.2 ht]
  have h := (hA.mul hB).mul (Real.continuous_exp.tendsto 0 |>.comp hC)
  rw [one_mul, Real.exp_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hθ, eventually_gt_atTop 0] with t h ht
  obtain ⟨_, -, hm0⟩ := h
  change _ = √t * Real.exp (-t) * t ^ m t / (m t).factorial
  have hq1 : 1 + (t - m t) / m t = t / m t := by field_simp; ring
  have h2 : √(t / m t) * (√(2 * Real.pi))⁻¹ * √(2 * m t * Real.pi) = √t := by
    have h3 : √(2 * m t * Real.pi) = √(m t) * √(2 * Real.pi) := by
      rw [← Real.sqrt_mul hm0.le]
      ring_nf
    have h4 : √(m t : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hm0
    have h5 : √(2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.2 Real.two_pi_pos
    rw [h3, Real.sqrt_div ht.le]
    field_simp
  have h6 : Real.exp (-(t - m t) + m t * Real.log (t / m t)) =
      Real.exp (-t) * Real.exp 1 ^ m t * (t / m t) ^ m t := by
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (div_pos ht hm0), ← Real.exp_natCast_mul,
      mul_one, ← Real.exp_add]
    ring_nf
  rw [Function.comp_apply, hq1, h6, ← h2, div_pow, div_pow]
  field_simp

private lemma tendsto_exp_mul_pow {ι : Type*} {l : Filter ι} {t : ι → ℝ} {v : ι → ℂ} {v₀ : ℂ}
    (ht : Tendsto t l atTop) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i ↦ Complex.exp (-(√(t i) * v i)) * (1 + v i / √(t i)) ^ (⌈t i⌉₊ - 1)) l
      (𝓝 (Complex.exp (-v₀ ^ 2 / 2))) := by
  set m : ι → ℕ := fun i ↦ ⌈t i⌉₊ - 1
  set x : ι → ℂ := fun i ↦ v i / √(t i) with hx
  have hsinv : Tendsto (fun i ↦ (√(t i))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
  have hx0 : Tendsto x l (𝓝 0) := by
    have h := hv.mul (Complex.continuous_ofReal.tendsto _ |>.comp hsinv)
    rw [Complex.ofReal_zero, mul_zero] at h
    refine h.congr fun i ↦ ?_
    simp [hx, div_eq_mul_inv]
  have hθ : ∀ᶠ i in l, 0 < t i ∧ |(m i : ℝ) - t i| ≤ 1 ∧ (m i : ℝ) ≤ t i := by
    filter_upwards [ht.eventually_gt_atTop 0] with i hi
    have h1 : (m i : ℝ) + 1 = ⌈t i⌉₊ := by
      exact_mod_cast Nat.sub_add_cancel (Nat.ceil_pos.2 hi)
    have h2 := Nat.ceil_lt_add_one hi.le
    have h3 := Nat.le_ceil (t i)
    exact ⟨hi, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hd : Tendsto (fun i ↦ ((m i : ℝ) - t i) / √(t i)) l (𝓝 0) := by
    refine squeeze_zero_norm' (hθ.mono fun i h ↦ ?_) hsinv
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← one_div]
    exact div_le_div_of_nonneg_right h.2.1 (Real.sqrt_nonneg _)
  have hq : Tendsto (fun i ↦ (m i : ℝ) / t i) l (𝓝 1) := by
    have h := (hd.mul hsinv).const_add 1
    rw [mul_zero, add_zero] at h
    refine h.congr' (hθ.mono fun i hi ↦ ?_)
    have : √(t i) ≠ 0 := Real.sqrt_ne_zero'.2 hi.1
    have h2 := hi.1.ne'
    rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt hi.1.le]
    field_simp
    ring
  have hsmall : ∀ᶠ i in l, ‖x i‖ < 1 / 2 := by
    have := hx0.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (by norm_num)
  have hR : Tendsto (fun i ↦ (m i : ℂ) * (Complex.log (1 + x i) - (x i - x i ^ 2 / 2))) l
      (𝓝 0) := by
    have hb : Tendsto (fun i ↦ ‖v i‖ ^ 2 * ‖x i‖) l (𝓝 0) := by
      have h := (hv.norm.pow 2).mul hx0.norm
      rwa [norm_zero, mul_zero] at h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hθ, hsmall] with i hi h
    have h1 := Complex.norm_log_sub_logTaylor_le 2 (z := x i) (h.trans (by norm_num))
    have h2 : Complex.logTaylor (2 + 1) (x i) = x i - x i ^ 2 / 2 := by
      simp [Complex.logTaylor, Finset.sum_range_succ]
      ring
    rw [h2] at h1
    have h3 : (1 - ‖x i‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have h4 : t i * ‖x i‖ ^ 2 = ‖v i‖ ^ 2 := by
      rw [hx]
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt hi.1.le]
      rw [mul_div_cancel₀ _ hi.1.ne']
    have h5 : ‖Complex.log (1 + x i) - (x i - x i ^ 2 / 2)‖ ≤ ‖x i‖ ^ 3 := by
      refine h1.trans ?_
      have h6 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (norm_nonneg (x i)) 3)
      push_cast
      linarith [pow_nonneg (norm_nonneg (x i)) 3]
    rw [norm_mul, Complex.norm_natCast, ← h4]
    exact (mul_le_mul hi.2.2 h5 (norm_nonneg _) hi.1.le).trans_eq (by ring)
  have hE : Tendsto (fun i ↦ v i * ((((m i : ℝ) - t i) / √(t i) : ℝ) : ℂ) -
      ((m i / t i : ℝ) : ℂ) * v i ^ 2 / 2 +
      (m i : ℂ) * (Complex.log (1 + x i) - (x i - x i ^ 2 / 2))) l (𝓝 (-v₀ ^ 2 / 2)) := by
    have h := ((hv.mul (Complex.continuous_ofReal.tendsto _ |>.comp hd)).sub
      (((Complex.continuous_ofReal.tendsto _ |>.comp hq).mul (hv.pow 2)).div_const 2)).add hR
    have e : v₀ * ((0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * v₀ ^ 2 / 2 + 0 = -v₀ ^ 2 / 2 := by
      push_cast
      ring
    rw [e] at h
    exact h
  refine (Complex.continuous_exp.tendsto _ |>.comp hE).congr' ?_
  filter_upwards [hθ, hsmall] with i hi h
  have h1 : 1 + x i ≠ 0 := fun h0 ↦ by
    have : x i = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at h
    norm_num at h
  change _ = Complex.exp (-(√(t i) * v i)) * (1 + x i) ^ m i
  conv_rhs => rw [← Complex.exp_log h1, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  rw [Function.comp_apply]
  congr 1
  have h2 : (√(t i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hi.1)
  have h3 : (t i : ℂ) = (√(t i) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hi.1.le]
  simp only [hx, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast, h3]
  field_simp
  ring

/-- The derivative of `v ↦ poisson t v`. -/
private noncomputable def poissonDeriv (t : ℝ) (v : ℂ) : ℂ :=
  -(Complex.exp (-(t + √t * v)) * ((t + √t * v) ^ (⌈t⌉₊ - 1) / ((⌈t⌉₊ - 1).factorial : ℂ))) * √t

private lemma hasDerivAt_poisson (t : ℝ) (v : ℂ) :
    HasDerivAt (poisson t) (poissonDeriv t v) v := by
  have h : HasDerivAt (fun v : ℂ ↦ (t : ℂ) + √t * v) (√t) v := by
    simpa using ((hasDerivAt_id v).const_mul (√t : ℂ)).const_add (t : ℂ)
  exact (hasDerivAt_expTail _ _).comp v h

private lemma tendsto_poissonDeriv {ι : Type*} {l : Filter ι} {t : ι → ℝ} {v : ι → ℂ} {v₀ : ℂ}
    (ht : Tendsto t l atTop) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i ↦ poissonDeriv (t i) (v i)) l
      (𝓝 (-((√(2 * Real.pi) : ℂ)⁻¹ * Complex.exp (-v₀ ^ 2 / 2)))) := by
  have h := ((Complex.continuous_ofReal.tendsto _ |>.comp (tendsto_stirling.comp ht)).mul
    (tendsto_exp_mul_pow ht hv)).neg
  rw [Complex.ofReal_inv] at h
  refine h.congr' ((ht.eventually_gt_atTop 0).mono fun i hi ↦ ?_)
  have h2 : (√(t i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hi)
  have h3 : (t i : ℂ) + √(t i) * v i = t i * (1 + v i / √(t i)) := by
    have h4 : (t i : ℂ) = (√(t i) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hi.le]
    rw [h4]
    field_simp
  simp only [Function.comp_apply, poissonDeriv]
  rw [neg_add, Complex.exp_add]
  conv_rhs => rw [h3, mul_pow]
  push_cast
  ring

/-- The lower tail of the Poisson law (Chernoff's bound). -/
private lemma poisson_tail_le {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hMt : M < √t) :
    0 ≤ 1 - Real.exp (-(t - M * √t)) *
        ∑ k ∈ Finset.range ⌈t⌉₊, (t - M * √t) ^ k / k.factorial ∧
      1 - Real.exp (-(t - M * √t)) *
        ∑ k ∈ Finset.range ⌈t⌉₊, (t - M * √t) ^ k / k.factorial ≤ Real.exp (-M ^ 2 / 2) := by
  set s := √t
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  have hst : s ^ 2 = t := Real.sq_sqrt ht.le
  set x := t - M * s with hx
  have hx0 : 0 < x := by
    have : x = s * (s - M) := by rw [hx, ← hst]; ring
    rw [this]
    exact mul_pos hs0 (by linarith)
  set N := ⌈t⌉₊
  have h1 : ∑ k ∈ Finset.range N, x ^ k / k.factorial ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0.le N
  have hr : 1 ≤ t / x := by
    rw [one_le_div hx0, hx]
    linarith [mul_nonneg hM hs0.le]
  have h2 : Real.exp x - ∑ k ∈ Finset.range N, x ^ k / k.factorial ≤
      ((t / x) ^ N)⁻¹ * Real.exp t := by
    have hlim : Tendsto (fun n ↦ (∑ k ∈ Finset.range n, x ^ k / k.factorial) -
        ∑ k ∈ Finset.range N, x ^ k / k.factorial) atTop
        (𝓝 (Real.exp x - ∑ k ∈ Finset.range N, x ^ k / k.factorial)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact ((NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat).sub_const _
    refine le_of_tendsto hlim ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    rw [← Finset.sum_Ico_eq_sub _ hn, inv_mul_eq_div, le_div_iff₀ (by positivity),
      Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) ((Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
      fun k _ _ ↦ by positivity).trans (Real.sum_le_exp_of_nonneg ht.le n))
    have h3 : x ^ k * (t / x) ^ k = t ^ k := by
      rw [← mul_pow, mul_div_cancel₀ _ hx0.ne']
    rw [div_mul_eq_mul_div, ← h3]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Finset.mem_Ico.1 hk).1)
      (pow_nonneg hx0.le _)
  have hlog : Real.log (x / t) ≤ -(M / s) - (M / s) ^ 2 / 2 := by
    have hy : |M / s| < 1 := by
      rw [abs_of_nonneg (by positivity), div_lt_one hs0]
      exact hMt
    have h := sum_le_hasSum (Finset.range 2) (fun n _ ↦ by positivity)
      (Real.hasSum_pow_div_log_of_abs_lt_one hy)
    have h3 : 1 - M / s = x / t := by
      rw [hx, ← hst]
      field_simp
    rw [h3] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  have h4 : Real.exp (-x) * (((t / x) ^ N)⁻¹ * Real.exp t) ≤ Real.exp (-M ^ 2 / 2) := by
    have h5 : ((t / x) ^ N)⁻¹ = Real.exp (N * Real.log (x / t)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (div_pos hx0 ht), ← inv_pow, inv_div]
    rw [h5, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h6 : Real.log (x / t) ≤ 0 :=
      Real.log_nonpos (div_nonneg hx0.le ht.le)
        ((div_le_one ht).2 (by rw [hx]; linarith [mul_nonneg hM hs0.le]))
    have h7 : (N : ℝ) * Real.log (x / t) ≤ t * Real.log (x / t) :=
      mul_le_mul_of_nonpos_right (Nat.le_ceil t) h6
    have h8 : t * Real.log (x / t) ≤ -(M * s) - M ^ 2 / 2 := by
      refine (mul_le_mul_of_nonneg_left hlog ht.le).trans_eq ?_
      rw [← hst]
      field_simp
    have : -x + t = M * s := by rw [hx]; ring
    linarith
  have h10 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨?_, le_trans ?_ h4⟩
  · rw [sub_nonneg, ← h10]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    rw [mul_sub, h10]

private lemma norm_poisson_neg_sub_le {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hMt : M < √t) :
    ‖poisson t (-M) - normalCdf (- -(M : ℂ))‖ ≤ Real.exp (-M ^ 2 / 2) + (1 - stdCdf M) := by
  obtain ⟨h0, h1⟩ := poisson_tail_le ht hM hMt
  have h2 : poisson t (-M) = ((Real.exp (-(t - M * √t)) *
      ∑ k ∈ Finset.range ⌈t⌉₊, (t - M * √t) ^ k / k.factorial : ℝ) : ℂ) := by
    have h3 : (t : ℂ) + √t * -M = ((t - M * √t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [poisson_eq ht, h3]
    push_cast
    rfl
  rw [neg_neg, normalCdf_eq_stdCdf, h2, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  have h4 := stdCdf_lt_one M
  have h5 := Real.exp_pos (-M ^ 2 / 2)
  constructor <;> linarith

/-- `T_t(1 + v/√t) → Φ(-v)`, uniformly on discs. -/
private lemma eventually_norm_poisson_sub_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ v ∈ closedBall (0 : ℂ) B, ‖poisson t v - normalCdf (-v)‖ ≤ ε := by
  have hlim : Tendsto (fun M : ℝ ↦ Real.exp (-M ^ 2 / 2) + (1 - stdCdf M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ Real.exp (-M ^ 2 / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h := (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg
        (by norm_num : (-(1 / 2) : ℝ) < 0)
      exact h.congr fun M ↦ by ring
    have h2 := h1.add (tendsto_stdCdf_atTop.const_sub 1)
    rwa [sub_self, add_zero] at h2
  obtain ⟨M, hM, hM0⟩ := ((hlim.eventually_le_const (half_pos hε)).and
    (eventually_ge_atTop 0)).exists
  set R : ℝ := max B M
  have : 0 ≤ R := hM0.trans (le_max_right _ _)
  set δ : ℝ := ε / 2 / (2 * R + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set D : ℂ → ℂ := fun v ↦ -((√(2 * Real.pi) : ℂ)⁻¹ * Complex.exp (-v ^ 2 / 2)) with hD
  have hunif : TendstoLocallyUniformly (fun t v ↦ poissonDeriv t v) D atTop := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun x ↦ ?_
    have h1 : Tendsto (fun y : ℝ × ℂ ↦ D y.2) (atTop ×ˢ 𝓝 x) (𝓝 (D x)) :=
      ((by fun_prop : Continuous D).tendsto x).comp tendsto_snd
    exact (h1.prodMk_nhds (tendsto_poissonDeriv tendsto_fst tendsto_snd)).mono_right
      (nhds_le_uniformity _)
  have h1 := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hunif _ (isCompact_closedBall (0 : ℂ) R))
    δ hδ0
  filter_upwards [h1, eventually_gt_atTop 0,
    Real.tendsto_sqrt_atTop.eventually_gt_atTop M] with t h1 ht hMt v hv
  set E : ℂ → ℂ := fun v ↦ poisson t v - normalCdf (-v)
  have hd (w : ℂ) : HasDerivAt E (poissonDeriv t w - D w) w := by
    have h := (hasDerivAt_normalCdf (-w)).comp w (hasDerivAt_neg w)
    refine ((hasDerivAt_poisson t w).sub h).congr_deriv ?_
    simp only [hD, neg_sq]
    ring
  have hvR : v ∈ closedBall (0 : ℂ) R := closedBall_subset_closedBall (le_max_left _ _) hv
  have hMR : -(M : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_of_nonneg hM0]
    exact le_max_right _ _
  have h2 := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le (C := δ)
    (fun w _ ↦ (hd w).hasDerivWithinAt) (fun w hw ↦ by
      rw [← dist_eq_norm, dist_comm]
      exact (h1 w hw).le) hMR hvR
  have h3 : ‖v - -(M : ℂ)‖ ≤ 2 * R + 1 := by
    have h4 := norm_sub_le v (-(M : ℂ))
    rw [mem_closedBall_zero_iff] at hvR hMR
    linarith
  have h5 : δ * ‖v - -(M : ℂ)‖ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left h3 hδ0.le).trans_eq ?_
    rw [hδ, div_mul_cancel₀ _ (by positivity)]
  have h6 : ‖E (-M)‖ ≤ ε / 2 := (norm_poisson_neg_sub_le ht hM0 hMt).trans hM
  have h7 := norm_le_norm_add_norm_sub' (E v) (E (-M))
  change ‖E v‖ ≤ ε
  linarith

private lemma tendsto_poisson {ι : Type*} {l : Filter ι} {t : ι → ℝ} {v : ι → ℂ} {v₀ : ℂ}
    (ht : Tendsto t l atTop) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i ↦ poisson (t i) (v i)) l (𝓝 (normalCdf (-v₀))) := by
  have h1 : Tendsto (fun i ↦ poisson (t i) (v i) - normalCdf (-v i)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hb : ∀ᶠ i in l, v i ∈ closedBall (0 : ℂ) (‖v₀‖ + 1) :=
      (hv.norm.eventually_le_const (lt_add_one _)).mono fun i hi ↦ mem_closedBall_zero_iff.2 hi
    filter_upwards [ht.eventually (eventually_norm_poisson_sub_le (‖v₀‖ + 1) (half_pos hε)), hb]
      with i h hi
    rw [dist_zero_right]
    exact (h _ hi).trans_lt (half_lt_self hε)
  have h2 := h1.add ((continuous_normalCdf.tendsto _).comp hv.neg)
  rw [zero_add] at h2
  exact h2.congr fun i ↦ by simp

/-- The correlation kernel near the point `z₀` of the circle, without its phase. -/
private noncomputable def localKernel (t : ℝ) (a b : ℂ) : ℂ :=
  Complex.exp (a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2) *
    poisson t (a + conj b + a * conj b / √t)

private lemma continuous_localKernel (t : ℝ) :
    Continuous fun p : ℂ × ℂ ↦ localKernel t p.1 p.2 := by
  have := continuous_poisson t
  unfold localKernel
  fun_prop

private lemma tendsto_localKernel {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a b : ι → ℂ}
    {a₀ b₀ : ℂ} (ht : Tendsto t l atTop) (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i ↦ localKernel (t i) (a i) (b i)) l (𝓝 (boundaryKernel a₀ b₀)) := by
  have hbc := (Complex.continuous_conj.tendsto _).comp hb
  have hsinv : Tendsto (fun i ↦ ((√(t i) : ℝ) : ℂ)⁻¹) l (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht))
    rw [Complex.ofReal_zero] at h
    exact h.congr fun i ↦ Complex.ofReal_inv _
  have hv : Tendsto (fun i ↦ a i + conj (b i) + a i * conj (b i) / √(t i)) l
      (𝓝 (a₀ + conj b₀)) := by
    have h := (ha.add hbc).add ((ha.mul hbc).mul hsinv)
    rw [mul_zero, add_zero] at h
    exact h
  have he : Tendsto (fun i ↦ Complex.exp (a i * conj (b i) - ‖a i‖ ^ 2 / 2 - ‖b i‖ ^ 2 / 2)) l
      (𝓝 (Complex.exp (a₀ * conj b₀ - ‖a₀‖ ^ 2 / 2 - ‖b₀‖ ^ 2 / 2))) := by
    refine (Complex.continuous_exp.tendsto _).comp (((ha.mul hbc).sub ?_).sub ?_)
    · exact (((Complex.continuous_ofReal.tendsto _).comp ha.norm).pow 2).div_const 2
    · exact (((Complex.continuous_ofReal.tendsto _).comp hb.norm).pow 2).div_const 2
  rw [boundaryKernel, ← neg_add']
  exact he.mul (tendsto_poisson ht hv)

private lemma corrKernel_eq_localKernel {t : ℝ} (ht : 0 < t) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    (a b : ℂ) : (t : ℂ)⁻¹ * corrKernel ginibre t (z₀ * (1 + a / √t)) (z₀ * (1 + b / √t)) =
      Complex.exp (Complex.I * (√t * a.im : ℝ)) * localKernel t a b *
        (Complex.exp (Complex.I * (√t * b.im : ℝ)))⁻¹ := by
  set s := √t with hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ht)
  have hts : (t : ℂ) = (s : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hz : z₀ * conj z₀ = 1 := by rw [Complex.mul_conj', hz₀]; simp
  set u := 1 + a / s with hu
  set v := 1 + b / s with hv
  have hprod : z₀ * u * conj (z₀ * v) = u * conj v := by
    rw [map_mul]
    linear_combination (u * conj v) * hz
  have hn (w : ℂ) : (‖z₀ * w‖ : ℂ) ^ 2 = w * conj w := by
    rw [norm_mul, hz₀, one_mul, Complex.mul_conj']
  have htx : (t : ℂ) * (u * conj v) = t + s * (a + conj b + a * conj b / s) := by
    rw [hu, hv, map_add, map_div₀, map_one, Complex.conj_ofReal, hts]
    field_simp
    ring
  have hex : (t : ℂ) * (u * conj v) - t * (u * conj u + v * conj v) / 2 =
      Complex.I * (s * a.im : ℝ) - Complex.I * (s * b.im : ℝ) +
        (a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2) := by
    have him (c : ℂ) : Complex.I * (c.im : ℂ) = (c - conj c) / 2 := by
      rw [Complex.sub_conj]
      push_cast
      ring
    have him' (c : ℂ) : Complex.I * ((s * c.im : ℝ) : ℂ) = s * ((c - conj c) / 2) := by
      rw [← him, Complex.ofReal_mul, mul_left_comm]
    rw [him' a, him' b, ← Complex.mul_conj' a, ← Complex.mul_conj' b, hu, hv, hts]
    simp only [map_add, map_div₀, map_one, Complex.conj_ofReal]
    field_simp
    ring
  have hexp : Complex.exp (-(t * (‖z₀ * u‖ ^ 2 + ‖z₀ * v‖ ^ 2) / 2)) =
      Complex.exp (Complex.I * (s * a.im : ℝ)) *
        Complex.exp (a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2) *
        Complex.exp (-(t + s * (a + conj b + a * conj b / s))) *
        (Complex.exp (Complex.I * (s * b.im : ℝ)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hn, hn,
      ← htx]
    congr 1
    linear_combination hex
  rw [corrKernel_ginibre ht, hprod, htx, hexp, localKernel, poisson_eq ht, mul_assoc (t : ℂ),
    inv_mul_cancel_left₀ ht0, ← hs]
  ring

private lemma norm_corrKernel_eq {t : ℝ} (ht : 0 < t) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) (a b : ℂ) :
    ‖corrKernel ginibre t (z₀ * (1 + a / √t)) (z₀ * (1 + b / √t))‖ = t * ‖localKernel t a b‖ := by
  have h := congrArg norm (corrKernel_eq_localKernel ht hz₀ a b)
  simp only [norm_mul, norm_inv, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_of_nonneg ht.le, one_mul, inv_one, mul_one] at h
  rw [← h, mul_inv_cancel_left₀ ht.ne']

private lemma norm_corrKernel_le {t : ℝ} (ht : 0 < t) (z w : ℂ) :
    ‖corrKernel ginibre t z w‖ ≤ t := by
  have h1 : ‖∑ k ∈ Finset.range ⌈t⌉₊, (t * (z * conj w)) ^ k / (k.factorial : ℂ)‖ ≤
      Real.exp (t * (‖z‖ * ‖w‖)) := by
    refine (norm_sum_le_of_le _ fun k _ ↦ le_of_eq ?_).trans
      (Real.sum_le_exp_of_nonneg (by positivity) ⌈t⌉₊)
    rw [norm_div, norm_pow, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_natCast,
      Complex.norm_of_nonneg ht.le]
  have h2 : -(t * ((‖z‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2) / 2) =
      ((-(t * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [corrKernel_ginibre ht, h2, ← Complex.ofReal_exp, norm_mul, norm_mul,
    Complex.norm_of_nonneg ht.le, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  refine mul_le_of_le_one_right ht.le ?_
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [mul_nonneg ht.le (sq_nonneg (‖z‖ - ‖w‖))]

private lemma norm_localKernel_le {t : ℝ} (ht : 0 < t) (a b : ℂ) : ‖localKernel t a b‖ ≤ 1 := by
  have h := norm_corrKernel_le ht (1 * (1 + a / √t)) (1 * (1 + b / √t))
  rw [norm_corrKernel_eq ht norm_one] at h
  exact le_of_mul_le_mul_left (h.trans_eq (mul_one t).symm) ht

private lemma tendsto_natCast_mul {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const hρ

/-- **Lemma 8.2**: the rescaled correlation functions at a boundary point. -/
theorem lemma8_2 {ρ : ℝ} (hρ : 0 < ρ) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) (k : ℕ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (a : Fin k → ℂ) ↦ ((n * ρ : ℝ) : ℂ)⁻¹ ^ k *
        (Matrix.of fun i j ↦ corrKernel ginibre (n * ρ) (z₀ * (1 + a i / √(n * ρ)))
          (z₀ * (1 + a j / √(n * ρ)))).det)
      (fun a ↦ (Matrix.of fun i j ↦ boundaryKernel (a i) (a j)).det) atTop := by
  set lim : (Fin k → ℂ) → ℂ := fun a ↦ (Matrix.of fun i j ↦ boundaryKernel (a i) (a j)).det
  have hc : Continuous lim := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    exact continuous_boundaryKernel.comp (by fun_prop : Continuous fun a : Fin k → ℂ ↦ (a i, a j))
  refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun x ↦ ?_
  have h1 : Tendsto (fun y : ℕ × (Fin k → ℂ) ↦ lim y.2) (atTop ×ˢ 𝓝 x) (𝓝 (lim x)) :=
    (hc.tendsto x).comp tendsto_snd
  refine (h1.prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  have ht : Tendsto (fun y : ℕ × (Fin k → ℂ) ↦ (y.1 : ℝ) * ρ) (atTop ×ˢ 𝓝 x) atTop :=
    (tendsto_natCast_mul hρ).comp tendsto_fst
  have ha (i : Fin k) : Tendsto (fun y : ℕ × (Fin k → ℂ) ↦ y.2 i) (atTop ×ˢ 𝓝 x) (𝓝 (x i)) :=
    ((continuous_apply i).tendsto x).comp tendsto_snd
  have h2 : Tendsto (fun y : ℕ × (Fin k → ℂ) ↦
      (Matrix.of fun i j ↦ localKernel (y.1 * ρ) (y.2 i) (y.2 j)).det) (atTop ×ˢ 𝓝 x)
      (𝓝 (lim x)) := by
    have h3 : Tendsto (fun y : ℕ × (Fin k → ℂ) ↦
        Matrix.of fun i j ↦ localKernel (y.1 * ρ) (y.2 i) (y.2 j)) (atTop ×ˢ 𝓝 x)
        (𝓝 (Matrix.of fun i j ↦ boundaryKernel (x i) (x j))) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ tendsto_localKernel ht (ha i) (ha j)
    exact ((continuous_id.matrix_det).tendsto _).comp h3
  refine h2.congr' ((ht.eventually_gt_atTop 0).mono fun y hy ↦ ?_)
  set t : ℝ := y.1 * ρ
  set d : Fin k → ℂ := fun i ↦ Complex.exp (Complex.I * (√t * (y.2 i).im : ℝ))
  set M : Matrix (Fin k) (Fin k) ℂ := .of fun i j ↦ localKernel t (y.2 i) (y.2 j) with hM
  set K : Matrix (Fin k) (Fin k) ℂ := .of fun i j ↦ corrKernel ginibre t
    (z₀ * (1 + y.2 i / √t)) (z₀ * (1 + y.2 j / √t)) with hK
  have h4 : (t : ℂ)⁻¹ • K = Matrix.diagonal d * M * Matrix.diagonal fun i ↦ (d i)⁻¹ := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hK, hM]
    exact corrKernel_eq_localKernel hy hz₀ _ _
  have h5 : (∏ i, d i) * ∏ i, (d i)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have h6 := congrArg Matrix.det h4
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, mul_right_comm, h5, one_mul] at h6
  exact h6.symm

/-! ### The traces near the boundary -/

/-- The substitution `w = z₀ (1 + z/√n)` in a disc centred at `z₀ r`. -/
private lemma setIntegral_ball_boundary {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {ν r R : ℝ} (hν : 0 < ν)
    (hR : 0 < R) (f : ℂ → ℝ) :
    ∫ w in ball (z₀ * r) (R / √ν), f w ∂areaMeasure =
      ν⁻¹ * ∫ z in ball ((-(√ν * (1 - r)) : ℝ) : ℂ) R, f (z₀ * (1 + z / √ν)) ∂areaMeasure := by
  have hs : 0 < √ν := Real.sqrt_pos.2 hν
  have hs' : (√ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have h1 := setIntegral_ball_comp (z₀ * r) (R := 1) (div_pos hR hs) f
  have h2 := setIntegral_ball_comp ((-(√ν * (1 - r)) : ℝ) : ℂ) (R := 1) hR
    fun z ↦ f (z₀ * (1 + z / √ν))
  have h3 (u : ℂ) : z₀ * (1 + (((-(√ν * (1 - r)) : ℝ) : ℂ) + R * u) / √ν) =
      z₀ * r + (R / √ν : ℝ) * (z₀ * u) := by
    push_cast
    field_simp
    ring
  rw [mul_one] at h1 h2
  simp only [h3] at h2
  rw [h1, h2, setIntegral_unitBall_rotate hz₀ fun u ↦ f (z₀ * r + (R / √ν : ℝ) * u), div_pow,
    Real.sq_sqrt hν.le]
  ring

/-- The data of a sequence of points approaching the circle. -/
private lemma eventually_boundary {ρ L : ℝ} (hρ : 0 < ρ) {ζ : ℕ → ℂ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 0 < (n : ℝ) * ρ ∧
      ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧ ζ n = z₀ * (‖ζ n‖ : ℝ) := by
  have h1 : Tendsto (fun n : ℕ ↦ (√n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := hL.mul h1
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hn'
  rw [mul_right_comm, mul_inv_cancel₀ hs, one_mul] at hn
  have h3 : ‖ζ n‖ ≠ 0 := by linarith
  have h4 : (‖ζ n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h3
  refine ⟨hn', mul_pos hn' hρ, ζ n / ‖ζ n‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self h3]
  · rw [div_mul_cancel₀ _ h4]

private lemma div_sqrt_natCast_eq {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (z : ℂ) :
    z / √(n : ℝ) = √ρ * z / √((n : ℝ) * ρ) := by
  have h : (√ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hρ)
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Complex.ofReal_mul, mul_comm (√ρ : ℂ),
    mul_div_mul_right _ _ h]

private lemma concTrace_ginibre_eq {ρ R r : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {n : ℕ}
    (hn : 0 < (n : ℝ)) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) :
    concTrace ginibre (n * ρ) (ball (z₀ * r) (R / √n)) =
      ρ * ∫ u in ball (0 : ℂ) R, ‖localKernel (n * ρ) (√ρ * (((-(√n * (1 - r)) : ℝ) : ℂ) + u))
        (√ρ * (((-(√n * (1 - r)) : ℝ) : ℂ) + u))‖ ∂areaMeasure := by
  have ht : 0 < (n : ℝ) * ρ := mul_pos hn hρ
  have hH := isAdmissible_ginibre.isL2Space_weightedPoly ht
  rw [concTrace, hH.sum_concentrationEigenvalue, setIntegral_ball_boundary hz₀ hn hR]
  change (n : ℝ)⁻¹ * ∫ z in ball _ R, ‖corrKernel ginibre (n * ρ) (z₀ * (1 + z / √n))
    (z₀ * (1 + z / √n))‖ ∂areaMeasure = _
  simp only [div_sqrt_natCast_eq hρ n, norm_corrKernel_eq ht hz₀]
  rw [integral_const_mul, mul_assoc (n : ℝ), inv_mul_cancel_left₀ hn.ne', setIntegral_ball_add]

private lemma concTraceSq_ginibre_eq {ρ R r : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {n : ℕ}
    (hn : 0 < (n : ℝ)) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) :
    concTraceSq ginibre (n * ρ) (ball (z₀ * r) (R / √n)) =
      ρ ^ 2 * ∫ u in ball (0 : ℂ) R, ∫ u' in ball (0 : ℂ) R,
        ‖localKernel (n * ρ) (√ρ * (((-(√n * (1 - r)) : ℝ) : ℂ) + u))
          (√ρ * (((-(√n * (1 - r)) : ℝ) : ℂ) + u'))‖ ^ 2 ∂areaMeasure ∂areaMeasure := by
  have ht : 0 < (n : ℝ) * ρ := mul_pos hn hρ
  have hH := isAdmissible_ginibre.isL2Space_weightedPoly ht
  rw [concTraceSq, hH.sum_concentrationEigenvalue_sq, setIntegral_ball_boundary hz₀ hn hR]
  simp only [setIntegral_ball_boundary hz₀ hn hR]
  change (n : ℝ)⁻¹ * ∫ z in ball _ R, (n : ℝ)⁻¹ * ∫ w in ball _ R,
    ‖corrKernel ginibre (n * ρ) (z₀ * (1 + z / √n)) (z₀ * (1 + w / √n))‖ ^ 2 ∂areaMeasure
      ∂areaMeasure = _
  simp only [div_sqrt_natCast_eq hρ n, norm_corrKernel_eq ht hz₀, mul_pow]
  simp only [integral_const_mul]
  rw [setIntegral_ball_add]
  simp only [setIntegral_ball_add ((-(√n * (1 - r)) : ℝ) : ℂ)]
  field_simp

/-- The limit of the traces near the boundary (p. 1851 (ii)); the disc has its centre at `-L`. -/
theorem tendsto_concTrace_ginibre {ρ L R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {ζ : ℕ → ℂ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ concTrace ginibre (n * ρ) (ball (ζ n) (R / √n))) atTop
      (𝓝 (ρ * ∫ z in ball (-L : ℂ) R, (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re
        ∂areaMeasure)) := by
  have := isFiniteMeasure_restrict_ball 0 R
  set c : ℕ → ℂ := fun n ↦ ((-(√n * (1 - ‖ζ n‖)) : ℝ) : ℂ)
  have hct : Tendsto c atTop (𝓝 (-L)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp hL.neg
    rwa [Complex.ofReal_neg] at h
  have h : Tendsto (fun n : ℕ ↦ ∫ u in ball (0 : ℂ) R,
      ‖localKernel (n * ρ) (√ρ * (c n + u)) (√ρ * (c n + u))‖ ∂areaMeasure) atTop
      (𝓝 (∫ u in ball (0 : ℂ) R,
        ‖boundaryKernel (√ρ * (-L + u)) (√ρ * (-L + u))‖ ∂areaMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) (.of_forall fun n ↦ ?_)
      ((eventually_boundary hρ hL).mono fun n hn ↦ .of_forall fun u ↦ ?_)
      (integrable_const _) (.of_forall fun u ↦ ?_)
    · have := continuous_localKernel (n * ρ)
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [norm_norm]
      exact norm_localKernel_le hn.2.1 _ _
    · have h1 := (hct.add_const u).const_mul (√ρ : ℂ)
      exact (tendsto_localKernel (tendsto_natCast_mul hρ) h1 h1).norm
  have hlim : ρ * ∫ u in ball (0 : ℂ) R,
      ‖boundaryKernel (√ρ * (-L + u)) (√ρ * (-L + u))‖ ∂areaMeasure =
      ρ * ∫ z in ball (-L : ℂ) R, (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re ∂areaMeasure := by
    rw [setIntegral_ball_add (-L : ℂ)]
    simp only [norm_boundaryKernel_self, re_normalCdf, Complex.re_ofReal_mul, ← mul_assoc (2 : ℝ)]
  rw [← hlim]
  refine (h.const_mul ρ).congr' ((eventually_boundary hρ hL).mono fun n hn ↦ ?_)
  obtain ⟨hn0, -, z₀, hz₀, hζ⟩ := hn
  have h := concTrace_ginibre_eq (r := ‖ζ n‖) hρ hR hn0 hz₀
  rw [← hζ] at h
  exact h.symm

/-- The limit of the traces of the squares near the boundary (p. 1851 (ii)). -/
theorem tendsto_concTraceSq_ginibre {ρ L R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {ζ : ℕ → ℂ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ concTraceSq ginibre (n * ρ) (ball (ζ n) (R / √n))) atTop
      (𝓝 (ρ ^ 2 * ∫ z in ball (-L : ℂ) R, ∫ w in ball (-L : ℂ) R, Real.exp (-(ρ * ‖z - w‖ ^ 2)) *
        ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure ∂areaMeasure)) := by
  have := isFiniteMeasure_restrict_ball 0 R
  set c : ℕ → ℂ := fun n ↦ ((-(√n * (1 - ‖ζ n‖)) : ℝ) : ℂ)
  have hct : Tendsto c atTop (𝓝 (-L)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp hL.neg
    rwa [Complex.ofReal_neg] at h
  have hmove (u : ℂ) : Tendsto (fun n ↦ (√ρ : ℂ) * (c n + u)) atTop (𝓝 (√ρ * (-L + u))) :=
    (hct.add_const u).const_mul _
  have hcont (n : ℕ) : Continuous fun p : ℂ × ℂ ↦
      ‖localKernel (n * ρ) (√ρ * (c n + p.1)) (√ρ * (c n + p.2))‖ ^ 2 :=
    (((continuous_localKernel (n * ρ)).comp (by fun_prop : Continuous fun p : ℂ × ℂ ↦
      ((√ρ : ℂ) * (c n + p.1), (√ρ : ℂ) * (c n + p.2)))).norm.pow 2)
  have hle {n : ℕ} (hn : 0 < (n : ℝ) * ρ) (a b : ℂ) :
      ‖‖localKernel (n * ρ) a b‖ ^ 2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (norm_localKernel_le hn _ _)
  have h : Tendsto (fun n : ℕ ↦ ∫ u in ball (0 : ℂ) R, ∫ u' in ball (0 : ℂ) R,
      ‖localKernel (n * ρ) (√ρ * (c n + u)) (√ρ * (c n + u'))‖ ^ 2 ∂areaMeasure ∂areaMeasure)
      atTop (𝓝 (∫ u in ball (0 : ℂ) R, ∫ u' in ball (0 : ℂ) R,
        ‖boundaryKernel (√ρ * (-L + u)) (√ρ * (-L + u'))‖ ^ 2 ∂areaMeasure ∂areaMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ R ^ 2)
      (.of_forall fun n ↦ ((hcont n).stronglyMeasurable.integral_prod_right'
        (ν := areaMeasure.restrict (ball 0 R))).aestronglyMeasurable)
      ((eventually_boundary hρ hL).mono fun n hn ↦ .of_forall fun u ↦ ?_)
      (integrable_const _) (.of_forall fun u ↦ ?_)
    · refine (norm_integral_le_of_norm_le_const (.of_forall fun u' ↦ hle hn.2.1 _ _)).trans_eq ?_
      rw [one_mul, measureReal_restrict_apply_univ, areaMeasure_ball 0 hR.le]
    · refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) (.of_forall fun n ↦
        ((hcont n).comp (Continuous.prodMk_right u)).aestronglyMeasurable)
        ((eventually_boundary hρ hL).mono fun n hn ↦ .of_forall fun u' ↦ hle hn.2.1 _ _)
        (integrable_const _) (.of_forall fun u' ↦ ?_)
      exact (tendsto_localKernel (tendsto_natCast_mul hρ) (hmove u) (hmove u')).norm.pow 2
  have hlim : ρ ^ 2 * ∫ u in ball (0 : ℂ) R, ∫ u' in ball (0 : ℂ) R,
      ‖boundaryKernel (√ρ * (-L + u)) (√ρ * (-L + u'))‖ ^ 2 ∂areaMeasure ∂areaMeasure =
      ρ ^ 2 * ∫ z in ball (-L : ℂ) R, ∫ w in ball (-L : ℂ) R, Real.exp (-(ρ * ‖z - w‖ ^ 2)) *
        ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure ∂areaMeasure := by
    rw [setIntegral_ball_add (-L : ℂ)]
    simp only [setIntegral_ball_add (-L : ℂ), exp_mul_norm_sq_normalCdf hρ.le]
  rw [← hlim]
  refine (h.const_mul (ρ ^ 2)).congr' ((eventually_boundary hρ hL).mono fun n hn ↦ ?_)
  obtain ⟨hn0, -, z₀, hz₀, hζ⟩ := hn
  have h := concTraceSq_ginibre_eq (r := ‖ζ n‖) hρ hR hn0 hz₀
  rw [← hζ] at h
  exact h.symm

variable {ρ : ℝ} {Z : ℕ → Finset ℂ} {ζ : ℕ → ℂ}

/-! ### Densities -/

private lemma liminf_le_liminf_of_scaled {f g : ℝ → ℝ≥0∞} {c : ℝ → ℝ≥0∞} (M : ℝ)
    (hc : Tendsto c atTop (𝓝 1)) (h : ∀ᶠ R in atTop, c R * f (R - M) ≤ g R) :
    liminf f atTop ≤ liminf g atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have hf : ∀ᶠ R in atTop, a < f (R - M) :=
    (tendsto_atTop_add_const_right atTop (-M) tendsto_id).eventually (eventually_lt_of_lt_liminf ha)
  have h1 : Tendsto (fun R ↦ c R * a) atTop (𝓝 a) := by
    have := ENNReal.Tendsto.mul_const (b := a) hc (.inl one_ne_zero)
    rwa [one_mul] at this
  rw [← h1.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hf, h] with R hR hR'
  exact (mul_le_mul_right hR.le _).trans hR'

private lemma limsup_le_limsup_of_scaled {f g : ℝ → ℝ≥0∞} {c : ℝ → ℝ≥0∞} (M : ℝ)
    (hc : Tendsto c atTop (𝓝 1)) (h : ∀ᶠ R in atTop, g R ≤ c R * f (R + M)) :
    limsup g atTop ≤ limsup f atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
  rcases eq_or_ne a ⊤ with rfl | hat
  · exact le_top
  have hf : ∀ᶠ R in atTop, f (R + M) < a :=
    (tendsto_atTop_add_const_right atTop M tendsto_id).eventually (eventually_lt_of_limsup_lt ha)
  have h1 : Tendsto (fun R ↦ c R * a) atTop (𝓝 a) := by
    have := ENNReal.Tendsto.mul_const (b := a) hc (.inr hat)
    rwa [one_mul] at this
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hf, h] with R hR hR'
  exact hR'.trans (mul_le_mul_right hR.le _)

private lemma tendsto_ofReal_sq_div_sq (M : ℝ) :
    Tendsto (fun R : ℝ ↦ ENNReal.ofReal ((R + M) ^ 2) / ENNReal.ofReal (R ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun R : ℝ ↦ (1 + M * R⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero.const_mul M).const_add 1).pow 2
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_one] at h2
  refine h2.congr' ((eventually_gt_atTop 0).mono fun R hR ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- Moving the centre changes the number of points by a change of radius. -/
private lemma densityQuotient_ginibre_le {Z : ℕ → Finset ℂ} {ζ ζ' : ℕ → ℂ} {R R' : ℝ} {n : ℕ}
    (hR' : 0 < R') (h : ball (ζ n) (R / √n) ⊆ ball (ζ' n) (R' / √n)) :
    densityQuotient ginibre Z ζ R n ≤
      ENNReal.ofReal (R' ^ 2) / ENNReal.ofReal (R ^ 2) * densityQuotient ginibre Z ζ' R' n := by
  simp only [densityQuotient, lap_ginibre, mul_one]
  have h0 : ENNReal.ofReal (R' ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [div_eq_mul_inv (ENNReal.ofReal (R' ^ 2)), mul_comm (ENNReal.ofReal (R' ^ 2)), mul_assoc,
    ENNReal.mul_div_cancel h0 ENNReal.ofReal_ne_top, ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right (ENat.toENNReal_mono (encard_le_encard (inter_subset_inter_right _ h))) _

private lemma densities_ginibre_le {Z : ℕ → Finset ℂ} {ζ ζ' : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᶠ n : ℕ in atTop, dist (ζ n) (ζ' n) ≤ M / √n) :
    lowerDensity ginibre Z ζ' ≤ lowerDensity ginibre Z ζ ∧
      upperDensity ginibre Z ζ ≤ upperDensity ginibre Z ζ' := by
  have hsub : ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, ball (ζ n) (R / √n) ⊆ ball (ζ' n) ((R + M) / √n) ∧
      ball (ζ' n) ((R - M) / √n) ⊆ ball (ζ n) (R / √n) := by
    filter_upwards [h] with n hn R
    constructor
    · refine ball_subset_ball' ?_
      rw [add_div]
      exact add_le_add le_rfl hn
    · refine ball_subset_ball' ?_
      rw [dist_comm, sub_div]
      linarith
  have hcne (a b : ℝ) (hb : 0 < b) : ENNReal.ofReal a / ENNReal.ofReal b ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hb).ne'
  constructor
  · refine liminf_le_liminf_of_scaled M (c := fun R ↦
      ENNReal.ofReal ((R + -M) ^ 2) / ENNReal.ofReal (R ^ 2)) (tendsto_ofReal_sq_div_sq _) ?_
    filter_upwards [eventually_gt_atTop M] with R hR
    have hR0 : 0 < R := hM.trans_lt hR
    have h0 : ENNReal.ofReal ((R - M) ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (pow_pos (sub_pos.2 hR) 2)).ne'
    rw [← sub_eq_add_neg, ← ENNReal.liminf_const_mul_of_ne_top (hcne _ _ (by positivity))]
    refine liminf_le_liminf (hsub.mono fun n hn ↦ ?_)
    have h1 : ENNReal.ofReal ((R - M) ^ 2) / ENNReal.ofReal (R ^ 2) ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨h0, ENNReal.ofReal_ne_top⟩
    refine (mul_le_mul_right (densityQuotient_ginibre_le (Z := Z) hR0 (hn R).2) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inr h0),
      ENNReal.mul_inv_cancel h1 (hcne _ _ (by positivity)), one_mul]
  · refine limsup_le_limsup_of_scaled M (c := fun R ↦
      ENNReal.ofReal ((R + M) ^ 2) / ENNReal.ofReal (R ^ 2)) (tendsto_ofReal_sq_div_sq _) ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [← ENNReal.limsup_const_mul_of_ne_top (hcne _ _ (by positivity))]
    exact limsup_le_limsup (hsub.mono fun n hn ↦
      densityQuotient_ginibre_le (by positivity) (hn R).1)

/-- Moving the centres of the discs by `O(1/√n)` does not change the densities. -/
theorem densities_ginibre_eq_of_dist_le {ζ' : ℕ → ℂ} {M : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, dist (ζ n) (ζ' n) ≤ M / √n) :
    lowerDensity ginibre Z ζ = lowerDensity ginibre Z ζ' ∧
      upperDensity ginibre Z ζ = upperDensity ginibre Z ζ' := by 
  have h' : ∀ᶠ n : ℕ in atTop, dist (ζ n) (ζ' n) ≤ max M 0 / √n :=
    h.mono fun n hn ↦ hn.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have h'' : ∀ᶠ n : ℕ in atTop, dist (ζ' n) (ζ n) ≤ max M 0 / √n := by
    simpa only [dist_comm] using h'
  have h1 := densities_ginibre_le (Z := Z) (le_max_right M 0) h'
  have h2 := densities_ginibre_le (Z := Z) (le_max_right M 0) h''
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h1.2 h2.2⟩

/-! ### Lemma 2.6 -/

private lemma mem_droplet_ginibre {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ droplet ginibre := by
  rwa [droplet_ginibre, mem_closedBall_zero_iff]

private lemma one_sub_norm_le_infDist {z : ℂ} :
    1 - ‖z‖ ≤ infDist z (droplet ginibre)ᶜ := by
  have hne : (droplet ginibre)ᶜ.Nonempty := ⟨2, by
    rw [droplet_ginibre, mem_compl_iff, mem_closedBall_zero_iff]
    norm_num⟩
  refine (le_infDist hne).2 fun y hy ↦ ?_
  rw [droplet_ginibre, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
  have h := norm_sub_norm_le y z
  rw [dist_comm, dist_eq_norm]
  linarith

private lemma eventually_le_infDist {ζ : ℕ → ℂ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop atTop) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M ≤ √n * infDist (ζ n) (droplet ginibre)ᶜ :=
  (hL.eventually_ge_atTop M).mono fun _ hn ↦
    hn.trans (mul_le_mul_of_nonneg_left one_sub_norm_le_infDist (Real.sqrt_nonneg _))

private lemma eventually_mass_ginibre {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ f ∈ weightedPoly ginibre (n * ρ), ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤
      C * ∫ z in droplet ginibre, ‖f z‖ ^ 2 ∂areaMeasure := by
  obtain ⟨C, hC⟩ := exists_integral_le_setIntegral_ginibre hρ
  refine ⟨C, (eventually_ge_atTop 1).mono fun n hn f hf ↦ ?_⟩
  rw [droplet_ginibre]
  exact hC _ (le_mul_of_one_le_left hρ.le (Nat.one_le_cast.2 hn)) f hf

private lemma eventually_pos_natCast_mul {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * ρ :=
  (tendsto_natCast_mul hρ).eventually_gt_atTop 0

private lemma isUniformlySeparated_of_isMFamily {ρ : ℝ} {Z : ℕ → Finset ℂ}
    (hZ : IsMFamily ginibre ρ Z) : IsUniformlySeparated Z := by
  obtain ⟨-, s, hs, hsep, -⟩ := hZ
  exact ⟨2 * s, by positivity, hsep⟩

private lemma tendsto_linear_div_sq (a b : ℝ) :
    Tendsto (fun R : ℝ ↦ (a * R + b) / R ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.const_mul a).add
    ((tendsto_inv_atTop_zero.pow 2).const_mul b)
  rw [mul_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
  field_simp

/-- The error term in the trace estimates near the boundary. -/
private lemma exists_boundary_trace {ρ L : ℝ} (hρ : 0 < ρ) {ζ : ℕ → ℂ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    ∃ E : ℝ → ℝ, Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0) ∧ ∀ᶠ R : ℝ in atTop,
      ∀ᶠ n : ℕ in atTop,
        ρ / 2 * (R ^ 2 * lap ginibre (ζ n)) - E R ≤
          concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) ∧
        concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) ≤
          ρ / 2 * (R ^ 2 * lap ginibre (ζ n)) + E R ∧
        concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) -
          concTraceSq ginibre (n * ρ) (ball (ζ n) (R / √n)) ≤ E R := by
  set T : ℝ → ℝ := fun R ↦ ρ * ∫ z in ball (-L : ℂ) R,
    (normalCdf ((-(2 * √ρ * z.re) : ℝ) : ℂ)).re ∂areaMeasure
  set T₂ : ℝ → ℝ := fun R ↦ ρ ^ 2 * ∫ z in ball (-L : ℂ) R, ∫ w in ball (-L : ℂ) R,
    Real.exp (-(ρ * ‖z - w‖ ^ 2)) * ‖normalCdf (-(√ρ * (z + conj w)))‖ ^ 2 ∂areaMeasure
      ∂areaMeasure
  refine ⟨fun R ↦ |T R - ρ / 2 * R ^ 2| + |T R - T₂ R| + 1, ?_, ?_⟩
  · have h1 : Tendsto (fun R ↦ |T R / R ^ 2 - ρ / 2|) atTop (𝓝 0) := by
      have h := ((formula8_4 hρ L).sub_const (ρ / 2)).abs
      rwa [sub_self, abs_zero] at h
    have h2 : Tendsto (fun R ↦ |(T R - T₂ R) / R ^ 2|) atTop (𝓝 0) := by
      have h := (formula8_9 hρ L).abs
      rwa [abs_zero] at h
    have h3 := (h1.add h2).add (tendsto_linear_div_sq 0 1)
    rw [add_zero, add_zero] at h3
    refine h3.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    have h4 : T R / R ^ 2 - ρ / 2 = (T R - ρ / 2 * R ^ 2) / R ^ 2 := by field_simp
    rw [h4, abs_div, abs_div, abs_of_nonneg (sq_nonneg R)]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h1 := tendsto_concTrace_ginibre hρ hR hL
    have h2 := h1.sub (tendsto_concTraceSq_ginibre hρ hR hL)
    have h3 : ∀ᶠ n : ℕ in atTop,
        |concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) - T R| < 1 := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 h1 1 one_pos
    filter_upwards [h3, h2.eventually_le_const (show T R - T₂ R < |T R - T₂ R| + 1 by
      linarith [le_abs_self (T R - T₂ R)])] with n hn hn'
    have h4 := abs_lt.1 hn
    have h5 := le_abs_self (T R - ρ / 2 * R ^ 2)
    have h6 := neg_abs_le (T R - ρ / 2 * R ^ 2)
    rw [lap_ginibre, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · linarith [abs_nonneg (T R - T₂ R)]
    · linarith [abs_nonneg (T R - T₂ R)]
    · linarith [abs_nonneg (T R - ρ / 2 * R ^ 2)]

/-- The trace estimates when `√n (1 - |ζₙ|) → ∞`. -/
private lemma exists_bulk_trace {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop atTop) :
    ∃ E : ℝ → ℝ, Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0) ∧ ∀ᶠ R : ℝ in atTop,
      ∀ᶠ n : ℕ in atTop,
        ρ * (R ^ 2 * lap ginibre (ζ n)) - E R ≤
          concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) ∧
        concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) ≤
          ρ * (R ^ 2 * lap ginibre (ζ n)) + E R ∧
        concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) -
          concTraceSq ginibre (n * ρ) (ball (ζ n) (R / √n)) ≤ E R := by
  obtain ⟨C, hC⟩ := isAdmissible_ginibre.exists_trace_estimates hρ
  refine ⟨fun R ↦ |C| * R + 1, tendsto_linear_div_sq _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  obtain ⟨M, hM⟩ := hC R hR 1 one_pos
  filter_upwards [hM, eventually_le_infDist hL M] with n hn hd
  obtain ⟨h1, h2⟩ := hn (ζ n) (mem_droplet_ginibre (hζ n)) hd
  have h3 := abs_le.1 h1
  have hCR : C * R ≤ |C| * R := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have h0 : 0 ≤ |C| * R := mul_nonneg (abs_nonneg _) (by linarith)
  rw [lap_ginibre, mul_one] at h3 ⊢
  have : ρ * R ^ 2 = R ^ 2 * ρ := mul_comm _ _
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma le_lowerDensity_ginibre {ρ a : ℝ} (hρ : 0 < ρ) {Z : ℕ → Finset ℂ} {ζ : ℕ → ℂ}
    (hZ : IsMFamily ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1) {E : ℝ → ℝ}
    (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    (htr : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      a * (R ^ 2 * lap ginibre (ζ n)) - E R ≤ concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) ∧
      concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) -
        concTraceSq ginibre (n * ρ) (ball (ζ n) (R / √n)) ≤ E R) :
    ENNReal.ofReal a ≤ lowerDensity ginibre Z ζ := by
  obtain ⟨C, hC⟩ := eventually_mass_ginibre hρ
  obtain ⟨s, -, γ, hγ, h⟩ := isAdmissible_ginibre.lemma4_1 hρ hZ hC
  refine le_lowerDensity_of_trace (t := fun n ↦ n * ρ) (s := s) isAdmissible_ginibre
    (eventually_pos_natCast_mul hρ) (isUniformlySeparated_of_isMFamily hZ)
    (.of_forall fun n ↦ mem_droplet_ginibre (hζ n)) hγ ?_ hE htr
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact h.mono fun n hn ↦ hn _ (mem_droplet_ginibre (hζ n)) R hR

private lemma upperDensity_ginibre_le {ρ a : ℝ} (hρ : 0 < ρ) {Z : ℕ → Finset ℂ} {ζ : ℕ → ℂ}
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ closedBall 0 1) (hZ : IsInterpolating ginibre ρ Z)
    (hζ : ∀ n, ‖ζ n‖ ≤ 1) {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    (htr : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) ≤ a * (R ^ 2 * lap ginibre (ζ n)) + E R ∧
      concTrace ginibre (n * ρ) (ball (ζ n) (R / √n)) -
        concTraceSq ginibre (n * ρ) (ball (ζ n) (R / √n)) ≤ E R) :
    upperDensity ginibre Z ζ ≤ ENNReal.ofReal a := by
  have hZS' (n : ℕ) : (Z n : Set ℂ) ⊆ droplet ginibre := by
    rw [droplet_ginibre]
    exact hZS n
  obtain ⟨s, -, δ, hδ, h⟩ := isAdmissible_ginibre.lemma4_4 hρ hZS' hZ
  refine upperDensity_le_of_trace (t := fun n ↦ n * ρ) (s := s) isAdmissible_ginibre
    (eventually_pos_natCast_mul hρ) (.of_forall fun n ↦ mem_droplet_ginibre (hζ n)) hδ
    (.of_forall fun R ↦ ?_) hE htr
  exact (eventually_ge_atTop 1).mono fun n hn ↦ h n hn (ζ n) R

/-- **Lemma 2.6 (1)**, `L = +∞`. -/
theorem lemma2_6_i_top (hρ : 0 < ρ) (hZ : IsMFamily ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop atTop) :
    ENNReal.ofReal ρ ≤ lowerDensity ginibre Z ζ := by 
  obtain ⟨E, hE, htr⟩ := exists_bulk_trace hρ hζ hL
  exact le_lowerDensity_ginibre hρ hZ hζ hE
    (htr.mono fun R h ↦ h.mono fun n hn ↦ ⟨hn.1, hn.2.2⟩)

/-- **Lemma 2.6 (1)**, `L < +∞`. -/
theorem lemma2_6_i (hρ : 0 < ρ) (hZ : IsMFamily ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    ENNReal.ofReal (ρ / 2) ≤ lowerDensity ginibre Z ζ := by 
  obtain ⟨E, hE, htr⟩ := exists_boundary_trace hρ hL
  exact le_lowerDensity_ginibre hρ hZ hζ hE
    (htr.mono fun R h ↦ h.mono fun n hn ↦ ⟨hn.1, hn.2.2⟩)

/-- **Lemma 2.6 (2)**, `L = +∞`. -/
theorem lemma2_6_ii_top (hρ : 0 < ρ) (hZS : ∀ n, (Z n : Set ℂ) ⊆ closedBall 0 1)
    (hZ : IsInterpolating ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop atTop) :
    upperDensity ginibre Z ζ ≤ ENNReal.ofReal ρ := by 
  obtain ⟨E, hE, htr⟩ := exists_bulk_trace hρ hζ hL
  exact upperDensity_ginibre_le hρ hZS hZ hζ hE
    (htr.mono fun R h ↦ h.mono fun n hn ↦ ⟨hn.2.1, hn.2.2⟩)

/-- **Lemma 2.6 (2)**, `L < +∞`. -/
theorem lemma2_6_ii (hρ : 0 < ρ) (hZS : ∀ n, (Z n : Set ℂ) ⊆ closedBall 0 1)
    (hZ : IsInterpolating ginibre ρ Z) (hζ : ∀ n, ‖ζ n‖ ≤ 1) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    upperDensity ginibre Z ζ ≤ ENNReal.ofReal (ρ / 2) := by 
  obtain ⟨E, hE, htr⟩ := exists_boundary_trace hρ hL
  exact upperDensity_ginibre_le hρ hZS hZ hζ hE
    (htr.mono fun R h ↦ h.mono fun n hn ↦ ⟨hn.2.1, hn.2.2⟩)

end WeightedFekete

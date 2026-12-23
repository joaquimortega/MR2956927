/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Asymptotics
public import WeightedFekete.Damping
public import WeightedFekete.EquilibriumMeasure
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Convergence of Fekete measures to the equilibrium measure

Theorem 1.1 (2), which the paper quotes from Saff and Totik. No other result depends on this file.
The properties of `Q̂` and of the equilibrium measure are in `EquilibriumMeasure.lean`.

## Implementation notes

The convergence is proved with the tools of the paper: the Lagrange functions of the Fekete set
and the reproducing kernel give `∑ f(a) - ∫ f 𝐊ₙ(y, y) = ∑ ∫ (f(a) - f(y)) ℓₐ(y) conj 𝐊ₙ(y, a)`,
which is `o(n)` by Lemma 2.10 (ii), and `𝐊ₙ(y, y) / n → ΔQ(y)` in the interior of the droplet.

In the estimate of the differences the two cases are: `a` within `δ` of the support of `f`, hence
far from the boundary of the droplet, where the damping is centred at `a`; and `a` farther from the
support, where `|𝐊ₙ(a, y)| = |𝐊ₙ(y, a)|` and the damping is centred at `y`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped Topology BoundedContinuousFunction ComplexConjugate

namespace WeightedFekete

/-! ### The exponential kernel -/

/-- `e^{-|y|}` is integrable on the plane. -/
private lemma integrable_exp_neg_norm : Integrable fun y : ℂ ↦ Real.exp (-‖y‖) := by
  have h := integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3)
    (by rw [Complex.finrank_real_complex]; norm_num)
  refine (h.const_mul 27).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  have hy : (0 : ℝ) < 1 + ‖y‖ := by positivity
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg hy.le, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
    div_le_iff₀ (Real.exp_pos _)]
  have h1 := Real.add_one_le_exp (‖y‖ / 3)
  have h2 : (‖y‖ / 3 + 1) ^ 3 ≤ Real.exp ‖y‖ := by
    refine (pow_le_pow_left₀ (by positivity) h1 3).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h3 : (1 + ‖y‖) ^ (3 : ℝ) = (1 + ‖y‖) ^ 3 := by
    exact_mod_cast Real.rpow_natCast (1 + ‖y‖) 3
  rw [h3]
  have h4 : (1 + ‖y‖) ^ 3 ≤ (3 * (‖y‖ / 3 + 1)) ^ 3 :=
    pow_le_pow_left₀ hy.le (by linarith [norm_nonneg y]) 3
  rw [mul_pow] at h4
  linarith

/-- The exponential kernel `e^{-b|a-y|}` is integrable. -/
private lemma integrable_exp_neg_mul_dist {b : ℝ} (hb : 0 < b) (a : ℂ) :
    Integrable fun y : ℂ ↦ Real.exp (-(b * dist a y)) := by
  have h := (integrable_exp_neg_norm.comp_smul hb.ne').comp_sub_left a
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  simp only [norm_smul, Real.norm_of_nonneg hb.le, dist_eq_norm]

/-- Scaling: the integral of `e^{-b|a-y|}` is `b⁻²` times that of `e^{-|y|}`. -/
private lemma integral_exp_neg_mul_dist {b : ℝ} (hb : 0 < b) (a : ℂ) :
    ∫ y : ℂ, Real.exp (-(b * dist a y)) = (∫ y : ℂ, Real.exp (-‖y‖)) / b ^ 2 := by
  have h1 : ∫ y : ℂ, Real.exp (-(b * dist a y)) = ∫ y : ℂ, Real.exp (-‖b • (a - y)‖) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      simp only [norm_smul, Real.norm_of_nonneg hb.le, dist_eq_norm])
  rw [h1, integral_sub_left_eq_self (fun y ↦ Real.exp (-‖b • y‖)) volume a,
    Measure.integral_comp_smul volume (fun y : ℂ ↦ Real.exp (-‖y‖)) b,
    Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul, inv_mul_eq_div]

namespace IsAdmissible

variable {Q : ℂ → WithTop ℝ}

/-! ### Convergence in the interior of the droplet -/

/-- The gap weight is nonnegative. -/
private lemma gapWeight_nonneg_aux (t : ℝ) (z : ℂ) : 0 ≤ gapWeight Q t z := by
  unfold gapWeight
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- The gap weight is at most `1`, since `Q̂ ≤ Q`. -/
private lemma gapWeight_le_one_aux (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    gapWeight Q t z ≤ 1 := by
  unfold gapWeight
  split_ifs with h
  · exact zero_le_one
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (sub_nonneg.2 (le_finitePart hQ h))))

/-- The reproducing kernel on the diagonal and the Lagrange functions of a Fekete set: the
functions `ℓ_a conj 𝐊ₙ(·, a)` have integral `1` and their sum is `𝐊ₙ(y, y)`. -/
private lemma exists_coupling (hQ : IsAdmissible Q) {n : ℕ} (hn : 0 < n) {F : Finset ℂ}
    (hF : IsFekete Q n F) : ∃ w : ℂ → ℂ → ℂ,
      (∀ a ∈ F, Integrable (w a) areaMeasure ∧ ∫ y, w a y ∂areaMeasure = 1) ∧
      (∀ y, ∑ a ∈ F, w a y = corrKernel Q n y y) ∧
      ∀ a ∈ F, ∀ y, ‖w a y‖ ≤ ‖corrKernel Q n a y‖ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hH := hQ.isL2Space_weightedPoly hn'
  obtain ⟨l, hmem, hdelta, hbound, hinterp⟩ := hQ.exists_lagrange hF
  refine ⟨fun a y ↦ l a y * conj (corrKernel Q n y a), fun a ha ↦ ⟨?_, ?_⟩, fun y ↦ ?_,
    fun a ha y ↦ ?_⟩
  · exact (hH.memLp _ (hmem a ha)).integrable_mul (hH.memLp _ (hH.kernel_mem a)).star
  · have h1 := hH.reproducing (hmem a ha) a
    rw [hdelta a ha a ha, ite_eq_left rfl] at h1
    exact h1
  · have h1 := hinterp _ (hH.kernel_mem y) y
    refine Eq.trans ?_ h1.symm
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change l a y * conj (kernel areaMeasure (weightedPoly Q n) y a) =
      kernel areaMeasure (weightedPoly Q n) a y * l a y
    rw [hH.conj_kernel, mul_comm]
  · have h1 : ‖l a y‖ ≤ 1 :=
      (hbound a ha y).trans (gapWeight_le_one_aux hQ (by positivity) y)
    rw [norm_mul, RCLike.norm_conj, corrKernel, corrKernel, ← hH.conj_kernel a y,
      RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- The droplet is not the whole plane. -/
private lemma nonempty_compl_droplet (hQ : IsAdmissible Q) : (droplet Q)ᶜ.Nonempty := by
  rw [nonempty_compl]
  intro h
  have : Bornology.IsBounded (univ : Set ℂ) := h ▸ hQ.isBounded_droplet
  exact NormedSpace.unbounded_univ ℝ ℂ this

/-- `n e^{-b√n} → 0`. -/
private lemma tendsto_natCast_mul_exp_neg_sqrt {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(b * √n))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr fun n ↦ ?_
  simp only [Function.comp, Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg n), neg_mul]

/-- The elementary inequality behind the estimate of `|f(a) - f(y)| |𝐊ₙ(a, y)|` when `a` is far
from the boundary of the droplet. -/
private lemma mul_le_of_kernel_le {C n c d D g δ η ε B Δ k : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hc : 0 < c) (hd : 0 ≤ d) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hk : k ≤ C * n * Real.exp (-(c * √n * min d D)) * g) (hD : δ ≤ D) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ ε + 2 * B) (hΔη : d < η → Δ ≤ ε) :
    Δ * k ≤ C * n * ((ε + 2 * B * Real.exp (-(c * η / 2 * √n))) *
      Real.exp (-(c * √n / 2 * d)) + (ε + 2 * B) * Real.exp (-(c * δ * √n)) * g) := by
  have h2 : k ≤ C * n * (Real.exp (-(c * √n * d)) + Real.exp (-(c * δ * √n)) * g) := by
    refine hk.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hn)
    rcases le_total d D with h | h
    · rw [min_eq_left h]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hg1).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hg0))
    · rw [min_eq_right h]
      refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hg0
      have := mul_le_mul_of_nonneg_left hD (show 0 ≤ c * √n by positivity)
      linarith
  have hcd : Real.exp (-(c * √n * d)) ≤ Real.exp (-(c * √n / 2 * d)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hd))
    exact half_le_self (by positivity)
  have h3 : Δ * Real.exp (-(c * √n * d)) ≤
      (ε + 2 * B * Real.exp (-(c * η / 2 * √n))) * Real.exp (-(c * √n / 2 * d)) := by
    have : 0 ≤ Real.exp (-(c * η / 2 * √n)) := (Real.exp_pos _).le
    rcases lt_or_ge d η with h | h
    · refine mul_le_mul ((hΔη h).trans (le_add_of_nonneg_right (by positivity))) hcd
        (Real.exp_pos _).le (by positivity)
    · have h4 : Real.exp (-(c * √n * d)) ≤
          Real.exp (-(c * η / 2 * √n)) * Real.exp (-(c * √n / 2 * d)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have := mul_le_mul_of_nonneg_left h (show 0 ≤ c * √n by positivity)
        linarith
      refine (mul_le_mul hΔ h4 (Real.exp_pos _).le (by positivity)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h7 : Real.exp (-(c * η / 2 * √n)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      nlinarith
  refine (mul_le_mul_of_nonneg_left h2 hΔ0).trans ?_
  rw [mul_left_comm, mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add h3 ?_) (mul_nonneg hC hn)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hΔ (Real.exp_pos _).le) hg0

/-- The estimate of `∫ |f(a) - f(y)| |𝐊ₙ(a, y)|` when `a` is far from the support of `f`. -/
private lemma integral_le_of_notMem_cthickening (hQ : IsAdmissible Q) {f : ℂ → ℝ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hsub : tsupport f ⊆ interior (droplet Q))
    {c C δ : ℝ} {n : ℕ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hn : 1 ≤ n) {a : ℂ}
    (hK : ∀ z ∈ droplet Q, ∀ w, ‖corrKernel Q n z w‖ ≤
      C * n * Real.exp (-(c * √n * min (dist z w) (infDist z (droplet Q)ᶜ))) *
        gapWeight Q (n / 2) w)
    (hfar : ∀ a ∈ cthickening δ (tsupport f), δ ≤ infDist a (droplet Q)ᶜ)
    (ha : a ∉ cthickening δ (tsupport f)) :
    ∫ y, |f a - f y| * ‖corrKernel Q n a y‖ ∂areaMeasure ≤
      C * (∫ y, |f y| ∂areaMeasure) * (n * Real.exp (-(c * δ * √n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfint : Integrable (fun y ↦ |f y|) areaMeasure :=
    (hf.integrable_of_hasCompactSupport hfs).abs.smul_measure ENNReal.ofReal_ne_top
  have hfa : f a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    ha (self_subset_cthickening _ h)
  have h1 : ∀ y, |f a - f y| * ‖corrKernel Q n a y‖ ≤
      C * n * Real.exp (-(c * δ * √n)) * |f y| := by
    intro y
    rw [hfa, zero_sub, abs_neg, mul_comm]
    by_cases hy : y ∈ tsupport f
    swap
    · simp [image_eq_zero_of_notMem_tsupport hy]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsymm : ‖corrKernel Q n a y‖ = ‖corrKernel Q n y a‖ := by
      have hH := hQ.isL2Space_weightedPoly hn0
      rw [corrKernel, corrKernel, ← hH.conj_kernel a y, RCLike.norm_conj]
    rw [hsymm]
    refine (hK y (interior_subset (hsub hy)) a).trans ?_
    have h2 : δ ≤ min (dist y a) (infDist y (droplet Q)ᶜ) := by
      refine le_min (not_lt.1 fun h ↦ ha ?_) (hfar y (self_subset_cthickening _ hy))
      exact mem_cthickening_of_dist_le a y δ _ hy (by rw [dist_comm]; exact h.le)
    have hg1 := gapWeight_le_one_aux hQ (show (0 : ℝ) ≤ n / 2 by positivity) a
    refine (mul_le_of_le_one_right (by positivity) hg1).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c * √n by positivity)
    linarith
  refine (integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (hfint.const_mul _) (ae_of_all _ h1)).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- Integration of a bound by an exponential kernel and an integrable function. -/
private lemma integral_le_of_le_exp_add {F g : ℂ → ℝ} {a : ℂ} {c C n e₁ e₂ G : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hn : 0 < n) (he₂ : 0 ≤ e₂) (hF0 : ∀ y, 0 ≤ F y)
    (hgi : Integrable g areaMeasure) (hgle : ∫ y, g y ∂areaMeasure ≤ G)
    (h : ∀ y, F y ≤ C * n * (e₁ * Real.exp (-(c * √n / 2 * dist a y)) + e₂ * g y)) :
    ∫ y, F y ∂areaMeasure ≤
      C * (Real.pi⁻¹ * (4 * (∫ y : ℂ, Real.exp (-‖y‖)) / c ^ 2)) * e₁ + e₂ * G * C * n := by
  have hb0 : 0 < c * √n / 2 := by
    have := Real.sqrt_pos.2 hn
    positivity
  have hei : Integrable (fun y ↦ Real.exp (-(c * √n / 2 * dist a y))) areaMeasure :=
    (integrable_exp_neg_mul_dist hb0 a).smul_measure ENNReal.ofReal_ne_top
  refine (integral_mono_of_nonneg (ae_of_all _ hF0)
    (((hei.const_mul e₁).add (hgi.const_mul e₂)).const_mul (C * n)) (ae_of_all _ h)).trans ?_
  have hval : C * n * (e₁ * ∫ y, Real.exp (-(c * √n / 2 * dist a y)) ∂areaMeasure) =
      C * (Real.pi⁻¹ * (4 * (∫ y : ℂ, Real.exp (-‖y‖)) / c ^ 2)) * e₁ := by
    have := Real.pi_pos
    rw [integral_areaMeasure, integral_exp_neg_mul_dist hb0, div_pow, mul_pow,
      Real.sq_sqrt hn.le]
    field_simp
    ring
  have h2 : C * n * (e₂ * ∫ y, g y ∂areaMeasure) ≤ e₂ * G * C * n := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgle he₂)
      (mul_nonneg hC hn.le)).trans_eq ?_
    ring
  have hsplit : ∫ y, C * n * (e₁ * Real.exp (-(c * √n / 2 * dist a y)) + e₂ * g y) ∂areaMeasure =
      C * n * (e₁ * ∫ y, Real.exp (-(c * √n / 2 * dist a y)) ∂areaMeasure) +
        C * n * (e₂ * ∫ y, g y ∂areaMeasure) := by
    rw [integral_const_mul, integral_add (hei.const_mul e₁) (hgi.const_mul e₂),
      integral_const_mul, integral_const_mul, mul_add]
  simp only [Pi.add_apply]
  rw [hsplit, hval]
  exact add_le_add le_rfl h2

/-- The differences `∑ f(a) - ∫ f 𝐊ₙ(y, y)` are `o(n)`: Lemma 2.10 (ii) and uniform continuity. -/
private lemma eventually_integral_sub_mul_kernel_le (hQ : IsAdmissible Q) {f : ℂ → ℝ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hsub : tsupport f ⊆ interior (droplet Q))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ a ∈ droplet Q,
      ∫ y, |f a - f y| * ‖corrKernel Q n a y‖ ∂areaMeasure ≤ ε := by
  obtain ⟨c, C, hc, hC, hdamp⟩ := hQ.lemma2_10_ii
  obtain ⟨G, hG⟩ := hQ.exists_integral_gapWeight_le
  obtain ⟨B, hB⟩ := hfs.exists_bound_of_continuous hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hG0 : 0 ≤ G := (integral_nonneg fun z ↦ gapWeight_nonneg_aux 1 z).trans (hG 1 le_rfl).2
  obtain ⟨δ', hδ', hthick⟩ := IsCompact.exists_cthickening_subset_open hfs isOpen_interior hsub
  set δ := δ' / 2 with hδdef
  have hδ : 0 < δ := half_pos hδ'
  have hScne := nonempty_compl_droplet hQ
  have hfar : ∀ a ∈ cthickening δ (tsupport f), δ ≤ infDist a (droplet Q)ᶜ := by
    intro a ha
    refine (le_infDist hScne).2 fun y hy ↦ not_lt.1 fun h ↦ hy (interior_subset (hthick ?_))
    have h1 : y ∈ cthickening δ (cthickening δ (tsupport f)) :=
      mem_cthickening_of_dist_le y a δ _ ha (by rw [dist_comm]; exact h.le)
    have h2 := cthickening_cthickening_subset hδ.le hδ.le (tsupport f) h1
    rwa [hδdef, add_halves] at h2
  set J := ∫ y : ℂ, Real.exp (-‖y‖) with hJ
  have := Real.pi_pos
  have : 0 ≤ J := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set A := C * (Real.pi⁻¹ * (4 * J / c ^ 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  set ε' := ε / (2 * (A + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have huc := hfs.uniformContinuous_of_continuous hf
  obtain ⟨η₀, hη₀, huc'⟩ := Metric.uniformContinuous_iff.1 huc ε' hε'0
  set η := min η₀ δ
  have hη0 : 0 < η := lt_min hη₀ hδ
  set I := ∫ y, |f y| ∂areaMeasure with hI
  have : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  set R : ℕ → ℝ := fun n ↦ A * (ε' + 2 * B * Real.exp (-(c * η / 2 * √n))) +
    (ε' + 2 * B) * G * C * (n * Real.exp (-(c * δ * √n))) +
      C * I * (n * Real.exp (-(c * δ * √n))) with hR
  have hRlim : Tendsto R atTop (𝓝 (A * ε')) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(c * η / 2 * √n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity))
    have h2 := tendsto_natCast_mul_exp_neg_sqrt (b := c * δ) (by positivity)
    simpa using ((((h1.const_mul (2 * B)).const_add ε').const_mul A).add
      (h2.const_mul ((ε' + 2 * B) * G * C))).add (h2.const_mul (C * I))
  have hlt : A * ε' < ε := by
    rw [hε', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hRlim.eventually_le_const hlt, eventually_ge_atTop 2] with n hnR hn2 a ha
  refine le_trans ?_ hnR
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hgi, hgle⟩ := hG (n / 2) (by linarith)
  set g := gapWeight Q (n / 2)
  have hg0 : ∀ y, 0 ≤ g y := gapWeight_nonneg_aux _
  have hg1 : ∀ y, g y ≤ 1 := gapWeight_le_one_aux hQ (by positivity)
  have hK : ∀ z ∈ droplet Q, ∀ y, ‖corrKernel Q n z y‖ ≤
      C * n * Real.exp (-(c * √n * min (dist z y) (infDist z (droplet Q)ᶜ))) * g y :=
    fun z hz y ↦ hdamp n (by linarith) z hz y
  have hIn : 0 ≤ C * I * (n * Real.exp (-(c * δ * √n))) := by positivity
  have hGn : 0 ≤ (ε' + 2 * B) * G * C * (n * Real.exp (-(c * δ * √n))) := by positivity
  by_cases hac : a ∈ cthickening δ (tsupport f)
  swap
  · refine (integral_le_of_notMem_cthickening hQ hf hfs hsub hc.le hC.le (by linarith)
      (hK := hdamp n (by linarith)) hfar hac).trans ?_
    rw [← hI, hR]
    have h2 : 0 ≤ A * (ε' + 2 * B * Real.exp (-(c * η / 2 * √n))) := by positivity
    linear_combination h2 + hGn
  set e1 := ε' + 2 * B * Real.exp (-(c * η / 2 * √n))
  set e2 := (ε' + 2 * B) * Real.exp (-(c * δ * √n)) with he2
  have h1 : ∀ y, |f a - f y| * ‖corrKernel Q n a y‖ ≤
      C * n * (e1 * Real.exp (-(c * √n / 2 * dist a y)) + e2 * g y) := by
    intro y
    have hdiff : |f a - f y| ≤ ε' + 2 * B := by
      have h3 := (norm_sub_le (f a) (f y)).trans (add_le_add (hB a) (hB y))
      rw [Real.norm_eq_abs] at h3
      linarith
    refine mul_le_of_kernel_le hC.le hn0.le hc dist_nonneg (hg0 y) (hg1 y) hε'0.le hB0 hη0.le
      (hK a ha y) (hfar a hac) (abs_nonneg _) hdiff fun h ↦ ?_
    have := huc' (a := a) (b := y) (h.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at this
    exact this.le
  refine (integral_le_of_le_exp_add hc hC.le hn0 (by positivity : 0 ≤ e2) (fun y ↦ mul_nonneg
    (abs_nonneg _) (norm_nonneg _)) hgi hgle
    h1).trans ?_
  rw [hR, ← hJ, ← hA, he2]
  linear_combination hIn

/-- The diagonal of the kernel: `∫ f 𝐊ₙ(y, y) dA / n → ∫ f dσ`. -/
private lemma tendsto_integral_mul_kernel_diag (hQ : IsAdmissible Q) {f : ℂ → ℝ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hsub : tsupport f ⊆ interior (droplet Q)) :
    Tendsto (fun n : ℕ ↦ ∫ y, (f y : ℂ) * ((n : ℂ)⁻¹ * corrKernel Q n y y) ∂areaMeasure) atTop
      (𝓝 ((∫ y, f y ∂equilibriumMeasure Q : ℝ) : ℂ)) := by
  have hS : MeasurableSet (droplet Q) := hQ.isCompact_droplet.measurableSet
  have hval : ((∫ y, f y ∂equilibriumMeasure Q : ℝ) : ℂ) =
      ∫ y, (f y : ℂ) * (((droplet Q).indicator (lap Q) y : ℝ) : ℂ) ∂areaMeasure := by
    have h1 : ∫ y, f y ∂equilibriumMeasure Q =
        ∫ y, f y * (droplet Q).indicator (lap Q) y ∂areaMeasure := by
      rw [integral_equilibriumMeasure hQ, integral_areaMeasure, ← integral_indicator hS]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ droplet Q
      · simp only [indicator_of_mem hy, mul_comm]
      · simp only [indicator_of_notMem hy, mul_zero]
    rw [h1, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [hval]
  obtain ⟨C, hC, hb⟩ := hQ.lemma2_10_i one_pos
  have hmeas : ∀ n : ℕ, 0 < n →
      AEStronglyMeasurable (fun y ↦ corrKernel Q n y y) areaMeasure := by
    intro n hn
    have hH := hQ.isL2Space_weightedPoly (Nat.cast_pos.2 hn : (0 : ℝ) < n)
    obtain ⟨b, hbs⟩ := hH.exists_isONB
    simp only [corrKernel, hH.kernel_eq_sum hbs]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    have h1 := (hH.memLp _ (b j).property).aestronglyMeasurable
    exact h1.mul h1.star
  have hfc : Integrable (fun y ↦ C * ‖f y‖) areaMeasure :=
    ((hf.integrable_of_hasCompactSupport hfs).norm.const_mul C).smul_measure
      ENNReal.ofReal_ne_top
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hfc (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Complex.continuous_ofReal.comp hf).aestronglyMeasurable.mul
      ((hmeas n hn).const_mul _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all _ fun y ↦ ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ‖corrKernel Q n y y‖ ≤ C * n := by
      refine (hb n (by exact_mod_cast hn) y y).trans ?_
      have h2 := gapWeight_le_one_aux hQ (show (0 : ℝ) ≤ n / 2 by positivity) y
      have h3 := gapWeight_nonneg_aux (Q := Q) (n / 2) y
      exact (mul_le_of_le_one_right (mul_nonneg (by positivity) h3) h2).trans
        (mul_le_of_le_one_right (by positivity) h2)
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rwa [inv_mul_le_iff₀ hn0, mul_comm (n : ℝ)]
  by_cases hy : y ∈ tsupport f
  swap
  · simp [image_eq_zero_of_notMem_tsupport hy]
  refine Tendsto.const_mul _ ?_
  have hyS : y ∈ droplet Q := interior_subset (hsub hy)
  have hd : 0 < infDist y (droplet Q)ᶜ := by
    refine (infDist_pos_iff_notMem_closure (nonempty_compl_droplet hQ)).1 ?_
    rw [closure_compl, notMem_compl_iff]
    exact hsub hy
  rw [indicator_of_mem hyS]
  have hself : ∀ n : ℕ, 0 < n → corrKernel Q n y y = (‖corrKernel Q n y y‖ : ℂ) := by
    intro n hn
    have hH := hQ.isL2Space_weightedPoly (Nat.cast_pos.2 hn : (0 : ℝ) < n)
    have h1 := hH.integral_norm_kernel_sq y
    have h2 : 0 ≤ ∫ z, ‖kernel areaMeasure (weightedPoly Q n) y z‖ ^ 2 ∂areaMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [corrKernel, ← h1, Complex.norm_of_nonneg h2]
  have hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ‖corrKernel Q n y y‖) atTop (𝓝 (lap Q y)) := by
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    obtain ⟨M, t₀, h⟩ := hQ.exists_asymptotics (R := 0) (half_pos hη)
    have hbig : Tendsto (fun n : ℕ ↦ √n * infDist y (droplet Q)ᶜ) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hd
    filter_upwards [hbig.eventually_ge_atTop M, tendsto_natCast_atTop_atTop.eventually_ge_atTop t₀,
      eventually_gt_atTop 0] with n h1 h2 hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hmem : y ∈ closedBall y (0 / √n) := by simp
    have h3 := h n h2 y hyS h1 y hmem y hmem
    have h4 : (n : ℝ)⁻¹ * ‖corrKernel Q n y y‖ - lap Q y =
        (n : ℝ)⁻¹ * (‖corrKernel Q n y y‖ - n * lap Q y) := by
      rw [mul_sub, inv_mul_cancel_left₀ hn0.ne']
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, neg_zero, Real.exp_zero, mul_one] at h3
    rw [Real.dist_eq, h4, abs_mul, abs_of_pos (inv_pos.2 hn0), inv_mul_lt_iff₀ hn0]
    have := mul_pos hη hn0
    linarith
  refine (Complex.continuous_ofReal.tendsto _ |>.comp hnorm).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp, Complex.ofReal_mul, ← hself n hn, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Convergence of the counting measures of the Fekete sets for functions with compact support in
the interior of the droplet. -/
private theorem tendsto_sum_of_tsupport_subset_interior (hQ : IsAdmissible Q)
    {F : ℕ → Finset ℂ} (hF : ∀ n, IsFekete Q n (F n)) {f : ℂ → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) (hsub : tsupport f ⊆ interior (droplet Q)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ z ∈ F n, f z) atTop
      (𝓝 (∫ z, f z ∂equilibriumMeasure Q)) := by
  have hdiag := tendsto_integral_mul_kernel_diag hQ hf hfs hsub
  have hdiff : Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ * ∑ z ∈ F n, f z : ℝ) : ℂ) -
      ∫ y, (f y : ℂ) * ((n : ℂ)⁻¹ * corrKernel Q n y y) ∂areaMeasure) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [eventually_integral_sub_mul_kernel_le hQ hf hfs hsub (half_pos hε),
      eventually_ge_atTop 2] with n h1 hn2
    have hn : 0 < n := by lia
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hH := hQ.isL2Space_weightedPoly hn0
    obtain ⟨w, hw, hsum, hle⟩ := exists_coupling hQ hn (hF n)
    obtain ⟨B, hB⟩ := hfs.exists_bound_of_continuous hf
    have hfw : ∀ a ∈ F n, Integrable (fun y ↦ (f y : ℂ) * w a y) areaMeasure := fun a ha ↦
      (hw a ha).1.bdd_mul (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
        (ae_of_all _ fun y ↦ (Complex.norm_real _).le.trans (hB y))
    have hfaw : ∀ a ∈ F n, Integrable (fun y ↦ (f a : ℂ) * w a y) areaMeasure := fun a ha ↦
      (hw a ha).1.const_mul _
    have h2 : ∫ y, (f y : ℂ) * ((n : ℂ)⁻¹ * corrKernel Q n y y) ∂areaMeasure =
        (n : ℂ)⁻¹ * ∑ a ∈ F n, ∫ y, (f y : ℂ) * w a y ∂areaMeasure := by
      rw [← integral_finsetSum _ hfw, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [← hsum, ← Finset.mul_sum]
      ring
    have h3 : (((n : ℝ)⁻¹ * ∑ z ∈ F n, f z : ℝ) : ℂ) =
        (n : ℂ)⁻¹ * ∑ a ∈ F n, ∫ y, (f a : ℂ) * w a y ∂areaMeasure := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [integral_const_mul, (hw a ha).2, mul_one]
    have h4 : ∀ a ∈ F n, ‖∫ y, (f a : ℂ) * w a y ∂areaMeasure -
        ∫ y, (f y : ℂ) * w a y ∂areaMeasure‖ ≤ ε / 2 := by
      intro a ha
      have haS := hQ.theorem1_1_subset (hF n) ha
      have hKi : Integrable (fun y ↦ |f a - f y| * ‖corrKernel Q n a y‖) areaMeasure := by
        obtain ⟨C, hC, hbd⟩ := hQ.lemma2_10_i one_pos
        obtain ⟨G, hG⟩ := hQ.exists_integral_gapWeight_le
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hKm : AEStronglyMeasurable (fun y ↦ corrKernel Q n a y) areaMeasure := by
          have h5 := (hH.memLp _ (hH.kernel_mem a)).aestronglyMeasurable
          refine (Complex.continuous_conj.comp_aestronglyMeasurable h5).congr
            (ae_of_all _ fun y ↦ ?_)
          exact hH.conj_kernel y a
        have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hgi2 : Integrable (fun y ↦ 2 * B * (C * n) * gapWeight Q (n / 2) y) areaMeasure :=
          (hG (n / 2) (by linarith)).1.const_mul _
        refine hgi2.mono' ((continuous_const.sub hf).abs.aestronglyMeasurable.mul hKm.norm)
          (ae_of_all _ fun y ↦ ?_)
        rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_abs, mul_assoc (2 * B)]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) ?_
        · have h6 := (norm_sub_le (f a) (f y)).trans (add_le_add (hB a) (hB y))
          rw [Real.norm_eq_abs] at h6
          linarith
        · refine (hbd n hn1 a y).trans ?_
          have h6 := gapWeight_le_one_aux hQ (show (0 : ℝ) ≤ n / 2 by positivity) a
          have h7 := gapWeight_nonneg_aux (Q := Q) (n / 2) y
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) h6) h7
        · have := (norm_nonneg _).trans (hB 0)
          positivity
      rw [← integral_sub (hfaw a ha) (hfw a ha)]
      refine (norm_integral_le_of_norm_le hKi (ae_of_all _ fun y ↦ ?_)).trans (h1 a haS)
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hle a ha y) (abs_nonneg _)
    rw [dist_zero_right, h2, h3, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast, inv_mul_lt_iff₀ hn0]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum h4)).trans_lt ?_
    rw [Finset.sum_const, hQ.card_fekete (hF n), nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left (half_lt_self hε) hn0
  have h := hdiff.add hdiag
  simp only [sub_add_cancel, zero_add] at h
  have h' := (Complex.continuous_re.tendsto _).comp h
  simpa only [Function.comp_def, Complex.ofReal_re] using h'

/-- **Theorem 1.1 (2)**: the normalized counting measures of the Fekete sets converge to the
equilibrium measure, which is a probability measure. -/
theorem theorem1_1_tendsto (hQ : IsAdmissible Q)
    {F : ℕ → Finset ℂ} (hF : ∀ n, IsFekete Q n (F n)) :
    equilibriumMeasure Q univ = 1 ∧ ∀ f : ℂ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ z ∈ F n, f z) atTop
        (𝓝 (∫ z, f z ∂equilibriumMeasure Q)) := by
  have hmass := equilibriumMeasure_univ hQ
  have : IsProbabilityMeasure (equilibriumMeasure Q) := ⟨hmass⟩
  refine ⟨hmass, fun g ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  set σ := equilibriumMeasure Q with hσ
  have hcompl : σ (interior (droplet Q))ᶜ = 0 := by
    have h1 : areaMeasure.restrict (droplet Q) (interior (droplet Q))ᶜ = 0 := by
      rw [Measure.restrict_apply isOpen_interior.measurableSet.compl, areaMeasure,
        smul_apply, inter_comm, ← sdiff_eq, volume_droplet_diff_interior hQ, smul_zero]
    exact withDensity_absolutelyContinuous _ _ h1
  have hint1 : σ (interior (droplet Q)) = 1 :=
    (prob_compl_eq_zero_iff isOpen_interior.measurableSet).1 hcompl
  have : 0 < ‖g‖ + 1 := by positivity
  set ε₀ := ε / (4 * (‖g‖ + 1)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀' : (‖g‖ + 1) * ε₀ = ε / 4 := by
    rw [hε₀]
    field_simp
  obtain ⟨K, hKU, hK, hKσ⟩ := isOpen_interior.exists_lt_isCompact (μ := σ)
    (show ENNReal.ofReal (1 - ε₀) < σ (interior (droplet Q)) by
      rw [hint1]
      exact ENNReal.ofReal_lt_one.2 (by linarith))
  obtain ⟨φ, hφK, hφc, hφs, hφ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_interior hKU
  replace hφc : HasCompactSupport φ := hφc
  have hφi : Integrable φ σ := φ.continuous.integrable_of_hasCompactSupport hφc
  have hφσ : 1 - ε₀ < ∫ z, φ z ∂σ := by
    have h1 : σ.real K ≤ ∫ z, φ z ∂σ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) hφi fun z ↦ ?_
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, Pi.one_apply, hφK hz, Pi.one_apply]
      · rw [indicator_of_notMem hz]
        exact (hφ01 z).1
    refine lt_of_lt_of_le ?_ h1
    have h2 := ENNReal.toReal_strict_mono (measure_ne_top σ K) hKσ
    rw [ENNReal.toReal_ofReal'] at h2
    exact (le_max_left _ _).trans_lt h2
  have hgφ := tendsto_sum_of_tsupport_subset_interior hQ hF (f := fun z ↦ g z * φ z)
    (g.continuous.mul φ.continuous) hφc.mul_left
    ((tsupport_mul_subset_right (f := g) (g := φ)).trans hφs)
  have hφ := tendsto_sum_of_tsupport_subset_interior hQ hF φ.continuous hφc hφs
  rw [← hσ] at hgφ hφ
  filter_upwards [Metric.tendsto_nhds.1 hgφ (ε / 4) (by positivity),
    Metric.tendsto_nhds.1 hφ ε₀ hε₀0, eventually_gt_atTop 0] with n h1 h2 hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Real.dist_eq] at h1 h2 ⊢
  have h3 : |(n : ℝ)⁻¹ * ∑ z ∈ F n, g z - (n : ℝ)⁻¹ * ∑ z ∈ F n, g z * φ z| ≤
      ‖g‖ * (1 - (n : ℝ)⁻¹ * ∑ z ∈ F n, φ z) := by
    have h4 : (1 : ℝ) = (n : ℝ)⁻¹ * ∑ _z ∈ F n, (1 : ℝ) := by
      rw [Finset.sum_const, hQ.card_fekete (hF n), nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hn0.ne']
    conv_rhs => rw [h4]
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.2 hn0), mul_left_comm, Finset.mul_sum _ _ ‖g‖]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun z _ ↦ ?_)) (inv_nonneg.2 hn0.le)
    have h5 : 0 ≤ 1 - φ z := sub_nonneg.2 (hφ01 z).2
    rw [← mul_one_sub, abs_mul, abs_of_nonneg h5]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm z) h5
  have h6 : |∫ z, g z ∂σ - ∫ z, g z * φ z ∂σ| ≤ ‖g‖ * (1 - ∫ z, φ z ∂σ) := by
    have hgi : Integrable g σ := g.integrable σ
    have hgφi : Integrable (fun z ↦ g z * φ z) σ :=
      (g.continuous.mul φ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have h7 : ∫ z, ‖g‖ * (1 - φ z) ∂σ = ‖g‖ * (1 - ∫ z, φ z ∂σ) := by
      rw [integral_const_mul, integral_sub (integrable_const _) hφi, integral_const,
        probReal_univ, one_smul]
    rw [← integral_sub hgi hgφi, ← h7, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((integrable_const _).sub hφi).const_mul _)
      (ae_of_all _ fun z ↦ ?_)
    have h5 : 0 ≤ 1 - φ z := sub_nonneg.2 (hφ01 z).2
    rw [← mul_one_sub, norm_mul, Real.norm_of_nonneg h5]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm z) h5
  have h8 : ‖g‖ * (1 - (n : ℝ)⁻¹ * ∑ z ∈ F n, φ z) ≤ ‖g‖ * (2 * ε₀) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := (abs_lt.1 h2).1
    linarith
  have h9 : ‖g‖ * (1 - ∫ z, φ z ∂σ) ≤ ‖g‖ * ε₀ :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have h10 := h3.trans h8
  have h11 := h6.trans h9
  rw [abs_le] at h10 h11
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith

end IsAdmissible

end WeightedFekete

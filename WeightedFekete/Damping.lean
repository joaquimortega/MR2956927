/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.DampingL2
import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Off-diagonal damping of the correlation kernel

Lemma 2.10 (ii), which the paper quotes from Ameur–Hedenmalm–Makarov.

The `L²` estimate is in `WeightedFekete.DampingL2`. It gives the pointwise estimate in the droplet;
outside the droplet one compares `log |𝐊ₜ(·, z) e^{tQ/2}|` with `Q̂`.

## Implementation notes

* In the comparison function the cut-off `χ` vanishes near `z` (in the blueprint it equals
  `|ζ - z|² / d²` there); only `χ ≤ 1`, `χ = 0` near `z` and `χ = 1` far from `z` are used.
* The maximum `max(|p|² / (Ct)², ε)` is taken with `ε = e^{t(-K - a)}`, where `-K ≤ Q` near the
  droplet and `a` is the coefficient of `χ`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace WeightedFekete.IsAdmissible

open AnalysisToolkit
open scoped ComplexConjugate ContDiff

variable {Q : ℂ → WithTop ℝ}

/-! ### Pointwise decay -/

/-- The estimate of Lemma 2.10 (ii) when both points are in the droplet. -/
private theorem exists_norm_corrKernel_le_droplet (hQ : IsAdmissible Q) : ∃ c C : ℝ, 0 < c ∧
    0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ z ∈ droplet Q, ∀ w ∈ droplet Q, ‖corrKernel Q t w z‖ ≤
      C * t * Real.exp (-(c * √t * min (dist z w) (infDist z (droplet Q)ᶜ))) := by
  obtain ⟨c, C, hc, hC, hL2⟩ := exists_setIntegral_norm_corrKernel_sq_le hQ
  obtain ⟨C₁, hC₁, hi⟩ := hQ.lemma2_10_i one_pos
  obtain ⟨r₀, C₀, hr₀, hC₀, hloc⟩ := hQ.exists_norm_sq_le_setIntegral_ball
  set r₁ := min r₀ 1
  have hr₁ : 0 < r₁ := lt_min hr₀ one_pos
  set C₃ := √(C₀ / r₁ ^ 2 * (C * Real.exp c)) with hC₃
  refine ⟨c / 2, max C₃ (C₁ * Real.exp (c / 2)), by positivity,
    lt_max_of_lt_right (by positivity), fun t ht z hz w hw ↦ ?_⟩
  set m := min (dist z w) (infDist z (droplet Q)ᶜ)
  have ht0 : 0 < t := one_pos.trans_le ht
  have hsq := Real.sqrt_pos.2 ht0
  have hH := hQ.isL2Space_weightedPoly ht0
  have hsymm (x y : ℂ) : ‖corrKernel Q t x y‖ = ‖corrKernel Q t y x‖ := by
    rw [corrKernel, corrKernel, ← hH.conj_kernel x y, RCLike.norm_conj]
  rcases le_or_gt (√t * m) 1 with h | h
  · have h1 := hi t ht w z
    rw [gapWeight_of_mem_droplet _ hz, gapWeight_of_mem_droplet _ hw, mul_one, mul_one] at h1
    have h2 : 1 ≤ Real.exp (c / 2) * Real.exp (-(c / 2 * √t * m)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, mul_assoc]
      linarith [mul_le_mul_of_nonneg_left h (half_pos hc).le]
    calc ‖corrKernel Q t w z‖ ≤ C₁ * t * (Real.exp (c / 2) * Real.exp (-(c / 2 * √t * m))) :=
          h1.trans (le_mul_of_one_le_right (by positivity) h2)
      _ = C₁ * Real.exp (c / 2) * t * Real.exp (-(c / 2 * √t * m)) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _
  set s := r₁ / √t with hs
  have hs0 : 0 < s := by positivity
  have hsm : s ≤ m := by
    rw [hs, div_le_iff₀ hsq, mul_comm]
    exact (min_le_right _ _).trans h.le
  have hsr : s ≤ r₀ := by
    refine le_trans ?_ (min_le_left r₀ 1)
    exact div_le_self hr₁.le (Real.one_le_sqrt.2 ht)
  have hts : t * s ^ 2 = r₁ ^ 2 := by
    rw [hs, div_pow, Real.sq_sqrt ht0.le]
    field_simp
  have h1 := hloc t ht0 _ (hH.kernel_mem z) w (self_subset_cthickening _ hw) s hs0 hsr
    (hts ▸ pow_le_one₀ hr₁.le (min_le_right _ _))
  have hsub : ball w s ⊆ (ball z (m - s))ᶜ := by
    intro v hv
    rw [mem_ball] at hv
    rw [mem_compl_iff, mem_ball, not_lt]
    have h2 := dist_triangle z v w
    rw [dist_comm z v] at h2
    linarith [min_le_left (dist z w) (infDist z (droplet Q)ᶜ)]
  have h2 := hL2 t ht z hz (m - s) (sub_nonneg.2 hsm)
    ((sub_le_self _ hs0.le).trans (min_le_right _ _))
  have h3 : ∫ v in ball w s, ‖corrKernel Q t v z‖ ^ 2 ∂areaMeasure ≤
      C * t * Real.exp (-(c * √t * (m - s))) := by
    refine le_trans ?_ h2
    simp_rw [hsymm _ z]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun v ↦ by positivity) (ae_of_all _ hsub)
    simp_rw [hsymm z]
    exact ((hH.memLp _ (hH.kernel_mem z)).integrable_norm_pow two_ne_zero).integrableOn
  have h4 : Real.exp (-(c * √t * (m - s))) ≤ Real.exp c * Real.exp (-(c * √t * m)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h5 : √t * s ≤ 1 := by
      rw [hs, mul_div_cancel₀ _ hsq.ne']
      exact min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h5 hc.le]
  have h6 : ‖corrKernel Q t w z‖ ^ 2 ≤ (C₃ * t * Real.exp (-(c / 2 * √t * m))) ^ 2 := by
    have e : C₀ / s ^ 2 = C₀ / r₁ ^ 2 * t := by
      rw [← hts]
      field_simp
    have e2 : (C₃ * t * Real.exp (-(c / 2 * √t * m))) ^ 2 =
        C₀ / r₁ ^ 2 * t * (C * t * (Real.exp c * Real.exp (-(c * √t * m)))) := by
      rw [mul_pow, mul_pow, hC₃, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul,
        show ((2 : ℕ) : ℝ) * -(c / 2 * √t * m) = -(c * √t * m) by push_cast; ring]
      ring
    rw [e2, ← e]
    exact h1.trans (mul_le_mul_of_nonneg_left (h3.trans (by gcongr)) (by positivity))
  refine (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h6).trans ?_
  gcongr
  exact le_max_left _ _

/-- The cut-off `χ(ζ) = Θ₁(|ζ - z|²/d²)` of the comparison function. -/
private theorem exists_cutoff : ∃ B : ℝ, 0 < B ∧ ∀ (z : ℂ) (d : ℝ), 0 < d → ∃ χ : ℂ → ℝ,
    ContDiff ℝ 2 χ ∧ (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧ (∀ w, 8 * dist w z ≤ d → χ w = 0) ∧
    (∀ w, 3 / 8 * d < dist w z → χ w = 1 ∧ ddbar χ w = 0) ∧ ∀ w, |ddbar χ w| ≤ B / d ^ 2 := by
  set Θ : ℝ → ℝ := fun x ↦ 1 - smoothCutoff (1 / 64) (9 / 64) x with hΘ
  have hΘc : ContDiff ℝ 2 Θ :=
    contDiff_const.sub ((contDiff_smoothCutoff _ _).of_le (by simp))
  have hΘ1 : ContDiff ℝ 1 (deriv Θ) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) Θ from hΘc)).2.2
  have hL : Continuous fun x ↦ deriv Θ x + x * deriv (deriv Θ) x :=
    hΘ1.continuous.add (continuous_id.mul (hΘ1.continuous_deriv le_rfl))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hL.continuousOn
  refine ⟨max B 1, by positivity, fun z d hd ↦ ?_⟩
  set F : ℝ → ℝ := fun y ↦ Θ (y / d ^ 2) with hF
  have hFc : ContDiff ℝ 2 F := hΘc.comp (contDiff_id.div_const _)
  set χ : ℂ → ℝ := fun w ↦ F (‖w - z‖ ^ 2) with hχ
  have hχc : ContDiff ℝ 2 χ :=
    (hFc.comp (contDiff_norm_sq ℝ)).comp (contDiff_id.sub contDiff_const)
  have hfar (w : ℂ) (hw : 3 / 8 * d < dist w z) : χ w = 1 := by
    have h : 9 / 64 ≤ ‖w - z‖ ^ 2 / d ^ 2 := by
      rw [← dist_eq_norm, le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) hw.le 2]
    simp only [hχ, hF, hΘ, smoothCutoff_of_ge (show (1 : ℝ) / 64 < 9 / 64 by norm_num) h, sub_zero]
  have hdd (w : ℂ) : ddbar χ w = (deriv Θ (‖w - z‖ ^ 2 / d ^ 2) +
      ‖w - z‖ ^ 2 / d ^ 2 * deriv (deriv Θ) (‖w - z‖ ^ 2 / d ^ 2)) / d ^ 2 := by
    have h1 : deriv F = fun y ↦ deriv Θ (y / d ^ 2) / d ^ 2 := by
      funext y
      have h := ((hΘc.differentiable two_ne_zero (y / d ^ 2)).hasDerivAt).comp y
        ((hasDerivAt_id y).div_const (d ^ 2))
      rw [mul_one_div] at h
      exact h.deriv
    have h2 (y : ℝ) : deriv (deriv F) y = deriv (deriv Θ) (y / d ^ 2) / d ^ 2 / d ^ 2 := by
      have h := (((hΘ1.differentiable one_ne_zero (y / d ^ 2)).hasDerivAt).comp y
        ((hasDerivAt_id y).div_const (d ^ 2))).div_const (d ^ 2)
      rw [mul_one_div] at h
      rw [h1]
      exact h.deriv
    have e := ddbar_comp_sub (fun u ↦ F (‖u‖ ^ 2)) z w
    rw [hχ, e, ddbar_comp_norm_sq hFc.contDiffAt, h2, h1]
    ring
  refine ⟨χ, hχc, fun w ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ⟨hfar w hw, ?_⟩, fun w ↦ ?_⟩
  · have h := smoothCutoff_mem_Icc (1 / 64) (9 / 64) (‖w - z‖ ^ 2 / d ^ 2)
    exact ⟨sub_nonneg.2 h.2, sub_le_self _ h.1⟩
  · have h : ‖w - z‖ ^ 2 / d ^ 2 ≤ 1 / 64 := by
      rw [← dist_eq_norm, div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) hw 2]
    simp only [hχ, hF, hΘ, smoothCutoff_of_le (show (1 : ℝ) / 64 < 9 / 64 by norm_num) h, sub_self]
  · have h : χ =ᶠ[𝓝 w] fun _ ↦ 1 := by
      have ho : IsOpen {v : ℂ | 3 / 8 * d < dist v z} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      exact eventually_of_mem (ho.mem_nhds hw) hfar
    rw [ddbar_congr h, ddbar_const]
  · rw [hdd, abs_div, abs_of_pos (show 0 < d ^ 2 by positivity)]
    gcongr
    set x := ‖w - z‖ ^ 2 / d ^ 2
    have hx0 : 0 ≤ x := by positivity
    by_cases hx1 : x ≤ 1
    · exact (hB x ⟨hx0, hx1⟩).trans (le_max_left _ _)
    have h1 : deriv Θ =ᶠ[𝓝 x] fun _ ↦ 0 := by
      refine eventually_of_mem (Ioi_mem_nhds (not_le.1 hx1)) fun y hy ↦ ?_
      have : Θ =ᶠ[𝓝 y] fun _ ↦ 1 := by
        refine eventually_of_mem (Ioi_mem_nhds (mem_Ioi.1 hy)) fun v hv ↦ ?_
        have h : (9 : ℝ) / 64 ≤ v := le_trans (by norm_num) (le_of_lt hv)
        simp only [hΘ, smoothCutoff_of_ge (show (1 : ℝ) / 64 < 9 / 64 by norm_num) h, sub_zero]
      rw [this.deriv_eq, deriv_const]
    rw [h1.self_of_nhds, h1.deriv_eq, deriv_const, mul_zero, add_zero, abs_zero]
    positivity

/-- `log max(|p|²/M², ε)` grows at most like `t log⁺ |ζ|²` if `deg p < t`. -/
private theorem exists_log_max_le {t M ε : ℝ} (ht : 0 < t) (hε : 0 < ε) {p : Polynomial ℂ}
    (hp : p ∈ Polynomial.degreeLT ℂ ⌈t⌉₊) : ∃ C : ℝ, ∀ ζ : ℂ,
      Real.log (max (‖p.eval ζ‖ ^ 2 / M ^ 2) ε) ≤ t * Real.posLog (‖ζ‖ ^ 2) + C := by
  set S := ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ with hS
  set N := max ((S ^ 2) / M ^ 2) (max ε 1) with hN
  have hN1 : 1 ≤ N := (le_max_right ε 1).trans (le_max_right _ _)
  refine ⟨Real.log N, fun ζ ↦ ?_⟩
  set R := max 1 ‖ζ‖ with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hlog : Real.posLog (‖ζ‖ ^ 2) = 2 * Real.log R := by
    rw [Real.posLog_eq_log_max_one (by positivity),
      show max 1 (‖ζ‖ ^ 2) = R ^ 2 by
        rcases le_total 1 ‖ζ‖ with h | h
        · rw [hR, max_eq_right h, max_eq_right (one_le_pow₀ h)]
        · rw [hR, max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) h), one_pow],
      Real.log_pow, Nat.cast_ofNat]
  have hrp : 1 ≤ R ^ t := Real.one_le_rpow hR1 ht.le
  have hev : ‖p.eval ζ‖ ≤ S * R ^ t := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [Polynomial.eval_zero, norm_zero]
      positivity
    have hdeg : (p.natDegree : ℝ) ≤ t := by
      have h := (Polynomial.natDegree_lt_iff_degree_lt hp0).2 (Polynomial.mem_degreeLT.1 hp)
      exact (Nat.lt_ceil.1 h).le
    rw [Polynomial.eval_eq_sum_range, hS, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖ζ‖ ^ i ≤ R ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ R ^ p.natDegree := pow_le_pow_right₀ hR1 (Finset.mem_range_succ_iff.1 hi)
      _ = R ^ (p.natDegree : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ R ^ t := Real.rpow_le_rpow_of_exponent_le hR1 hdeg
  have h1 : max (‖p.eval ζ‖ ^ 2 / M ^ 2) ε ≤ N * (R ^ t) ^ 2 := by
    refine max_le ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      rw [div_mul_eq_mul_div, ← mul_pow]
      gcongr
    · exact ((le_max_left ε 1).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hrp))
  refine (Real.log_le_log (lt_max_of_lt_right hε) h1).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow (by positivity), hlog, Nat.cast_ofNat]
  ring

/-- The comparison function: a subharmonic function below `Q̂ + const` which equals
`(1 - η)(t⁻¹ log max(|p|²/M², ε) + a χ) + η φ / t`. -/
private theorem comparison_le (hQ : IsAdmissible Q) {t M ε a η C₀ : ℝ} (ht : 0 < t) (hM : 0 < M)
    (hε : 0 < ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {p : Polynomial ℂ}
    (hp : p ∈ Polynomial.degreeLT ℂ ⌈t⌉₊) {χ φ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hφ : ContDiff ℝ 2 φ) (hχ1 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1) (ha : 0 ≤ a)
    (hdd : ∀ w, 0 ≤ (1 - η) * a * ddbar χ w + η / t * ddbar φ w)
    (hφg : ∃ C' : ℝ, ∀ w, φ w ≤ t * Real.posLog (‖w‖ ^ 2) + C')
    (hφQ : ∀ w, Q w ≠ ⊤ → φ w ≤ t * finitePart Q w + C₀)
    (hS : ∀ v ∈ droplet Q, max (‖p.eval v‖ ^ 2 / M ^ 2) ε ≤
      Real.exp (t * (finitePart Q v - a * χ v))) (w : ℂ) :
    (1 - η) * (t⁻¹ * Real.log (max (‖p.eval w‖ ^ 2 / M ^ 2) ε) + a * χ w) + η / t * φ w ≤
      equilibriumPotential Q w + η * C₀ / t := by
  have h1η : 0 ≤ 1 - η := sub_nonneg.2 hη1
  set L : ℂ → ℝ := fun w ↦ Real.log (max (‖p.eval w‖ ^ 2 / M ^ 2) ε) with hL
  set H : ℂ → ℝ := fun w ↦ (1 - η) * a * χ w + η / t * φ w with hH
  set W : ℂ → ℝ := fun w ↦ (1 - η) * (t⁻¹ * L w + a * χ w) + η / t * φ w with hW
  have hHsub : IsSubharmonic H := by
    refine isSubharmonic_of_ddbar_nonneg
      ((contDiff_const.mul hχ).add (contDiff_const.mul hφ)) fun w ↦ ?_
    have h1 : ddbar H w = ddbar (fun w ↦ (1 - η) * a * χ w) w +
        ddbar (fun w ↦ η / t * φ w) w :=
      ddbar_add (contDiffAt_const.mul hχ.contDiffAt) (contDiffAt_const.mul hφ.contDiffAt)
    rw [h1, ddbar_const_mul, ddbar_const_mul]
    exact hdd w
  have hLsub : IsSubharmonic fun w ↦ (1 - η) * t⁻¹ * L w := by
    have hM2 : 0 < M ^ 2 := by positivity
    have h := isSubharmonic_log_max p (a := (1 - η) * t⁻¹) (ε := ε * M ^ 2)
      (mul_nonneg h1η (inv_nonneg.2 ht.le)) (by positivity)
      (-((1 - η) * t⁻¹ * Real.log (M ^ 2)))
    have e : (fun w ↦ (1 - η) * t⁻¹ * L w) = fun w ↦ (1 - η) * t⁻¹ *
        Real.log (max (‖p.eval w‖ ^ 2) (ε * M ^ 2)) +
          -((1 - η) * t⁻¹ * Real.log (M ^ 2)) := by
      funext w
      have h2 : max (‖p.eval w‖ ^ 2) (ε * M ^ 2) =
          max (‖p.eval w‖ ^ 2 / M ^ 2) ε * M ^ 2 := by
        rw [max_mul_of_nonneg _ _ hM2.le, div_mul_cancel₀ _ hM2.ne']
      rw [h2, Real.log_mul (lt_max_of_lt_right hε).ne' hM2.ne', hL]
      ring
    rwa [e]
  have hWsub : IsSubharmonic W := by
    have h := hLsub.combination hHsub zero_le_one zero_le_one 0
    have e : W = fun w ↦ 1 * ((1 - η) * t⁻¹ * L w) + 1 * H w + 0 := by
      funext w
      simp only [hW, hH]
      ring
    rwa [e]
  have hWg : ∃ C : ℝ, ∀ w, W w ≤ Real.posLog (‖w‖ ^ 2) + C := by
    obtain ⟨C1, h1⟩ := exists_log_max_le (M := M) ht hε hp
    obtain ⟨C2, h2⟩ := hφg
    refine ⟨(1 - η) * (t⁻¹ * C1 + a) + η / t * C2, fun w ↦ ?_⟩
    have h3 : t⁻¹ * L w ≤ Real.posLog (‖w‖ ^ 2) + t⁻¹ * C1 := by
      refine (mul_le_mul_of_nonneg_left (h1 w) (inv_nonneg.2 ht.le)).trans_eq ?_
      rw [mul_add, inv_mul_cancel_left₀ ht.ne']
    have h4 : η / t * φ w ≤ η * Real.posLog (‖w‖ ^ 2) + η / t * C2 := by
      refine (mul_le_mul_of_nonneg_left (h2 w) (div_nonneg hη0 ht.le)).trans_eq ?_
      field_simp
    have h5 := mul_le_mul_of_nonneg_left
      (add_le_add h3 (mul_le_of_le_one_right ha (hχ1 w).2)) h1η
    exact (add_le_add h5 h4).trans_eq (by ring)
  refine hQ.le_equilibriumPotential_of_le_on_droplet hWsub hWg (fun v hv ↦ ?_) w
  have h1 : t⁻¹ * L v ≤ finitePart Q v - a * χ v := by
    rw [inv_mul_le_iff₀ ht]
    exact (Real.log_le_iff_le_exp (lt_max_of_lt_right hε)).2 (hS v hv)
  have h2 : η / t * φ v ≤ η * finitePart Q v + η * C₀ / t := by
    refine (mul_le_mul_of_nonneg_left (hφQ v (finitePart_eq_of_mem_droplet hv).1)
      (div_nonneg hη0 ht.le)).trans_eq ?_
    field_simp
  have h3 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.1 h1) h1η
  exact (add_le_add h3 h2).trans_eq (by ring)

/-- The bracket of the comparison function is subharmonic on the small disc. -/
private theorem bracket_nonneg {t a η cw R x y : ℝ} (ht : 0 < t) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : 0 ≤ a) (hx : |x| ≤ R) (hy : cw * t ≤ y) (e : η * cw = a * R) :
    0 ≤ (1 - η) * a * x + η / t * y := by
  have h1 : η / t * (cw * t) ≤ η / t * y := mul_le_mul_of_nonneg_left hy (div_nonneg hη0 ht.le)
  have e1 : η / t * (cw * t) = a * R := by rw [← e]; field_simp
  have h2 : |(1 - η) * a * x| ≤ a * R := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) ha)]
    exact mul_le_mul (mul_le_of_le_one_left ha (by linarith)) hx (abs_nonneg _) ha
  linarith [(abs_le.1 h2).1]

/-- The bound on the droplet for the function compared with `Q̂`. -/
private theorem max_le_exp {t c d M a K : ℝ} {z v : ℂ} {p : Polynomial ℂ} {χ : ℂ → ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) (hM : 0 < M) (hd : 0 < d) (ha : 0 ≤ a)
    (hta : t * a = c * √t * d / 4) (hQv : Q v ≠ ⊤) (hK : -K ≤ finitePart Q v)
    (hχ1 : 0 ≤ χ v ∧ χ v ≤ 1) (hχ0 : 8 * dist v z ≤ d → χ v = 0)
    (h1 : ‖p.eval v‖ * expWeight Q (t / 2) v ≤
      M * Real.exp (-(c * √t * min (dist z v) d))) :
    max (‖p.eval v‖ ^ 2 / M ^ 2) (Real.exp (t * (-K - a))) ≤
      Real.exp (t * (finitePart Q v - a * χ v)) := by
  refine max_le ?_ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (sub_le_sub hK (mul_le_of_le_one_right ha hχ1.2)) ht.le))
  rw [expWeight, ite_eq_right hQv] at h1
  have h2 : ‖p.eval v‖ ≤ M * Real.exp (t / 2 * finitePart Q v - c * √t * min (dist z v) d) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h3 : t * (a * χ v) ≤ 2 * c * √t * min (dist z v) d := by
    have h4 : d * χ v ≤ 8 * min (dist z v) d := by
      rcases le_or_gt (8 * dist v z) d with h | h
      · rw [hχ0 h, mul_zero]
        exact mul_nonneg (by norm_num) (le_min dist_nonneg hd.le)
      · refine (mul_le_of_le_one_right hd.le hχ1.2).trans ?_
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8), dist_comm]
        exact le_min h.le (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ c * √t / 4 by positivity)
    have e : t * (a * χ v) = c * √t / 4 * (d * χ v) := by
      rw [← mul_assoc, hta]
      ring
    rw [e]
    exact h5.trans_eq (by ring)
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (M ^ 2)]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  push_cast
  linarith

/-- The error terms in `η` of the comparison are absorbed. -/
private theorem absorb {t η C₀ L a q φ : ℝ} (ht : 0 < t) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hC : 0 ≤ C₀) (hφ : t * q - C₀ ≤ φ)
    (hW : (1 - η) * (t⁻¹ * L + a) + η / t * φ ≤ q + η * C₀ / t) :
    t⁻¹ * L + a ≤ q + 4 * C₀ / t := by
  have h2 : η / t * (t * q - C₀) ≤ η / t * φ :=
    mul_le_mul_of_nonneg_left hφ (div_nonneg hη0 ht.le)
  have e : η / t * (t * q - C₀) = η * q - η * C₀ / t := by field_simp
  have h3 : (1 - η) * (t⁻¹ * L + a) ≤ (1 - η) * q + 2 * η * C₀ / t := by
    have e2 : 2 * η * C₀ / t = η * C₀ / t + η * C₀ / t := by ring
    linarith
  have h4 : 2 * η * C₀ / t ≤ (1 - η) * (4 * C₀ / t) := by
    rw [show (1 - η) * (4 * C₀ / t) = (1 - η) * (4 * C₀) / t by ring,
      div_le_div_iff_of_pos_right ht]
    nlinarith [mul_le_mul_of_nonneg_right hη hC]
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 - η by linarith)
  rw [mul_add (1 - η) q]
  linarith

/-- The conclusion of the comparison at the point `w`. -/
private theorem norm_le_of_log_le {t c d M a ε C₀ y : ℝ} {w : ℂ} (ht : 0 < t) (hM : 0 < M)
    (hQw : Q w ≠ ⊤) (hε : 0 < ε) (hta : t * a = c * √t * d / 4)
    (h : t⁻¹ * Real.log (max (y ^ 2 / M ^ 2) ε) + a ≤ equilibriumPotential Q w + 4 * C₀ / t) :
    y * expWeight Q (t / 2) w ≤
      M * Real.exp (2 * C₀) * Real.exp (-(c / 8 * √t * d)) * gapWeight Q (t / 2) w := by
  have h5 : y ^ 2 ≤ M ^ 2 * Real.exp (t * equilibriumPotential Q w + 4 * C₀ - t * a) := by
    have h6 : Real.log (max (y ^ 2 / M ^ 2) ε) ≤
        t * equilibriumPotential Q w + 4 * C₀ - t * a := by
      have h7 := mul_le_mul_of_nonneg_left h ht.le
      rw [mul_add, mul_add, mul_inv_cancel_left₀ ht.ne', mul_div_cancel₀ _ ht.ne'] at h7
      linarith
    have h8 := (Real.log_le_iff_le_exp (lt_max_of_lt_right hε)).1 h6
    have h9 := (le_max_left _ _).trans h8
    rwa [div_le_iff₀ (by positivity), mul_comm] at h9
  have hgap : 0 ≤ gapWeight Q (t / 2) w := by
    rw [gapWeight, ite_eq_right hQw]
    exact Real.exp_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) hgap) ?_
  rw [expWeight, gapWeight, ite_eq_right hQw, ite_eq_right hQw, mul_pow]
  refine (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans_eq ?_
  simp only [mul_pow, ← Real.exp_natCast_mul]
  rw [mul_assoc, ← Real.exp_add, hta]
  have e2 : t * equilibriumPotential Q w + 4 * C₀ - c * √t * d / 4 +
      (2 : ℕ) * -(t / 2 * finitePart Q w) =
      (2 : ℕ) * (2 * C₀) + ((2 : ℕ) * -(c / 8 * √t * d) +
        (2 : ℕ) * -(t / 2 * (finitePart Q w - equilibriumPotential Q w))) := by
    push_cast
    ring
  rw [e2, Real.exp_add, Real.exp_add]
  ring

/-- The estimate of Lemma 2.10 (ii) outside the droplet, when `√t d` is large. -/
private theorem exists_norm_corrKernel_le_outside (hQ : IsAdmissible Q) {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hin : ∀ t : ℝ, 1 ≤ t → ∀ z ∈ droplet Q, ∀ w ∈ droplet Q,
      ‖corrKernel Q t w z‖ ≤
        C * t * Real.exp (-(c * √t * min (dist z w) (infDist z (droplet Q)ᶜ)))) :
    ∃ A C' : ℝ, 0 < A ∧ 0 < C' ∧ ∀ t : ℝ, 1 ≤ t → ∀ z ∈ droplet Q, ∀ w ∉ droplet Q,
      A < √t * infDist z (droplet Q)ᶜ → ‖corrKernel Q t w z‖ ≤
        C' * t * Real.exp (-(c / 8 * √t * infDist z (droplet Q)ᶜ)) * gapWeight Q (t / 2) w := by
  obtain ⟨Aw, cw, Cw, hAw, hcw, hCw, hweight⟩ := hQ.exists_weight
  obtain ⟨B, hB, hcut⟩ := exists_cutoff
  obtain ⟨r₀, c₀, K, hr₀, -, -, -, -, hb, -⟩ := hQ.exists_local_bounds
  set A := max (2 * √Aw) (max (c * B / (2 * cw)) 1)
  have hA0 : 0 < A := lt_max_of_lt_right (lt_max_of_lt_right one_pos)
  refine ⟨A, C * Real.exp (2 * Cw), hA0, by positivity, fun t ht z hz w hw hlarge ↦ ?_⟩
  set d := infDist z (droplet Q)ᶜ with hd
  have ht0 : 0 < t := one_pos.trans_le ht
  have hsq := Real.sqrt_pos.2 ht0
  have hd0 : 0 < d := pos_of_mul_pos_right (hA0.trans hlarge) hsq.le
  have hH := hQ.isL2Space_weightedPoly ht0
  obtain ⟨p, hp, hpe⟩ := Submodule.mem_map.1 (hH.kernel_mem z)
  have hK' (x : ℂ) : ‖corrKernel Q t x z‖ = ‖p.eval x‖ * expWeight Q (t / 2) x := by
    have h := congrFun hpe x
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [corrKernel, ← h, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
    unfold expWeight
    split_ifs
    exacts [le_rfl, Real.exp_nonneg _]
  by_cases hQw : Q w = ⊤
  · rw [hK', gapWeight, expWeight, ite_eq_left hQw, ite_eq_left hQw, mul_zero, mul_zero]
  set D := 2 * c * √t * d / t with hD
  have : 0 < D := by positivity
  have htD : t * D = 2 * c * √t * d := by rw [hD]; field_simp
  set a := D / 8 with ha
  set M := C * t with hM
  have hM0 : 0 < M := by positivity
  set η := c * B / (4 * cw * (√t * d)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη2 : η ≤ 1 / 2 := by
    have h1 : c * B / (2 * cw) ≤ √t * d :=
      (((le_max_left _ _).trans (le_max_right _ _))).trans hlarge.le
    rw [div_le_iff₀ (by positivity)] at h1
    rw [hη, div_le_iff₀ (by positivity)]
    linarith
  set ε := Real.exp (t * (-K - a))
  obtain ⟨χ, hχ, hχ1, hχ0, hχfar, hχdd⟩ := hcut z d hd0
  have htd : Aw ≤ t * (d / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) ((le_max_left _ _).trans hlarge.le) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hAw.le, Real.sq_sqrt ht0.le] at h
    linarith
  have hsub : closedBall z (d / 2) ⊆ droplet Q :=
    (closedBall_subset_ball (half_lt_self hd0)).trans ball_infDist_compl_subset
  obtain ⟨φ, hφ, hφpos, hφQ, -, hφw, hφdd, hφg⟩ :=
    hweight t ht z (d / 2) (half_pos hd0) hsub htd w
  have hta : t * a = c * √t * d / 4 := by rw [ha, mul_div_assoc', htD]; ring
  have hdd (v : ℂ) : 0 ≤ (1 - η) * a * ddbar χ v + η / t * ddbar φ v := by
    by_cases hv : v ∈ closedBall z (3 / 4 * (d / 2))
    swap
    · have h : 3 / 8 * d < dist v z := by
        rw [mem_closedBall, not_le] at hv
        linarith
      rw [(hχfar v h).2, mul_zero, zero_add]
      exact mul_nonneg (div_nonneg hη0 ht0.le) (hφpos v).le
    refine bracket_nonneg ht0 hη0 (by linarith) (by positivity) (hχdd v) (hφdd v hv) ?_
    have hs : √t ^ 2 = t := Real.sq_sqrt ht0.le
    rw [hη, ha, hD]
    field_simp
    rw [hs]
    ring
  -- the comparison on the droplet
  have hS (v : ℂ) (hv : v ∈ droplet Q) : max (‖p.eval v‖ ^ 2 / M ^ 2) ε ≤
      Real.exp (t * (finitePart Q v - a * χ v)) := by
    have h1 := hin t ht z hz v hv
    rw [hK', ← hM, ← hd] at h1
    exact max_le_exp ht0 hc.le hM0 hd0 (by positivity) hta
      (finitePart_eq_of_mem_droplet hv).1
      (abs_le.1 (hb v (self_subset_thickening (by positivity) _ hv)).2.1).1 (hχ1 v) (hχ0 v) h1
  have hW := comparison_le hQ ht0 hM0 (Real.exp_pos _) hη0 (by linarith) hp hχ hφ hχ1
    (by positivity) hdd hφg hφQ hS w
  -- evaluation at `w`
  have hdist : d ≤ dist w z := by
    rw [dist_comm, hd]
    exact infDist_le_dist_of_mem hw
  have hχw : χ w = 1 := (hχfar w (by linarith)).1
  rw [hχw, mul_one] at hW
  have h1 := absorb ht0 hη0 hη2 hCw.le hφw hW
  rw [hK']
  refine (norm_le_of_log_le ht0 hM0 hQw (Real.exp_pos _) hta h1).trans_eq ?_
  rw [hM]
  ring

/-- **Lemma 2.10 (ii)**. -/
theorem lemma2_10_ii (hQ : IsAdmissible Q) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
    ∀ z ∈ droplet Q, ∀ w, ‖corrKernel Q t z w‖ ≤
      C * t * Real.exp (-(c * √t * min (dist z w) (infDist z (droplet Q)ᶜ))) *
        gapWeight Q (t / 2) w := by
  obtain ⟨c, C, hc, hC, hin⟩ := exists_norm_corrKernel_le_droplet hQ
  obtain ⟨A, C', _, _, hout⟩ := exists_norm_corrKernel_le_outside hQ hc hC hin
  obtain ⟨C₁, hC₁, hi⟩ := hQ.lemma2_10_i one_pos
  refine ⟨c / 8, max (max C C') (C₁ * Real.exp (c / 8 * A)), by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left hC), fun t ht z hz w ↦ ?_⟩
  set C₂ := max (max C C') (C₁ * Real.exp (c / 8 * A))
  set d := infDist z (droplet Q)ᶜ with hd
  set m := min (dist z w) d with hm
  have ht0 : 0 < t := one_pos.trans_le ht
  have hH := hQ.isL2Space_weightedPoly ht0
  have hgap : 0 ≤ gapWeight Q (t / 2) w := by
    unfold gapWeight
    split_ifs
    exacts [le_rfl, Real.exp_nonneg _]
  have hm0 : 0 ≤ m := le_min dist_nonneg infDist_nonneg
  have hsymm : ‖corrKernel Q t z w‖ = ‖corrKernel Q t w z‖ := by
    rw [corrKernel, corrKernel, ← hH.conj_kernel w z, RCLike.norm_conj]
  rcases le_or_gt (√t * m) A with h | h
  · have h1 := hi t ht z w
    rw [gapWeight_of_mem_droplet _ hz, mul_one] at h1
    have h2 : 1 ≤ Real.exp (c / 8 * A) * Real.exp (-(c / 8 * √t * m)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, mul_assoc (c / 8)]
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ c / 8 by positivity)]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hgap)
    calc C₁ * t ≤ C₁ * t * (Real.exp (c / 8 * A) * Real.exp (-(c / 8 * √t * m))) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = C₁ * Real.exp (c / 8 * A) * t * Real.exp (-(c / 8 * √t * m)) := by ring
      _ ≤ C₂ * t * Real.exp (-(c / 8 * √t * m)) := by
          gcongr
          exact le_max_right _ _
  rw [hsymm]
  by_cases hw : w ∈ droplet Q
  · rw [gapWeight_of_mem_droplet _ hw, mul_one]
    refine (hin t ht z hz w hw).trans ?_
    rw [← hd, ← hm]
    have h1 : c / 8 * √t * m ≤ c * √t * m := by
      gcongr
      linarith
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hmd : m = d := min_eq_right (by rw [hd]; exact infDist_le_dist_of_mem hw)
  rw [hmd] at h ⊢
  refine (hout t ht z hz w hw h).trans ?_
  rw [← hd]
  gcongr
  exact (le_max_right _ _).trans (le_max_left _ _)

end WeightedFekete.IsAdmissible

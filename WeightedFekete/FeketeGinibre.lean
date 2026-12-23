/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Boundary
public import WeightedFekete.FeketeBulk

/-!
# Fekete sets for the Ginibre potential

Section 8.5: Lemma 2.7, and Theorem 1.5.

For Lemma 2.7 one takes `ε = |ρ - 1| / 3`, `K = 𝐊_{nε}` and the Lagrange functions `lₐ` of the
Fekete set, and considers `Lₐ(z) = (K(z,a)/K(a,a))³ lₐ(z)` (interpolation) and
`L̃ₐ(z) = (K(a,z)/K(z,z))³ lₐ(z)` (sampling). By Proposition 8.7 they decay like
`(1 + √n |z - a|)⁻³`, which is summable over a separated set.

## Implementation notes

* The estimates with the kernel are used for `n ε ≥ 1`. For the finitely many smaller `n` the
  interpolation is done with `Lₐ = lₐ h / h(a)`, `h(z) = e^{-n(ρ-1)|z|²/2}`.
* The bound `∑ |Lₐ| ≤ C` is first proved on the disc, so only the disc itself (not a neighbourhood
  of it) is needed in the interpolation part; Lemma 2.8 gives it on the plane.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace WeightedFekete

variable {F : ℕ → Finset ℂ}

/-! ### Separated sets -/

private lemma integrable_inv_one_add_norm_pow_three :
    Integrable (fun x : ℂ ↦ ((1 + ‖x‖) ^ 3)⁻¹) volume := by
  have h := integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3)
    (by rw [Complex.finrank_real_complex]; norm_num)
  refine h.congr (.of_forall fun x ↦ ?_)
  have hx : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  simp only [Real.rpow_neg hx, Real.rpow_ofNat]

private lemma integral_inv_one_add_mul_dist {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    Integrable (fun x : ℂ ↦ ((1 + √n * ‖z - x‖) ^ 3)⁻¹) volume ∧
      ∫ x : ℂ, ((1 + √n * ‖z - x‖) ^ 3)⁻¹ = (n : ℝ)⁻¹ * ∫ x : ℂ, ((1 + ‖x‖) ^ 3)⁻¹ := by
  have hsn : 0 < √(n : ℝ) := by positivity
  have he : (fun x : ℂ ↦ ((1 + √n * ‖z - x‖) ^ 3)⁻¹) =
      fun x ↦ (fun y : ℂ ↦ ((1 + ‖√(n : ℝ) • y‖) ^ 3)⁻¹) (z - x) := by
    funext x
    simp only [norm_smul, Real.norm_of_nonneg hsn.le]
  rw [he]
  refine ⟨(integrable_inv_one_add_norm_pow_three.comp_smul hsn.ne').comp_sub_left z, ?_⟩
  rw [integral_sub_left_eq_self (fun y : ℂ ↦ ((1 + ‖√(n : ℝ) • y‖) ^ 3)⁻¹) volume z,
    Measure.integral_comp_smul volume (fun y : ℂ ↦ ((1 + ‖y‖) ^ 3)⁻¹),
    Complex.finrank_real_complex, Real.sq_sqrt n.cast_nonneg, abs_of_nonneg (by positivity),
    smul_eq_mul]

/-- The sum of `(1 + √n |z - a|)⁻³` over a `s/√n`-separated set is bounded. -/
private lemma exists_sum_inv_one_add_mul_dist_le {s : ℝ} (hs : 0 < s) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ n : ℕ, 1 ≤ n → ∀ Z : Finset ℂ, (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → s / √n < dist a b) →
      ∀ z, ∑ a ∈ Z, ((1 + √n * ‖z - a‖) ^ 3)⁻¹ ≤ B := by
  set I := ∫ x : ℂ, ((1 + ‖x‖) ^ 3)⁻¹ with hI
  have : 0 ≤ I := integral_nonneg fun x ↦ by positivity
  refine ⟨(1 + s / 2) ^ 3 * I / (Real.pi * (s / 2) ^ 2), by positivity, fun n hn Z hZ z ↦ ?_⟩
  have hsn : 0 < √(n : ℝ) := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  set r := s / 2 / √n with hr
  have hr0 : 0 < r := by positivity
  have hrs : √n * r = s / 2 := by rw [hr]; field_simp
  set g : ℂ → ℝ := fun x ↦ ((1 + √n * ‖z - x‖) ^ 3)⁻¹ with hg
  obtain ⟨hgi, hgI⟩ := integral_inv_one_add_mul_dist hn z
  have hvol (a : ℂ) : volume.real (ball a r) = Real.pi * (s / 2) ^ 2 / n := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr0.le, ENNReal.coe_toReal, NNReal.coe_real_pi, hr, div_pow,
      Real.sq_sqrt n.cast_nonneg]
    ring
  have h1 : ∀ a ∈ Z, g a * (Real.pi * (s / 2) ^ 2 / n) ≤
      (1 + s / 2) ^ 3 * ∫ x in ball a r, g x := by
    intro a _
    have hle : ∀ x ∈ ball a r, g a ≤ (1 + s / 2) ^ 3 * g x := by
      intro x hx
      have htri : ‖z - x‖ ≤ ‖z - a‖ + r := by
        have h2 := norm_sub_le_norm_sub_add_norm_sub z a x
        rw [mem_ball', dist_eq_norm] at hx
        linarith
      have h3 : 1 + √n * ‖z - x‖ ≤ (1 + s / 2) * (1 + √n * ‖z - a‖) := by
        have h4 := mul_le_mul_of_nonneg_left htri hsn.le
        have h5 : 0 ≤ s / 2 * (√n * ‖z - a‖) := by positivity
        linear_combination h4 + h5 + hrs
      have h6 := pow_le_pow_left₀ (by positivity) h3 3
      rw [mul_pow] at h6
      simp only [hg]
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul]
      exact h6
    have h7 := setIntegral_mono_on (μ := volume) (integrableOn_const measure_ball_lt_top.ne)
      (hgi.integrableOn.const_mul _) measurableSet_ball hle
    rwa [setIntegral_const, hvol, smul_eq_mul, integral_const_mul, mul_comm] at h7
  have hdisj : (Z : Set ℂ).Pairwise (Function.onFun Disjoint fun a ↦ ball a r) := by
    intro a ha b hb hab
    refine ball_disjoint_ball ?_
    have h2 : r + r = s / √n := by rw [hr]; ring
    exact h2 ▸ (hZ a ha b hb hab).le
  have h2 : ∑ a ∈ Z, ∫ x in ball a r, g x ≤ (n : ℝ)⁻¹ * I := by
    rw [← integral_biUnion_finset Z (fun _ _ ↦ measurableSet_ball) hdisj
      fun _ _ ↦ hgi.integrableOn, hI, ← hgI]
    exact setIntegral_le_integral hgi (.of_forall fun x ↦ by positivity)
  have h3 := (Finset.sum_le_sum h1).trans_eq (Finset.mul_sum _ _ _).symm
  rw [← Finset.sum_mul] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (inv_pos.2 hn0)
  calc (∑ a ∈ Z, g a) * (Real.pi * (s / 2) ^ 2) * (n : ℝ)⁻¹
      = (∑ a ∈ Z, g a) * (Real.pi * (s / 2) ^ 2 / n) := by ring
    _ ≤ (1 + s / 2) ^ 3 * ((n : ℝ)⁻¹ * I) := h4
    _ = (1 + s / 2) ^ 3 * I * (n : ℝ)⁻¹ := by ring

/-! ### The Ginibre kernel -/

private lemma gapWeight_ginibre_le_one {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    gapWeight ginibre t z ≤ 1 := by
  unfold gapWeight
  split_ifs with h
  · exact zero_le_one
  have h1 := isAdmissible_ginibre.equilibriumPotential_le z
  have h2 : equilibriumPotential ginibre z ≤ finitePart ginibre z := WithTop.coe_le_coe.1 h1
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (sub_nonneg.2 h2)))

private lemma continuous_corrKernel_ginibre {t : ℝ} (ht : 0 < t) :
    Continuous fun p : ℂ × ℂ ↦ corrKernel ginibre t p.1 p.2 := by
  simp only [corrKernel_ginibre ht]
  fun_prop

private lemma norm_corrKernel_comm {t : ℝ} (ht : 0 < t) (z w : ℂ) :
    ‖corrKernel ginibre t z w‖ = ‖corrKernel ginibre t w z‖ := by
  have hH := isAdmissible_ginibre.isL2Space_weightedPoly ht
  rw [corrKernel, ← hH.conj_kernel, RCLike.norm_conj, corrKernel]

/-- The global bound `|𝐊ₜ| ≤ M t`. -/
private lemma exists_norm_corrKernel_ginibre_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 1 ≤ t → ∀ z w,
    ‖corrKernel ginibre t z w‖ ≤ M * t := by
  obtain ⟨C, hC, h⟩ := isAdmissible_ginibre.lemma2_10_i one_pos
  refine ⟨C, hC.le, fun t ht z w ↦ (h t ht z w).trans ?_⟩
  have h0 : ∀ x, 0 ≤ gapWeight ginibre (t / 2) x := fun x ↦ by
    unfold gapWeight
    split_ifs
    exacts [le_rfl, (Real.exp_pos _).le]
  have ht2 : 0 ≤ t / 2 := by linarith
  have hCt : 0 ≤ C * t := mul_nonneg hC.le (by linarith)
  exact (mul_le_of_le_one_right (mul_nonneg hCt (h0 z))
    (gapWeight_ginibre_le_one ht2 w)).trans
      (mul_le_of_le_one_right hCt (gapWeight_ginibre_le_one ht2 z))

/-- `∫ |K(z, a)|² dA(z) = K(a, a)`, for a function dominated by `D |K(·, a)|²`. -/
private lemma integral_norm_le_of_le_kernel_sq {t : ℝ} (ht : 0 < t) {a : ℂ} {L : ℂ → ℂ}
    {U : Set ℂ} (hU : MeasurableSet U) (hm : AEStronglyMeasurable L (areaMeasure.restrict U))
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ z ∈ U, ‖L z‖ ≤ D * ‖corrKernel ginibre t z a‖ ^ 2) :
    IntegrableOn L U areaMeasure ∧
      ∫ z in U, ‖L z‖ ∂areaMeasure ≤ D * ‖corrKernel ginibre t a a‖ := by
  have hH := isAdmissible_ginibre.isL2Space_weightedPoly ht
  have hK : MemLp (fun z ↦ corrKernel ginibre t z a) 2 areaMeasure :=
    hH.memLp _ (hH.kernel_mem a)
  have hi : Integrable (fun z ↦ ‖corrKernel ginibre t z a‖ ^ 2) areaMeasure :=
    (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK
  have hI : ∫ z, ‖corrKernel ginibre t z a‖ ^ 2 ∂areaMeasure = ‖corrKernel ginibre t a a‖ := by
    have h1 := hH.integral_norm_kernel_sq a
    have h2 : ∫ z, ‖corrKernel ginibre t z a‖ ^ 2 ∂areaMeasure =
        ∫ z, ‖corrKernel ginibre t a z‖ ^ 2 ∂areaMeasure := by
      simp only [norm_corrKernel_comm ht _ a]
    have h3 := congrArg norm h1
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun z ↦ sq_nonneg _)] at h3
    exact h2.trans h3
  have hae : ∀ᵐ z ∂areaMeasure.restrict U, ‖L z‖ ≤ D * ‖corrKernel ginibre t z a‖ ^ 2 :=
    ae_restrict_of_forall_mem hU h
  have hLi : IntegrableOn L U areaMeasure := (hi.integrableOn.const_mul D).mono' hm hae
  refine ⟨hLi, (integral_mono_ae hLi.norm (hi.integrableOn.const_mul D) hae).trans ?_⟩
  rw [integral_const_mul, ← hI]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (.of_forall fun z ↦ sq_nonneg _)) hD

/-- The decay of `𝐊_{nε}(z, w) / 𝐊_{nε}(x, x)` near the disc (Proposition 8.7). -/
private lemma exists_norm_corrKernel_div_le {ε : ℝ} (hε : 0 < ε) (σ : ℝ) :
    ∃ c P : ℝ, 0 < c ∧ 0 ≤ P ∧ ∀ n : ℕ, 1 ≤ n * ε →
      ∀ x ∈ closedBall (0 : ℂ) (1 + σ / √n),
        c * (n * ε) ≤ ‖corrKernel ginibre (n * ε) x x‖ ∧
        ∀ z ∈ closedBall (0 : ℂ) (1 + σ / √n), ∀ w ∈ closedBall (0 : ℂ) (1 + σ / √n),
          ‖corrKernel ginibre (n * ε) z w‖ / ‖corrKernel ginibre (n * ε) x x‖ ≤
            P * (1 + √n * ‖z - w‖)⁻¹ := by
  obtain ⟨c, hc, hlow⟩ := exists_le_norm_corrKernel_ginibre_self (σ * √ε)
  obtain ⟨C, hC⟩ := proposition8_7 (σ * √ε)
  set m := min 1 √ε
  have hm0 : 0 < m := lt_min one_pos (Real.sqrt_pos.2 hε)
  refine ⟨c, max C 0 / (c * m), hc, by positivity, fun n hn x hx ↦ ?_⟩
  have hsε : √ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hrad : σ * √ε / √(n * ε) = σ / √n := by
    rw [Real.sqrt_mul n.cast_nonneg, mul_div_mul_right _ _ hsε]
  have ht0 : 0 < (n : ℝ) * ε := one_pos.trans_le hn
  have h1 := hlow _ hn x (hrad.symm ▸ hx)
  refine ⟨h1, fun z hz w hw ↦ ?_⟩
  have h2 := hC _ hn z (hrad.symm ▸ hz) w (hrad.symm ▸ hw)
  have h3 : m * (1 + √n * ‖z - w‖) ≤ 1 + √(n * ε) * ‖z - w‖ := by
    rw [Real.sqrt_mul n.cast_nonneg, mul_add, mul_one]
    refine add_le_add (min_le_left _ _) ?_
    calc m * (√n * ‖z - w‖) ≤ √ε * (√n * ‖z - w‖) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = √n * √ε * ‖z - w‖ := by ring
  have h4 : ‖corrKernel ginibre (n * ε) z w‖ ≤
      max C 0 * (n * ε) / (m * (1 + √n * ‖z - w‖)) := by
    refine h2.trans (div_le_div₀ (by positivity) ?_ (by positivity) h3)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le
  refine (div_le_div₀ (by positivity) h4 (by positivity) h1).trans_eq ?_
  have hε0 : ε ≠ 0 := hε.ne'
  have hn0 : (n : ℝ) ≠ 0 := left_ne_zero_of_mul ht0.ne'
  have h5 : (1 + √n * ‖z - w‖) ≠ 0 := by positivity
  field_simp

/-! ### Fekete sets -/

private lemma fekete_subset_closedBall {n : ℕ} {G : Finset ℂ} (hG : IsFekete ginibre n G) :
    (G : Set ℂ) ⊆ closedBall 0 1 :=
  droplet_ginibre ▸ isAdmissible_ginibre.theorem1_1_subset hG

/-- The sampling inequality of Lemma 2.7 for the large `n`, with a uniform constant. -/
private lemma exists_sampling_large (hF : ∀ n, IsFekete ginibre n (F n)) {ρ : ℝ} (hρ1 : ρ < 1)
    {σ : ℝ} (hσ : 0 ≤ σ) : ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → 1 ≤ n * ((1 - ρ) / 3) →
      ∀ f ∈ weightedPoly ginibre (n * ρ),
        ∫ z in closedBall (0 : ℂ) (1 + σ / √n), ‖f z‖ ^ 2 ∂areaMeasure ≤
          D / n * ∑ z ∈ F n, ‖f z‖ ^ 2 := by
  obtain ⟨s₀, hs₀, hsep⟩ := isAdmissible_ginibre.lemma2_5_separated hF
  set ε := (1 - ρ) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨c, P, hc, hP, hdiv⟩ := exists_norm_corrKernel_div_le hε0 σ
  obtain ⟨M, hM, hKM⟩ := exists_norm_corrKernel_ginibre_le
  obtain ⟨B, hB, hsum⟩ := exists_sum_inv_one_add_mul_dist_le hs₀
  refine ⟨M ^ 2 / (c ^ 3 * ε) * (P ^ 3 * B), fun n hn hnε f hf ↦ ?_⟩
  have ht0 : 0 < (n : ℝ) * ε := one_pos.trans_le hnε
  have : (0 : ℝ) < n := by exact_mod_cast hn
  set K := corrKernel ginibre (n * ε) with hK
  obtain ⟨l, hl, -, hle, hrep⟩ := isAdmissible_ginibre.exists_lagrange (hF n)
  set U := closedBall (0 : ℂ) (1 + σ / √n)
  have hDU : closedBall (0 : ℂ) 1 ⊆ U := closedBall_subset_closedBall
    (le_add_of_nonneg_right (by positivity))
  set L : ℂ → ℂ → ℂ := fun a z ↦ (K a z / K z z) ^ 3 * l a z with hL
  have hKz : ∀ z ∈ U, K z z ≠ 0 := fun z hz h ↦ by
    have h1 := (hdiv n hnε z hz).1
    rw [← hK, h, norm_zero] at h1
    exact (mul_pos hc ht0).not_ge h1
  have hrepr : ∀ z ∈ U, f z = ∑ a ∈ F n, f a * L a z := by
    intro z hz
    have hH := isAdmissible_ginibre.isL2Space_weightedPoly ht0
    have hk : (fun x ↦ K x z) ∈ weightedPoly ginibre (n * ε) := hH.kernel_mem z
    have hg := mul_mem_weightedPoly (mul_mem_weightedPoly (mul_mem_weightedPoly hf hk) hk) hk
    have hdeg : (n : ℝ) * ρ + n * ε + n * ε + n * ε = n := by rw [hε]; ring
    rw [hdeg] at hg
    have h1 := hrep _ hg z
    simp only [Pi.mul_apply] at h1
    have h2 := hKz z hz
    refine mul_right_cancel₀ (pow_ne_zero 3 h2) ?_
    rw [Finset.sum_mul]
    calc f z * K z z ^ 3 = f z * K z z * K z z * K z z := by ring
      _ = _ := h1
      _ = ∑ a ∈ F n, f a * L a z * K z z ^ 3 := Finset.sum_congr rfl fun a _ ↦ by
        simp only [hL]
        field_simp
  have hlm : ∀ a ∈ F n, AEStronglyMeasurable (l a) areaMeasure := fun a ha ↦
    ((isAdmissible_ginibre.isL2Space_weightedPoly
      (by exact_mod_cast hn : (0 : ℝ) < n)).memLp _ (hl a ha)).aestronglyMeasurable
  have hl1 : ∀ a ∈ F n, ∀ z, ‖l a z‖ ≤ 1 := fun a ha z ↦
    (hle a ha z).trans (gapWeight_ginibre_le_one (by positivity) z)
  have hL1 : ∀ a ∈ F n, IntegrableOn (L a) U areaMeasure ∧
      ∫ z in U, ‖L a z‖ ∂areaMeasure ≤ M ^ 2 / (c ^ 3 * ε) / n := by
    intro a ha
    have hcont := continuous_corrKernel_ginibre ht0
    have hm : AEStronglyMeasurable (L a) (areaMeasure.restrict U) := by
      have h1 : Measurable fun z ↦ (K a z / K z z) ^ 3 :=
        ((hcont.comp (by fun_prop : Continuous fun z : ℂ ↦ (a, z))).measurable.div
          (hcont.comp (by fun_prop : Continuous fun z : ℂ ↦ (z, z))).measurable).pow_const 3
      exact h1.aestronglyMeasurable.mul (hlm a ha).restrict
    have hbound : ∀ z ∈ U, ‖L a z‖ ≤ M * (n * ε) / (c * (n * ε)) ^ 3 * ‖K z a‖ ^ 2 := by
      intro z hz
      have h1 := (hdiv n hnε z hz).1
      rw [← hK] at h1
      have h2 : ‖K z a‖ ≤ M * (n * ε) := hKM _ hnε z a
      calc ‖L a z‖ = ‖K z a‖ ^ 3 / ‖K z z‖ ^ 3 * ‖l a z‖ := by
            simp only [hL, norm_mul, norm_pow, norm_div, div_pow, hK,
              norm_corrKernel_comm ht0 a z]
        _ ≤ ‖K z a‖ ^ 3 / (c * (n * ε)) ^ 3 * 1 := by
          gcongr
          exact hl1 a ha z
        _ = ‖K z a‖ / (c * (n * ε)) ^ 3 * ‖K z a‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    obtain ⟨hi, hint⟩ := integral_norm_le_of_le_kernel_sq ht0 measurableSet_closedBall hm
      (by positivity) hbound
    refine ⟨hi, hint.trans ?_⟩
    have h3 : ‖K a a‖ ≤ M * (n * ε) := hKM _ hnε a a
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    have hε' : ε ≠ 0 := hε0.ne'
    field_simp
  have hLsum : ∀ z ∈ U, ∑ a ∈ F n, ‖L a z‖ ≤ P ^ 3 * B := by
    intro z hz
    refine (Finset.sum_le_sum (g := fun a ↦ P ^ 3 * ((1 + √n * ‖z - a‖) ^ 3)⁻¹)
      fun a ha ↦ ?_).trans ?_
    · have haU := hDU (fekete_subset_closedBall (hF n) ha)
      have h1 := (hdiv n hnε z hz).2 z hz a haU
      rw [← hK] at h1
      calc ‖L a z‖ = (‖K z a‖ / ‖K z z‖) ^ 3 * ‖l a z‖ := by
            simp only [hL, norm_mul, norm_pow, norm_div, hK, norm_corrKernel_comm ht0 a z]
        _ ≤ (P * (1 + √n * ‖z - a‖)⁻¹) ^ 3 * 1 := by
          gcongr
          exact hl1 a ha z
        _ = _ := by rw [mul_one, mul_pow, inv_pow]
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum n hn _ (hsep n hn) z) (by positivity)
  have hmain := setIntegral_norm_sq_sum_le (Z := F n) (L := L) (U := U)
    measurableSet_closedBall (fun a ha ↦ (hL1 a ha).1) (by positivity : 0 ≤ P ^ 3 * B)
    (fun a ha ↦ (hL1 a ha).2) hLsum f
  have heq : ∫ z in U, ‖f z‖ ^ 2 ∂areaMeasure =
      ∫ z in U, ‖∑ a ∈ F n, f a * L a z‖ ^ 2 ∂areaMeasure :=
    setIntegral_congr_fun measurableSet_closedBall fun z hz ↦ by simp only [← hrepr z hz]
  refine heq.trans_le (hmain.trans_eq ?_)
  ring

/-- **Lemma 2.7**, sampling part. -/
theorem lemma2_7_mFamily (hF : ∀ n, IsFekete ginibre n (F n)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    IsMFamily ginibre ρ F := by
  obtain ⟨s₀, hs₀, hsep⟩ := isAdmissible_ginibre.lemma2_5_separated hF
  set σ := min (s₀ / 2) 1
  have hσ0 : 0 < σ := lt_min (by positivity) one_pos
  obtain ⟨D, hD⟩ := exists_sampling_large hF hρ1 hσ0.le
  refine ⟨fun n ↦ droplet_ginibre ▸ fekete_subset_closedBall (hF n), σ, hσ0,
    fun n hn z hz w hw hzw ↦ ?_, D * ρ, ?_⟩
  · refine lt_of_le_of_lt ?_ (hsep n hn z hz w hw hzw)
    exact div_le_div_of_nonneg_right (by linarith [min_le_left (s₀ / 2) 1])
      (Real.sqrt_nonneg _)
  have hε0 : 0 < (1 - ρ) / 3 := by linarith
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * ((1 - ρ) / 3) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hε0).eventually_ge_atTop 1
  filter_upwards [hlarge, eventually_ge_atTop 1] with n hnε hn f hf
  have hU : cthickening (σ / √n) (droplet ginibre) = closedBall 0 (1 + σ / √n) := by
    rw [droplet_ginibre, cthickening_closedBall (by positivity) zero_le_one, add_comm]
  rw [hU]
  refine (hD n hn hnε f hf).trans_eq ?_
  have hρ' : ρ ≠ 0 := hρ.ne'
  field_simp

/-- Interpolation with functions `L a` of `H̃ₜ` with `L a b = δ`, such that `∫ |L a| ≤ A`, and
`∑ |L a| ≤ B` on the disc (hence on the plane, by Lemma 2.8). -/
private lemma exists_interpolation_of_lagrange {t : ℝ} (ht : 0 < t) {Z : Finset ℂ}
    {L : ℂ → ℂ → ℂ} (hL : ∀ a ∈ Z, L a ∈ weightedPoly ginibre t)
    (hδ : ∀ a ∈ Z, ∀ b ∈ Z, L a b = if a = b then 1 else 0) {A B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ a ∈ Z, ∫ z, ‖L a z‖ ∂areaMeasure ≤ A) (hi : ∀ a ∈ Z, Integrable (L a) areaMeasure)
    (h2 : ∀ z ∈ closedBall (0 : ℂ) 1, ∑ a ∈ Z, ‖L a z‖ ≤ B) (c : ℂ → ℂ) :
    ∃ f ∈ weightedPoly ginibre t, (∀ z ∈ Z, f z = c z) ∧
      ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤ A * B * ∑ z ∈ Z, ‖c z‖ ^ 2 := by
  have hmem (d : ℂ → ℂ) : (fun z ↦ ∑ a ∈ Z, d a * L a z) ∈ weightedPoly ginibre t := by
    have h3 := Submodule.sum_mem (weightedPoly ginibre t) (t := Z) (f := fun a ↦ d a • L a)
      fun a ha ↦ Submodule.smul_mem _ _ (hL a ha)
    convert h3 using 1
    funext z
    simp [Finset.sum_apply]
  have hall : ∀ z, ∑ a ∈ Z, ‖L a z‖ ≤ B := by
    intro z
    -- choose unimodular coefficients which make all the terms positive at `z`
    set d : ℂ → ℂ := fun a ↦ if L a z = 0 then 0 else (‖L a z‖ : ℂ) / L a z with hd
    have hd1 : ∀ a, ‖d a‖ ≤ 1 := fun a ↦ by
      by_cases h : L a z = 0
      · simp [hd, h]
      · simp [hd, h]
    have hdz : ∑ a ∈ Z, d a * L a z = ((∑ a ∈ Z, ‖L a z‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : L a z = 0
      · simp [hd, h]
      · simp [hd, h]
    have hD : ∀ w ∈ droplet ginibre, ‖∑ a ∈ Z, d a * L a w‖ ≤ B := by
      intro w hw
      rw [droplet_ginibre] at hw
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans (h2 w hw))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hd1 a)
    have h4 := isAdmissible_ginibre.lemma2_8 ht (hmem d) hD z
    rw [hdz, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h4
    exact h4.trans (mul_le_of_le_one_right hB (gapWeight_ginibre_le_one (by positivity) z))
  refine ⟨_, hmem c, fun b hb ↦ ?_, ?_⟩
  · rw [Finset.sum_eq_single b]
    · rw [hδ b hb b hb, ite_eq_left rfl, mul_one]
    · intro a ha hab
      rw [hδ a ha b hb, ite_eq_right hab, mul_zero]
    · exact fun h ↦ absurd hb h
  have h5 := setIntegral_norm_sq_sum_le (Z := Z) (L := L) (U := univ) MeasurableSet.univ
    (fun a ha ↦ (hi a ha).integrableOn) hB (A := A)
    (fun a ha ↦ by rw [setIntegral_univ]; exact h1 a ha) (fun z _ ↦ hall z) c
  rwa [setIntegral_univ] at h5

private lemma expWeight_ginibre_mem {τ : ℝ} (hτ : 0 < τ) :
    (fun z ↦ (expWeight ginibre (τ / 2) z : ℂ)) ∈ weightedPoly ginibre τ := by
  refine Submodule.mem_map.2 ⟨1, ?_, by funext z; simp⟩
  rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
  exact_mod_cast Nat.ceil_pos.2 hτ

/-- Interpolation for a single `n`, with a constant depending on `n` (used for small `n`). -/
private lemma exists_interpolation_const {n : ℕ} (hn : 1 ≤ n) {G : Finset ℂ}
    (hG : IsFekete ginibre n G) {ρ : ℝ} (hρ : 1 < ρ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ c : ℂ → ℂ,
      ∃ f ∈ weightedPoly ginibre (n * ρ), (∀ z ∈ G, f z = c z) ∧
        ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤ D * ∑ z ∈ G, ‖c z‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set τ := (n : ℝ) * (ρ - 1) / 2 with hτ
  have hτ0 : 0 < τ := by
    have : 0 < ρ - 1 := by linarith
    positivity
  set e : ℂ → ℂ := fun z ↦ (expWeight ginibre (τ / 2) z : ℂ) with he
  have he0 : ∀ z, expWeight ginibre (τ / 2) z = Real.exp (-(τ / 2 * ‖z‖ ^ 2)) := fun z ↦
    ite_eq_right WithTop.coe_ne_top
  have hemem : e ∈ weightedPoly ginibre τ := expWeight_ginibre_mem hτ0
  set h : ℂ → ℂ := e * e with hh
  set p : ℂ → ℝ := fun z ↦ ‖e z‖ ^ 2 with hp
  have hhp : ∀ z, ‖h z‖ = p z := fun z ↦ by simp [hh, hp, sq]
  have hp0 : ∀ z, 0 < p z := fun z ↦ by
    simp only [hp, he, he0, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    positivity
  have hp1 : ∀ z, p z ≤ 1 := fun z ↦ by
    simp only [hp, he, he0, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    positivity
  have hpi : Integrable p areaMeasure := by
    have h1 := (isAdmissible_ginibre.isL2Space_weightedPoly hτ0).memLp _ hemem
    exact (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1
  obtain ⟨l, hl, hδ, hle, -⟩ := isAdmissible_ginibre.exists_lagrange hG
  have hl1 : ∀ a ∈ G, ∀ z, ‖l a z‖ ≤ 1 := fun a ha z ↦
    (hle a ha z).trans (gapWeight_ginibre_le_one (by positivity) z)
  set L : ℂ → ℂ → ℂ := fun a ↦ (h a)⁻¹ • (l a * h) with hL
  have hdeg : (n : ℝ) + (τ + τ) = n * ρ := by rw [hτ]; ring
  have hLmem : ∀ a ∈ G, L a ∈ weightedPoly ginibre (n * ρ) := fun a ha ↦
    hdeg ▸ Submodule.smul_mem _ _
      (mul_mem_weightedPoly (hl a ha) (mul_mem_weightedPoly hemem hemem))
  have hLle : ∀ a z, a ∈ G → ‖L a z‖ ≤ (p a)⁻¹ * p z := by
    intro a z ha
    simp only [hL, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, norm_mul, norm_inv, hhp]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hp0 z).le (hl1 a ha z))
      (inv_nonneg.2 (hp0 a).le)
  have hρ0 : 0 < (n : ℝ) * ρ := mul_pos hn0 (by linarith)
  have hLi : ∀ a ∈ G, Integrable (L a) areaMeasure := fun a ha ↦
    (hpi.const_mul (p a)⁻¹).mono'
      ((isAdmissible_ginibre.isL2Space_weightedPoly hρ0).memLp _ (hLmem a ha)).aestronglyMeasurable
      (.of_forall fun z ↦ hLle a z ha)
  set I := ∫ z, p z ∂areaMeasure
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ (hp0 z).le
  set B := ∑ a ∈ G, (p a)⁻¹
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ ↦ inv_nonneg.2 (hp0 a).le
  refine ⟨B * I * B, by positivity, fun c ↦ ?_⟩
  refine exists_interpolation_of_lagrange hρ0 hLmem (fun a ha b hb ↦ ?_) hB0
    (A := B * I) (fun a ha ↦ ?_) hLi (fun z _ ↦ ?_) c
  · have hha : h a ≠ 0 := norm_pos_iff.1 (hhp a ▸ hp0 a)
    simp only [hL, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hδ a ha b hb]
    split_ifs with hab
    · subst hab
      rw [one_mul, inv_mul_cancel₀ hha]
    · rw [zero_mul, mul_zero]
  · refine (integral_mono (hLi a ha).norm (hpi.const_mul (p a)⁻¹) fun z ↦ hLle a z ha).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun b _ ↦ inv_nonneg.2 (hp0 b).le) ha) hI0
  · exact Finset.sum_le_sum fun a ha ↦ (hLle a z ha).trans
      (mul_le_of_le_one_right (inv_nonneg.2 (hp0 a).le) (hp1 z))

/-- Interpolation for the large `n`, with a uniform constant. -/
private lemma exists_interpolation_large (hF : ∀ n, IsFekete ginibre n (F n)) {ρ : ℝ}
    (hρ : 1 < ρ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → 1 ≤ n * ((ρ - 1) / 3) → ∀ c : ℂ → ℂ,
      ∃ f ∈ weightedPoly ginibre (n * ρ), (∀ z ∈ F n, f z = c z) ∧
        ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤ D / n * ∑ z ∈ F n, ‖c z‖ ^ 2 := by
  obtain ⟨s₀, hs₀, hsep⟩ := isAdmissible_ginibre.lemma2_5_separated hF
  set ε := (ρ - 1) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨c₀, P, hc, hP, hdiv⟩ := exists_norm_corrKernel_div_le hε0 0
  obtain ⟨M, hM, hKM⟩ := exists_norm_corrKernel_ginibre_le
  obtain ⟨B, hB, hsum⟩ := exists_sum_inv_one_add_mul_dist_le hs₀
  refine ⟨M / (c₀ ^ 2 * ε) * (P ^ 3 * B), by positivity, fun n hn hnε c ↦ ?_⟩
  have ht0 : 0 < (n : ℝ) * ε := one_pos.trans_le hnε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ0 : 0 < (n : ℝ) * ρ := mul_pos hn0 (by linarith)
  set K := corrKernel ginibre (n * ε) with hK
  obtain ⟨l, hl, hδ, hle, -⟩ := isAdmissible_ginibre.exists_lagrange (hF n)
  have hl1 : ∀ a ∈ F n, ∀ z, ‖l a z‖ ≤ 1 := fun a ha z ↦
    (hle a ha z).trans (gapWeight_ginibre_le_one (by positivity) z)
  have hD (m : ℕ) : closedBall (0 : ℂ) (1 + 0 / √m) = closedBall 0 1 := by rw [zero_div, add_zero]
  simp only [hD] at hdiv
  set L : ℂ → ℂ → ℂ := fun a z ↦ (K z a / K a a) ^ 3 * l a z with hL
  have hKa : ∀ a ∈ F n, c₀ * (n * ε) ≤ ‖K a a‖ := fun a ha ↦
    (hdiv n hnε a (fekete_subset_closedBall (hF n) ha)).1
  have hKa0 : ∀ a ∈ F n, K a a ≠ 0 := fun a ha h ↦ by
    have h1 := hKa a ha
    rw [h, norm_zero] at h1
    exact (mul_pos hc ht0).not_ge h1
  have hdeg : (n : ℝ) + n * ε + n * ε + n * ε = n * ρ := by rw [hε]; ring
  have hLmem : ∀ a ∈ F n, L a ∈ weightedPoly ginibre (n * ρ) := by
    intro a ha
    have hH := isAdmissible_ginibre.isL2Space_weightedPoly ht0
    have hk : (fun x ↦ K x a) ∈ weightedPoly ginibre (n * ε) := hH.kernel_mem a
    have hg := mul_mem_weightedPoly (mul_mem_weightedPoly (mul_mem_weightedPoly (hl a ha) hk) hk) hk
    rw [hdeg] at hg
    have h1 := Submodule.smul_mem _ ((K a a)⁻¹ ^ 3) hg
    convert h1 using 1
    funext z
    simp only [hL, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hL1 : ∀ a ∈ F n, Integrable (L a) areaMeasure ∧
      ∫ z, ‖L a z‖ ∂areaMeasure ≤ M / (c₀ ^ 2 * ε) / n := by
    intro a ha
    have hbound : ∀ z ∈ (univ : Set ℂ), ‖L a z‖ ≤ M * (n * ε) / ‖K a a‖ ^ 3 * ‖K z a‖ ^ 2 := by
      intro z _
      have h2 : ‖K z a‖ ≤ M * (n * ε) := hKM _ hnε z a
      calc ‖L a z‖ = ‖K z a‖ ^ 3 / ‖K a a‖ ^ 3 * ‖l a z‖ := by
            simp only [hL, norm_mul, norm_pow, norm_div, div_pow]
        _ ≤ ‖K z a‖ ^ 3 / ‖K a a‖ ^ 3 * 1 := by
          gcongr
          exact hl1 a ha z
        _ = ‖K z a‖ / ‖K a a‖ ^ 3 * ‖K z a‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have hm : AEStronglyMeasurable (L a) (areaMeasure.restrict univ) :=
      ((isAdmissible_ginibre.isL2Space_weightedPoly hρ0).memLp _
        (hLmem a ha)).aestronglyMeasurable.restrict
    obtain ⟨hi, hint⟩ := integral_norm_le_of_le_kernel_sq ht0 MeasurableSet.univ hm
      (by positivity) hbound
    rw [setIntegral_univ] at hint
    refine ⟨integrableOn_univ.1 hi, hint.trans ?_⟩
    have h3 := hKa a ha
    have h4 : 0 < ‖K a a‖ := norm_pos_iff.2 (hKa0 a ha)
    calc M * (n * ε) / ‖K a a‖ ^ 3 * ‖K a a‖ = M * (n * ε) / ‖K a a‖ ^ 2 := by
          field_simp
      _ ≤ M * (n * ε) / (c₀ * (n * ε)) ^ 2 := by gcongr
      _ = M / (c₀ ^ 2 * ε) / n := by
        have hε' : ε ≠ 0 := hε0.ne'
        field_simp
  have hLsum : ∀ z ∈ closedBall (0 : ℂ) 1, ∑ a ∈ F n, ‖L a z‖ ≤ P ^ 3 * B := by
    intro z hz
    refine (Finset.sum_le_sum (g := fun a ↦ P ^ 3 * ((1 + √n * ‖z - a‖) ^ 3)⁻¹)
      fun a ha ↦ ?_).trans ?_
    · have haD := fekete_subset_closedBall (hF n) ha
      have h1 := (hdiv n hnε a haD).2 z hz a haD
      rw [← hK] at h1
      calc ‖L a z‖ = (‖K z a‖ / ‖K a a‖) ^ 3 * ‖l a z‖ := by
            simp only [hL, norm_mul, norm_pow, norm_div]
        _ ≤ (P * (1 + √n * ‖z - a‖)⁻¹) ^ 3 * 1 := by
          gcongr
          exact hl1 a ha z
        _ = _ := by rw [mul_one, mul_pow, inv_pow]
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum n hn _ (hsep n hn) z) (by positivity)
  obtain ⟨f, hf, hfc, hfi⟩ := exists_interpolation_of_lagrange hρ0 hLmem (fun a ha b hb ↦ by
      simp only [hL, hδ a ha b hb]
      split_ifs with hab
      · subst hab
        rw [div_self (hKa0 a ha), one_pow, one_mul]
      · rw [mul_zero]) (by positivity : 0 ≤ P ^ 3 * B) (fun a ha ↦ (hL1 a ha).2)
    (fun a ha ↦ (hL1 a ha).1) hLsum c
  refine ⟨f, hf, hfc, hfi.trans_eq ?_⟩
  ring

/-- **Lemma 2.7**, interpolation part. -/
theorem lemma2_7_interpolating (hF : ∀ n, IsFekete ginibre n (F n)) {ρ : ℝ} (hρ : 1 < ρ) :
    IsInterpolating ginibre ρ F := by
  obtain ⟨D, hD, hlarge⟩ := exists_interpolation_large hF hρ
  have hsmall := fun (n : ℕ) (hn : 1 ≤ n) ↦ exists_interpolation_const hn (hF n) hρ
  choose! E hE0 hE using hsmall
  set N := ⌈((ρ - 1) / 3)⁻¹⌉₊
  have hρ0 : 0 < ρ := by linarith
  set S := ∑ m ∈ Finset.Icc 1 N, E m * (m * ρ)
  have hterm : ∀ m ∈ Finset.Icc 1 N, 0 ≤ E m * (m * ρ) := fun m hm ↦
    mul_nonneg (hE0 m (Finset.mem_Icc.1 hm).1) (mul_nonneg m.cast_nonneg hρ0.le)
  have hS0 : 0 ≤ S := Finset.sum_nonneg hterm
  refine ⟨D * ρ + S, fun n hn c ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnρ : 0 < (n : ℝ) * ρ := mul_pos hn0 hρ0
  have hsum0 : 0 ≤ ∑ z ∈ F n, ‖c z‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hnε : 1 ≤ n * ((ρ - 1) / 3)
  · obtain ⟨f, hf, hfc, hfi⟩ := hlarge n hn hnε c
    refine ⟨f, hf, hfc, hfi.trans (mul_le_mul_of_nonneg_right ?_ hsum0)⟩
    rw [mul_one_div, le_div_iff₀ hnρ]
    have h1 : D / n * (n * ρ) = D * ρ := by field_simp
    linarith
  · have hnN : n ∈ Finset.Icc 1 N := by
      have hε0 : 0 < (ρ - 1) / 3 := by linarith
      have h1 : (n : ℝ) ≤ ((ρ - 1) / 3)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hε0]
        exact (not_le.1 hnε).le
      exact Finset.mem_Icc.2 ⟨hn, by exact_mod_cast h1.trans (Nat.le_ceil _)⟩
    obtain ⟨f, hf, hfc, hfi⟩ := hE n hn c
    refine ⟨f, hf, hfc, hfi.trans (mul_le_mul_of_nonneg_right ?_ hsum0)⟩
    rw [mul_one_div, le_div_iff₀ hnρ]
    exact (Finset.single_le_sum hterm hnN).trans
      (le_add_of_nonneg_left (mul_nonneg hD hρ0.le))

/-! ### Theorem 1.5 -/

/-- Letting `ρ` tend to `1` in Lemmas 2.6 and 2.7. -/
private lemma densities_eq_of_forall {Z : ℕ → Finset ℂ} {ζ : ℕ → ℂ} {α : ℝ}
    (hlow : ∀ ρ, 0 < ρ → ρ < 1 → ENNReal.ofReal (ρ * α) ≤ lowerDensity ginibre Z ζ)
    (hup : ∀ ρ, 1 < ρ → upperDensity ginibre Z ζ ≤ ENNReal.ofReal (ρ * α)) :
    lowerDensity ginibre Z ζ = ENNReal.ofReal α ∧
      upperDensity ginibre Z ζ = ENNReal.ofReal α := by
  have ht : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ * α)) (𝓝 1) (𝓝 (ENNReal.ofReal α)) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const α)
    rwa [one_mul] at h
  have h1 : ENNReal.ofReal α ≤ lowerDensity ginibre Z ζ := by
    refine le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ using hlow ρ hρ.1 hρ.2
  have h2 : upperDensity ginibre Z ζ ≤ ENNReal.ofReal α := by
    refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
    exact eventually_mem_nhdsWithin.mono hup
  have h3 := lowerDensity_le_upperDensity ginibre Z ζ
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩

/-- **Theorem 1.5 (1)**. -/
theorem theorem1_5_top (hF : ∀ n, IsFekete ginibre n (F n)) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop atTop) :
    lowerDensity ginibre F ζ = 1 ∧ upperDensity ginibre F ζ = 1 := by
  have h := densities_eq_of_forall (Z := F) (ζ := ζ) (α := 1)
    (fun ρ hρ hρ1 ↦ by
      rw [mul_one]
      exact lemma2_6_i_top hρ (lemma2_7_mFamily hF hρ hρ1) hζ hL)
    (fun ρ hρ ↦ by
      rw [mul_one]
      exact lemma2_6_ii_top (by linarith) (fun n ↦ fekete_subset_closedBall (hF n))
        (lemma2_7_interpolating hF hρ) hζ hL)
  rwa [ENNReal.ofReal_one] at h

/-- **Theorem 1.5 (2)**. -/
theorem theorem1_5 (hF : ∀ n, IsFekete ginibre n (F n)) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    {L : ℝ} (hL : Tendsto (fun n : ℕ ↦ √n * (1 - ‖ζ n‖)) atTop (𝓝 L)) :
    lowerDensity ginibre F ζ = 1 / 2 ∧ upperDensity ginibre F ζ = 1 / 2 := by
  have h := densities_eq_of_forall (Z := F) (ζ := ζ) (α := 1 / 2)
    (fun ρ hρ hρ1 ↦ by
      rw [mul_one_div]
      exact lemma2_6_i hρ (lemma2_7_mFamily hF hρ hρ1) hζ hL)
    (fun ρ hρ ↦ by
      rw [mul_one_div]
      exact lemma2_6_ii (by linarith) (fun n ↦ fekete_subset_closedBall (hF n))
        (lemma2_7_interpolating hF hρ) hζ hL)
  have h2 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rwa [h2] at h

/-- **Remark 1.6**: Theorem 1.5 (2) with a bounded sequence instead of a convergent one. (The other
case of the remark, `lim inf = +∞`, is `theorem1_5_top`.) -/
theorem remark1_6 (hF : ∀ n, IsFekete ginibre n (F n)) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ 1)
    {M : ℝ} (hM : ∀ᶠ n : ℕ in atTop, √n * (1 - ‖ζ n‖) ≤ M) :
    lowerDensity ginibre F ζ = 1 / 2 ∧ upperDensity ginibre F ζ = 1 / 2 := by
  -- move the centres to the unit circle
  set ζ' : ℕ → ℂ := fun n ↦ if ζ n = 0 then 1 else ζ n / ‖ζ n‖ with hζ'
  have h1 : ∀ n, ‖ζ' n‖ = 1 := fun n ↦ by
    by_cases h : ζ n = 0 <;> simp [hζ', h]
  have hd : ∀ᶠ n : ℕ in atTop, dist (ζ n) (ζ' n) ≤ M / √n := by
    filter_upwards [hM, eventually_gt_atTop 0] with n hn hn0
    have hs : 0 < √(n : ℝ) := by positivity
    rw [le_div_iff₀ hs]
    have : dist (ζ n) (ζ' n) = 1 - ‖ζ n‖ := by
      by_cases h : ζ n = 0
      · simp [hζ', h]
      · have h0 : (‖ζ n‖ : ℂ) ≠ 0 := by simpa using h
        have e : ζ n - ζ' n = ζ n / ‖ζ n‖ * ((‖ζ n‖ - 1 : ℝ) : ℂ) := by
          simp only [hζ', h, ite_false]
          push_cast
          field_simp
        rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [hζ n])]
        simp [h]
    rw [this, mul_comm]
    exact hn
  obtain ⟨a, b⟩ := densities_ginibre_eq_of_dist_le (Z := F) hd
  rw [a, b]
  exact theorem1_5 hF (fun n ↦ (h1 n).le) (L := 0) (by simp [h1])

end WeightedFekete

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Density

/-!
# Equidistribution of the bulk part of a Fekete set

Section 6: Lemmas 6.2–6.6 and the parts (2) and (3) of Lemma 2.5.

All the estimates are proved for a sequence of sets `Tₙ` on which the kernel `𝐊 = 𝐊_{nε}` satisfies
`𝐊(z, z) ≥ c n`, and are applied to `Tₙ = Sₙ` (Theorem 1.3) and to
`Tₙ = {z ∈ S : √n dist(z, ℂ ∖ S) ≥ M}` (the strong form).

* Lemma 6.2 is `∫ |𝐊(·, a)|² = 𝐊(a, a) ≥ c n`.
* The interpolating part: `Lₐ = (𝐊(·, a) / 𝐊(a, a))² ℓₐ`, with `ℓₐ` the Lagrange functions, and
  interpolation of operators (`setIntegral_norm_sq_sum_le`), for large `n`; the finitely many
  other `n` are treated with `ℓₐ e^{-n(ρ-1)(Q-Q(a))/2}`.
* The sampling part: the Lagrange formula for `f (𝐊(·, z) / 𝐊(z, z))²`, at the point `z`.

## Implementation notes

* Lemmas 6.3, 6.5 and 6.6 do not use the exponential decay of the kernel (Lemma 2.10 (ii)), unlike
  the paper: `∑ₐ |𝐊(a, z)|² ≤ C n ∫ |𝐊(·, z)|²` for separated points `a` (formula (2.2)), and
  `∫ |𝐊(·, a)|² = 𝐊(a, a) ≤ C n`. The case distinction in the paper's Lemma 6.5 is not needed.
* The paper quotes the Riesz–Thorin theorem; the case `p = 2` follows from Cauchy–Schwarz.
* Theorem 1.3 is stated for all large `n`, not for all `n`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace WeightedFekete

open Classical in
/-- The part `F'ₙ = Fₙ ∩ Sₙ` of a family. -/
noncomputable def innerPart (Q : ℂ → WithTop ℝ) (F : ℕ → Finset ℂ) (n : ℕ) : Finset ℂ :=
  (F n).filter (· ∈ innerDroplet Q n)

/-- Interpolation of operators for a finite family of functions `L a`: if `∫_U |L a| ≤ A` and
`∑ |L a| ≤ B` on `U`, then `∫_U |∑ c a L a|² ≤ A B ∑ |c a|²` (Riesz–Thorin theorem). -/
theorem setIntegral_norm_sq_sum_le {Z : Finset ℂ} {L : ℂ → ℂ → ℂ} {U : Set ℂ} {A B : ℝ}
    (hU : MeasurableSet U) (hL : ∀ a ∈ Z, IntegrableOn (L a) U areaMeasure)
    (hB : 0 ≤ B) (h1 : ∀ a ∈ Z, ∫ z in U, ‖L a z‖ ∂areaMeasure ≤ A)
    (h2 : ∀ z ∈ U, ∑ a ∈ Z, ‖L a z‖ ≤ B) (c : ℂ → ℂ) :
    ∫ z in U, ‖∑ a ∈ Z, c a * L a z‖ ^ 2 ∂areaMeasure ≤ A * B * ∑ a ∈ Z, ‖c a‖ ^ 2 := by
  have hCS : ∀ z ∈ U, ‖∑ a ∈ Z, c a * L a z‖ ^ 2 ≤ B * ∑ a ∈ Z, ‖c a‖ ^ 2 * ‖L a z‖ := by
    intro z hz
    have h1 : (∑ a ∈ Z, ‖c a‖ * ‖L a z‖) ^ 2 ≤
        (∑ a ∈ Z, ‖c a‖ ^ 2 * ‖L a z‖) * ∑ a ∈ Z, ‖L a z‖ :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Z
        (fun _ _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)) (fun _ _ ↦ norm_nonneg _)
        fun _ _ ↦ le_of_eq (by ring)
    have h3 : ‖∑ a ∈ Z, c a * L a z‖ ≤ ∑ a ∈ Z, ‖c a‖ * ‖L a z‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (h1.trans ?_)
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (h2 z hz)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have hint : ∀ a ∈ Z, Integrable (fun z ↦ ‖c a‖ ^ 2 * ‖L a z‖) (areaMeasure.restrict U) :=
    fun a ha ↦ (hL a ha).norm.const_mul _
  calc ∫ z in U, ‖∑ a ∈ Z, c a * L a z‖ ^ 2 ∂areaMeasure
      ≤ ∫ z in U, B * ∑ a ∈ Z, ‖c a‖ ^ 2 * ‖L a z‖ ∂areaMeasure := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          ((integrable_finsetSum _ hint).const_mul _) ?_
        filter_upwards [ae_restrict_mem hU] with z hz
        exact hCS z hz
    _ = B * ∑ a ∈ Z, ‖c a‖ ^ 2 * ∫ z in U, ‖L a z‖ ∂areaMeasure := by
        simp only [integral_const_mul, integral_finsetSum _ hint]
    _ ≤ B * ∑ a ∈ Z, ‖c a‖ ^ 2 * A := by
        gcongr with a ha
        exact h1 a ha
    _ = A * B * ∑ a ∈ Z, ‖c a‖ ^ 2 := by rw [← Finset.sum_mul]; ring

/-! ### Estimates on sets where the diagonal of the kernel is large -/

section General

variable {Q : ℂ → WithTop ℝ} {ε c : ℝ} {T F Z : ℕ → Finset ℂ} {U : ℕ → Set ℂ}

private lemma norm_corrKernel_comm (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) (z w : ℂ) :
    ‖corrKernel Q t z w‖ = ‖corrKernel Q t w z‖ := by
  rw [corrKernel, corrKernel, ← (hQ.isL2Space_weightedPoly ht).conj_kernel w z, RCLike.norm_conj]

private lemma integral_norm_corrKernel_sq (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ∫ w, ‖corrKernel Q t z w‖ ^ 2 ∂areaMeasure = ‖corrKernel Q t z z‖ := by
  have h := (hQ.isL2Space_weightedPoly ht).integral_norm_kernel_sq z
  have h0 : 0 ≤ ∫ w, ‖corrKernel Q t z w‖ ^ 2 ∂areaMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [corrKernel, ← h, Complex.norm_real, Real.norm_of_nonneg]
  · rfl
  · exact h0

private lemma integrable_norm_corrKernel_sq (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Integrable (fun w ↦ ‖corrKernel Q t z w‖ ^ 2) areaMeasure := by
  have hH := hQ.isL2Space_weightedPoly ht
  have h := (hH.memLp _ (hH.kernel_mem z)).norm.integrable_sq
  refine h.congr (ae_of_all _ fun w ↦ ?_)
  exact congrArg (· ^ 2) (norm_corrKernel_comm hQ ht w z)

private lemma aestronglyMeasurable_corrKernel_div (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t)
    (a : ℂ) : AEStronglyMeasurable
      (fun z ↦ corrKernel Q t a z / corrKernel Q t z z) areaMeasure := by
  have hH := hQ.isL2Space_weightedPoly ht
  have h1 : AEStronglyMeasurable (fun z ↦ corrKernel Q t a z) areaMeasure := by
    refine (Complex.continuous_conj.comp_aestronglyMeasurable
      (hH.memLp _ (hH.kernel_mem a)).aestronglyMeasurable).congr (ae_of_all _ fun z ↦ ?_)
    exact hH.conj_kernel z a
  have h2 : AEStronglyMeasurable (fun z ↦ corrKernel Q t z z) areaMeasure := by
    obtain ⟨b, hb⟩ := hH.exists_isONB
    have := hH.finiteDimensional
    simp only [corrKernel, hH.kernel_eq_sum hb]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    have hj := (hH.memLp _ (b j).property).aestronglyMeasurable
    exact hj.mul (Complex.continuous_conj.comp_aestronglyMeasurable hj)
  exact (h1.aemeasurable.div h2.aemeasurable).aestronglyMeasurable

private lemma gapWeight_le_one (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    gapWeight Q t z ≤ 1 := by
  rw [gapWeight]
  split_ifs with h
  · exact zero_le_one
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h
  have h1 := hQ.equilibriumPotential_le z
  rw [← ha, WithTop.coe_le_coe] at h1
  have h2 : finitePart Q z = a := by simp [finitePart, ← ha]
  rw [Real.exp_le_one_iff, h2, neg_nonpos]
  exact mul_nonneg ht (sub_nonneg.2 h1)

private lemma exists_norm_corrKernel_self_le (hQ : IsAdmissible Q) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z, ‖corrKernel Q (n * ε) z z‖ ≤ C * n := by
  obtain ⟨C, hC, h⟩ := hQ.lemma2_10_i hε
  refine ⟨C * ε, mul_pos hC hε, fun n hn z ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : ε ≤ n * ε := le_mul_of_one_le_left hε.le hn1
  have ht0 : (0 : ℝ) ≤ n * ε := hε.le.trans ht
  have hg := gapWeight_le_one hQ (div_nonneg ht0 zero_le_two) z
  have hg0 : 0 ≤ gapWeight Q (n * ε / 2) z := by
    rw [gapWeight]
    split_ifs
    exacts [le_rfl, (Real.exp_pos _).le]
  calc ‖corrKernel Q (n * ε) z z‖
      ≤ C * (n * ε) * gapWeight Q (n * ε / 2) z * gapWeight Q (n * ε / 2) z := h _ ht z z
    _ ≤ C * (n * ε) * 1 * 1 := by gcongr
    _ = C * ε * n := by ring

/-- The sum of `|𝐊(z, a)|²` over separated points `a` of the droplet is `≤ C n²`. -/
private lemma exists_sum_norm_corrKernel_sq_le (hQ : IsAdmissible Q) (hε : 0 < ε)
    (hsep : IsUniformlySeparated Z) (hZ : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z,
      ∑ a ∈ Z n, ‖corrKernel Q (n * ε) z a‖ ^ 2 ≤ C * n ^ 2 := by
  obtain ⟨s, hs, hsep⟩ := hsep
  obtain ⟨r₀, C₁, hr₀, hC₁, hsum⟩ := hQ.exists_sum_norm_sq_le
  obtain ⟨C₂, hC₂, hdiag⟩ := exists_norm_corrKernel_self_le hQ hε
  set κ : ℝ := min r₀ (min (s / 2) (1 / √ε))
  have hκ : 0 < κ := lt_min hr₀ (lt_min (half_pos hs) (by positivity))
  refine ⟨C₁ / κ ^ 2 * C₂, by positivity, fun n hn z ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have ht : (0 : ℝ) < n * ε := mul_pos hn0 hε
  have hH := hQ.isL2Space_weightedPoly ht
  have hsn : 1 ≤ √n := Real.one_le_sqrt.2 hn1
  set r := κ / √n with hrdef
  have hr : 0 < r := by positivity
  have hrr : r ≤ r₀ := (div_le_self hκ.le hsn).trans (min_le_left _ _)
  have htr : n * ε * r ^ 2 ≤ 1 := by
    have h1 : κ ≤ 1 / √ε := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : κ ^ 2 ≤ 1 / ε := by
      have := pow_le_pow_left₀ hκ.le h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt hε.le] at this
    rw [hrdef, div_pow, Real.sq_sqrt hn0.le]
    calc n * ε * (κ ^ 2 / n) = ε * κ ^ 2 := by field_simp
      _ ≤ ε * (1 / ε) := by gcongr
      _ = 1 := by field_simp
  have hZsep : ∀ a ∈ Z n, ∀ b ∈ Z n, a ≠ b → 2 * r ≤ dist a b := fun a ha b hb hab ↦ by
    refine le_trans ?_ (hsep n hn a ha b hb hab).le
    have h1 : κ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [hrdef, ← mul_div_assoc]
    gcongr
    linarith
  have h := hsum _ ht _ (hH.kernel_mem z) r hr hrr htr (Z n) (hZ n) hZsep univ
    fun _ _ ↦ subset_univ _
  rw [setIntegral_univ] at h
  have hI : ∫ w, ‖kernel areaMeasure (weightedPoly Q (n * ε)) w z‖ ^ 2 ∂areaMeasure ≤ C₂ * n := by
    refine le_trans (le_of_eq ?_) (hdiag n hn z)
    rw [← integral_norm_corrKernel_sq hQ ht z]
    exact integral_congr_ae (ae_of_all _ fun w ↦
      congrArg (· ^ 2) (norm_corrKernel_comm hQ ht w z))
  calc ∑ a ∈ Z n, ‖corrKernel Q (n * ε) z a‖ ^ 2
      = ∑ a ∈ Z n, ‖kernel areaMeasure (weightedPoly Q (n * ε)) a z‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) (norm_corrKernel_comm hQ ht z a)
    _ ≤ C₁ / r ^ 2 * (C₂ * n) := h.trans (mul_le_mul_of_nonneg_left hI (by positivity))
    _ = C₁ / κ ^ 2 * C₂ * n ^ 2 := by
        rw [hrdef, div_pow, Real.sq_sqrt hn0.le]
        field_simp

private lemma norm_div_sq_le {K D : ℂ} {d : ℝ} (hd : 0 < d) (hD : d ≤ ‖D‖) :
    ‖K / D‖ ^ 2 ≤ ‖K‖ ^ 2 / d ^ 2 := by
  rw [norm_div, div_pow]
  gcongr

/-- Lemma 6.2 at a point where `𝐊(a, a) ≥ c n`. -/
private lemma integral_norm_div_sq_le (hQ : IsAdmissible Q) (hε : 0 < ε) (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) {a : ℂ} (ha : c * n ≤ ‖corrKernel Q (n * ε) a a‖) :
    Integrable (fun z ↦ ‖corrKernel Q (n * ε) z a / corrKernel Q (n * ε) a a‖ ^ 2) areaMeasure ∧
      ∫ z, ‖corrKernel Q (n * ε) z a / corrKernel Q (n * ε) a a‖ ^ 2 ∂areaMeasure ≤
        1 / c / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (0 : ℝ) < n * ε := mul_pos hn0 hε
  have hD : 0 < ‖corrKernel Q (n * ε) a a‖ := (mul_pos hc hn0).trans_le ha
  have he : (fun z ↦ ‖corrKernel Q (n * ε) z a / corrKernel Q (n * ε) a a‖ ^ 2) =
      fun z ↦ ‖corrKernel Q (n * ε) a z‖ ^ 2 / ‖corrKernel Q (n * ε) a a‖ ^ 2 := by
    funext z
    rw [norm_div, div_pow, norm_corrKernel_comm hQ ht z a]
  rw [he]
  refine ⟨(integrable_norm_corrKernel_sq hQ ht a).div_const _, ?_⟩
  rw [integral_div, integral_norm_corrKernel_sq hQ ht a, div_div]
  calc ‖corrKernel Q (n * ε) a a‖ / ‖corrKernel Q (n * ε) a a‖ ^ 2
      = 1 / ‖corrKernel Q (n * ε) a a‖ := by field_simp
    _ ≤ 1 / (c * n) := one_div_le_one_div_of_le (mul_pos hc hn0) ha

/-- Lemmas 6.3 and 6.6 on the points where `𝐊 ≥ c n`: the sums of `|𝐊(z, a) / D|²` with
`|D| ≥ c n` are bounded. -/
private lemma exists_sum_norm_div_sq_le (hQ : IsAdmissible Q) (hε : 0 < ε) (hc : 0 < c)
    (hsep : IsUniformlySeparated Z) (hZ : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z, ∀ D : ℂ → ℂ, (∀ a ∈ Z n, c * n ≤ ‖D a‖) →
      ∑ a ∈ Z n, ‖corrKernel Q (n * ε) z a / D a‖ ^ 2 ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_sum_norm_corrKernel_sq_le hQ hε hsep hZ
  refine ⟨C / c ^ 2, by positivity, fun n hn z D hD ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ a ∈ Z n, ‖corrKernel Q (n * ε) z a / D a‖ ^ 2
      ≤ ∑ a ∈ Z n, ‖corrKernel Q (n * ε) z a‖ ^ 2 / (c * n) ^ 2 :=
        Finset.sum_le_sum fun a ha ↦ norm_div_sq_le (mul_pos hc hn0) (hD a ha)
    _ ≤ C * n ^ 2 / (c * n) ^ 2 := by
        rw [← Finset.sum_div]
        gcongr
        exact h n hn z
    _ = C / c ^ 2 := by field_simp

/-- Lemma 6.5 on the sets where `𝐊 ≥ c n`. -/
private lemma exists_setIntegral_norm_div_sq_le (hQ : IsAdmissible Q) (hε : 0 < ε) (hc : 0 < c)
    (hU : ∀ n, MeasurableSet (U n)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ z ∈ U n, c * n ≤ ‖corrKernel Q (n * ε) z z‖) → ∀ a,
        ∫ z in U n, ‖corrKernel Q (n * ε) a z / corrKernel Q (n * ε) z z‖ ^ 2 ∂areaMeasure ≤
          C / n := by
  obtain ⟨C, hC, h⟩ := exists_norm_corrKernel_self_le hQ hε
  refine ⟨C / c ^ 2, by positivity, fun n hn hd a ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (0 : ℝ) < n * ε := mul_pos hn0 hε
  have hint := integrable_norm_corrKernel_sq hQ ht a
  calc ∫ z in U n, ‖corrKernel Q (n * ε) a z / corrKernel Q (n * ε) z z‖ ^ 2 ∂areaMeasure
      ≤ ∫ z in U n, ‖corrKernel Q (n * ε) a z‖ ^ 2 / (c * n) ^ 2 ∂areaMeasure := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (hint.div_const _).integrableOn ?_
        filter_upwards [ae_restrict_mem (hU n)] with z hz
        exact norm_div_sq_le (mul_pos hc hn0) (hd z hz)
    _ ≤ ∫ z, ‖corrKernel Q (n * ε) a z‖ ^ 2 / (c * n) ^ 2 ∂areaMeasure :=
        setIntegral_le_integral (hint.div_const _) (ae_of_all _ fun _ ↦ by positivity)
    _ ≤ C * n / (c * n) ^ 2 := by
        rw [integral_div, integral_norm_corrKernel_sq hQ ht a]
        gcongr
        exact h n hn a
    _ = C / c ^ 2 / n := by field_simp

end General

/-! ### Interpolating and sampling families -/

section Families

variable {Q : ℂ → WithTop ℝ} {ρ c : ℝ} {F : ℕ → Finset ℂ} {U : ℕ → Set ℂ}

/-- The interpolation property at the level `n`, with constant `C`. -/
private def InterpAt (Q : ℂ → WithTop ℝ) (ρ : ℝ) (n : ℕ) (Z : Finset ℂ) (C : ℝ) : Prop :=
  ∀ d : ℂ → ℂ, ∃ f ∈ weightedPoly Q (n * ρ), (∀ z ∈ Z, f z = d z) ∧
    ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤ C * (1 / (n * ρ)) * ∑ z ∈ Z, ‖d z‖ ^ 2

private lemma InterpAt.mono {n : ℕ} {Z : Finset ℂ} {C C' : ℝ} (hρ : 0 ≤ ρ)
    (h : InterpAt Q ρ n Z C) (hC : C ≤ C') : InterpAt Q ρ n Z C' := fun d ↦ by
  obtain ⟨f, hf, hfd, hI⟩ := h d
  exact ⟨f, hf, hfd, hI.trans (by gcongr)⟩

private lemma sum_mul_apply_eq {Z : Finset ℂ} {L : ℂ → ℂ → ℂ}
    (hL : ∀ a ∈ Z, ∀ b ∈ Z, L a b = if a = b then 1 else 0) (d : ℂ → ℂ) {b : ℂ} (hb : b ∈ Z) :
    ∑ a ∈ Z, d a * L a b = d b := by
  rw [Finset.sum_eq_single_of_mem b hb fun a ha hab ↦
    by rw [hL a ha b hb, ite_eq_right hab, mul_zero],
    hL b hb b hb, ite_eq_left rfl, mul_one]

/-- Interpolation at a single level `n`, with a constant depending on `n`. -/
private lemma exists_interpAt (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) (hρ : 1 < ρ)
    {n : ℕ} (hn : 1 ≤ n) {Z : Finset ℂ} (hZ : Z ⊆ F n) : ∃ C : ℝ, 0 ≤ C ∧ InterpAt Q ρ n Z C := by
  obtain ⟨l, hl, hld, -, -⟩ := hQ.exists_lagrange (hF n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < n * (ρ - 1) := mul_pos hn0 (sub_pos.2 hρ)
  have hnρ : (0 : ℝ) < n * ρ := mul_pos hn0 (zero_lt_one.trans hρ)
  set e : ℂ → ℂ := fun z ↦ (expWeight Q (n * (ρ - 1) / 2) z : ℂ) with he
  have hemem : e ∈ weightedPoly Q (n * (ρ - 1)) :=
    Submodule.mem_map.2 ⟨1, Polynomial.mem_degreeLT.2 (by
      rw [Polynomial.degree_one]
      exact_mod_cast Nat.ceil_pos.2 hs), by funext z; simp [he]⟩
  have he0 : ∀ a ∈ Z, e a ≠ 0 := fun a ha ↦ by
    have haS : a ∈ droplet Q := hQ.theorem1_1_subset (hF n) (hZ ha)
    have htop : Q a ≠ ⊤ := by
      rw [show Q a = _ from haS]
      exact WithTop.coe_ne_top
    simp [he, expWeight, htop]
  set g : ℂ → ℂ → ℂ := fun a ↦ (e a)⁻¹ • (l a * e) with hg
  have hgmem : ∀ a ∈ Z, g a ∈ weightedPoly Q (n * ρ) := fun a ha ↦ by
    have h := mul_mem_weightedPoly (hl a (hZ ha)) hemem
    rw [show (n : ℝ) + n * (ρ - 1) = n * ρ by ring] at h
    exact Submodule.smul_mem _ _ h
  have hgd : ∀ a ∈ Z, ∀ b ∈ Z, g a b = if a = b then 1 else 0 := fun a ha b hb ↦ by
    simp only [hg, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hld a (hZ ha) b (hZ hb)]
    split_ifs with hab
    · rw [one_mul, ← hab, inv_mul_cancel₀ (he0 a ha)]
    · rw [zero_mul, mul_zero]
  have hint : ∀ a ∈ Z, Integrable (fun z ↦ ‖g a z‖ ^ 2) areaMeasure := fun a ha ↦
    (((hQ.isL2Space_weightedPoly hnρ).memLp _ (hgmem a ha)).norm).integrable_sq
  set I := ∑ a ∈ Z, ∫ z, ‖g a z‖ ^ 2 ∂areaMeasure
  have hI0 : 0 ≤ I := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨I * (n * ρ), mul_nonneg hI0 hnρ.le, fun d ↦
    ⟨∑ a ∈ Z, d a • g a, Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (hgmem a ha),
      fun b hb ↦ ?_, ?_⟩⟩
  · simpa using sum_mul_apply_eq hgd d hb
  have hCS : ∀ z, ‖(∑ a ∈ Z, d a • g a) z‖ ^ 2 ≤
      (∑ a ∈ Z, ‖d a‖ ^ 2) * ∑ a ∈ Z, ‖g a z‖ ^ 2 := fun z ↦ by
    rw [Finset.sum_apply]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun a _ ↦ ?_)) 2)
      (Finset.sum_mul_sq_le_sq_mul_sq Z (fun a ↦ ‖d a‖) fun a ↦ ‖g a z‖)
    rw [Pi.smul_apply, norm_smul]
  calc ∫ z, ‖(∑ a ∈ Z, d a • g a) z‖ ^ 2 ∂areaMeasure
      ≤ ∫ z, (∑ a ∈ Z, ‖d a‖ ^ 2) * ∑ a ∈ Z, ‖g a z‖ ^ 2 ∂areaMeasure :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          ((integrable_finsetSum _ hint).const_mul _) (ae_of_all _ hCS)
    _ = (∑ a ∈ Z, ‖d a‖ ^ 2) * I := by rw [integral_const_mul, integral_finsetSum _ hint]
    _ = I * (n * ρ) * (1 / (n * ρ)) * ∑ a ∈ Z, ‖d a‖ ^ 2 := by
        have := hnρ.ne'
        have := hn0.ne'
        field_simp

open Classical in
/-- Interpolation for large `n` on the points of `Fₙ` where `𝐊 ≥ c n`, with a uniform constant. -/
private lemma exists_eventually_interpAt (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n))
    (hρ : 1 < ρ) (hc : 0 < c) (hd : ∀ᶠ n : ℕ in atTop, ∀ z ∈ U n,
      c * n ≤ ‖corrKernel Q (n * ((ρ - 1) / 2)) z z‖) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, InterpAt Q ρ n ((F n).filter (· ∈ U n)) C := by
  set ε := (ρ - 1) / 2 with hεdef
  have hε : 0 < ε := half_pos (sub_pos.2 hρ)
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hZF : ∀ n, (F n).filter (· ∈ U n) ⊆ F n := fun n ↦ Finset.filter_subset _ _
  obtain ⟨C, hC, hsum⟩ := exists_sum_norm_div_sq_le (Z := fun n ↦ (F n).filter (· ∈ U n))
    hQ hε hc (by
      obtain ⟨s, hs, h⟩ := hQ.lemma2_5_separated hF
      exact ⟨s, hs, fun n hn a ha b hb ↦ h n hn a (hZF n ha) b (hZF n hb)⟩)
    fun n ↦ (Finset.coe_subset.2 (hZF n)).trans (hQ.theorem1_1_subset (hF n))
  refine ⟨1 / c * C * ρ, ?_⟩
  filter_upwards [hd, eventually_ge_atTop 1] with n hdn hn d
  set Z := (F n).filter (· ∈ U n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (0 : ℝ) < n * ε := mul_pos hn0 hε
  have hnρ : (0 : ℝ) < n * ρ := mul_pos hn0 hρ0
  have hH := hQ.isL2Space_weightedPoly ht
  obtain ⟨l, hl, hld, hlg, -⟩ := hQ.exists_lagrange (hF n)
  have hdiag : ∀ a ∈ Z, c * n ≤ ‖corrKernel Q (n * ε) a a‖ := fun a ha ↦
    hdn a (Finset.mem_filter.1 ha).2
  set k : ℂ → ℂ → ℂ := fun a z ↦ corrKernel Q (n * ε) z a / corrKernel Q (n * ε) a a with hk
  set L : ℂ → ℂ → ℂ := fun a ↦ k a * k a * l a with hL
  have hkmem : ∀ a, k a ∈ weightedPoly Q (n * ε) := fun a ↦ by
    have : k a = (corrKernel Q (n * ε) a a)⁻¹ •
        fun z ↦ kernel areaMeasure (weightedPoly Q (n * ε)) z a := by
      funext z
      exact div_eq_inv_mul _ _
    rw [this]
    exact Submodule.smul_mem _ _ (hH.kernel_mem a)
  have hLmem : ∀ a ∈ Z, L a ∈ weightedPoly Q (n * ρ) := fun a ha ↦ by
    have h := mul_mem_weightedPoly (mul_mem_weightedPoly (hkmem a) (hkmem a)) (hl a (hZF n ha))
    rwa [show (n : ℝ) * ε + n * ε + n = n * ρ by rw [hεdef]; ring] at h
  have hLd : ∀ a ∈ Z, ∀ b ∈ Z, L a b = if a = b then 1 else 0 := fun a ha b hb ↦ by
    simp only [hL, Pi.mul_apply, hld a (hZF n ha) b (hZF n hb)]
    split_ifs with hab
    · have : corrKernel Q (n * ε) a a ≠ 0 :=
        norm_pos_iff.1 ((mul_pos hc hn0).trans_le (hdiag a ha))
      simp only [hk, ← hab, div_self this, mul_one]
    · rw [mul_zero]
  have hLk : ∀ a ∈ Z, ∀ z, ‖L a z‖ ≤ ‖k a z‖ ^ 2 := fun a ha z ↦ by
    have h1 := (hlg a (hZF n ha) z).trans
      (gapWeight_le_one hQ (div_nonneg hn0.le zero_le_two) z)
    simp only [hL, Pi.mul_apply, norm_mul]
    rw [← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) h1
  have hLint : ∀ a ∈ Z, Integrable (L a) areaMeasure := fun a ha ↦ by
    refine (integral_norm_div_sq_le hQ hε hc hn (hdiag a ha)).1.mono'
      ((hQ.isL2Space_weightedPoly hnρ).memLp _ (hLmem a ha)).aestronglyMeasurable
      (ae_of_all _ (hLk a ha))
  refine ⟨∑ a ∈ Z, d a • L a, Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (hLmem a ha),
    fun b hb ↦ by simpa using sum_mul_apply_eq hLd d hb, ?_⟩
  have h := setIntegral_norm_sq_sum_le (Z := Z) (L := L) (U := univ) (A := 1 / c / n) (B := C)
    MeasurableSet.univ (fun a ha ↦ (hLint a ha).integrableOn) hC
    (fun a ha ↦ by
      rw [setIntegral_univ]
      have hkint := integral_norm_div_sq_le hQ hε hc hn (hdiag a ha)
      exact (integral_mono (hLint a ha).norm hkint.1 (hLk a ha)).trans hkint.2)
    (fun z _ ↦ (Finset.sum_le_sum fun a ha ↦ hLk a ha z).trans (hsum n hn z _ hdiag)) d
  rw [setIntegral_univ] at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine h.trans_eq ?_
  have := hn0.ne'
  have := hρ0.ne'
  field_simp

open Classical in
/-- Lemma 2.5 (2) for the points of a Fekete set where `𝐊 ≥ c n`. -/
private theorem isInterpolating_filter (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n))
    (hρ : 1 < ρ) (hc : 0 < c) (hd : ∀ᶠ n : ℕ in atTop, ∀ z ∈ U n,
      c * n ≤ ‖corrKernel Q (n * ((ρ - 1) / 2)) z z‖) :
    IsInterpolating Q ρ (fun n ↦ (F n).filter (· ∈ U n)) := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ.le
  obtain ⟨C₁, h⟩ := exists_eventually_interpAt hQ hF hρ hc hd
  obtain ⟨n₀, h⟩ := eventually_atTop.1 h
  have hsmall : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (1 ≤ n → InterpAt Q ρ n ((F n).filter (· ∈ U n)) C) := fun n ↦ by
    by_cases hn : 1 ≤ n
    · obtain ⟨C, hC, h⟩ := exists_interpAt hQ hF hρ hn (Finset.filter_subset (· ∈ U n) (F n))
      exact ⟨C, hC, fun _ ↦ h⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hn⟩
  choose C hC hCi using hsmall
  have hsum : 0 ≤ ∑ n ∈ Finset.range n₀, C n := Finset.sum_nonneg fun n _ ↦ hC n
  refine ⟨|C₁| + ∑ n ∈ Finset.range n₀, C n, fun n hn ↦ ?_⟩
  by_cases hn0 : n₀ ≤ n
  · exact (h n hn0).mono hρ0 (le_add_of_le_of_nonneg (le_abs_self _) hsum)
  · refine (hCi n hn).mono hρ0 (le_add_of_nonneg_of_le (abs_nonneg _) ?_)
    exact Finset.single_le_sum (fun m _ ↦ hC m) (Finset.mem_range.2 (not_le.1 hn0))

/-- Lemma 2.5 (3) on the sets where `𝐊 ≥ c n`. -/
private theorem exists_setIntegral_le_sum (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n))
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (hU : ∀ n, MeasurableSet (U n))
    (hd : ∀ᶠ n : ℕ in atTop, ∀ z ∈ U n,
      c * n ≤ ‖corrKernel Q (n * ((1 - ρ) / 2)) z z‖) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z in U n, ‖f z‖ ^ 2 ∂areaMeasure ≤ C * (1 / (n * ρ)) * ∑ z ∈ F n, ‖f z‖ ^ 2 := by
  set ε := (1 - ρ) / 2 with hεdef
  have hε : 0 < ε := half_pos (sub_pos.2 hρ1)
  obtain ⟨C₅, -, h65⟩ := exists_setIntegral_norm_div_sq_le hQ hε hc hU
  obtain ⟨C₆, hC₆, h66⟩ := exists_sum_norm_div_sq_le hQ hε hc (hQ.lemma2_5_separated hF)
    fun n ↦ hQ.theorem1_1_subset (hF n)
  refine ⟨C₅ * C₆ * ρ, ?_⟩
  filter_upwards [hd, eventually_ge_atTop 1] with n hdn hn f hf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (0 : ℝ) < n * ε := mul_pos hn0 hε
  have hH := hQ.isL2Space_weightedPoly ht
  obtain ⟨l, hl, -, hlg, hlf⟩ := hQ.exists_lagrange (hF n)
  set k : ℂ → ℂ → ℂ := fun a z ↦ corrKernel Q (n * ε) a z / corrKernel Q (n * ε) z z with hk
  set L : ℂ → ℂ → ℂ := fun a z ↦ k a z ^ 2 * l a z with hL
  have hLk : ∀ a ∈ F n, ∀ z, ‖L a z‖ ≤ ‖k a z‖ ^ 2 := fun a ha z ↦ by
    have h1 := (hlg a ha z).trans (gapWeight_le_one hQ (div_nonneg hn0.le zero_le_two) z)
    simp only [hL, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) h1
  have hrep : ∀ z ∈ U n, f z = ∑ a ∈ F n, f a * L a z := fun z hz ↦ by
    have hD : corrKernel Q (n * ε) z z ≠ 0 :=
      norm_pos_iff.1 ((mul_pos hc hn0).trans_le (hdn z hz))
    set m : ℂ → ℂ := (corrKernel Q (n * ε) z z)⁻¹ •
      fun w ↦ kernel areaMeasure (weightedPoly Q (n * ε)) w z
    have hmm : m ∈ weightedPoly Q (n * ε) := Submodule.smul_mem _ _ (hH.kernel_mem z)
    have hg := mul_mem_weightedPoly hf (mul_mem_weightedPoly hmm hmm)
    rw [show (n : ℝ) * ρ + (n * ε + n * ε) = n by rw [hεdef]; ring] at hg
    have hmz : m z = 1 := inv_mul_cancel₀ hD
    have h := hlf _ hg z
    simp only [Pi.mul_apply, hmz, mul_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hma : m a = k a z := (div_eq_inv_mul _ _).symm
    simp only [hma, hL]
    ring
  have hLint : ∀ a ∈ F n, IntegrableOn (L a) (U n) areaMeasure ∧
      ∫ z in U n, ‖L a z‖ ∂areaMeasure ≤ C₅ / n := fun a ha ↦ by
    have hkm : AEStronglyMeasurable (k a) areaMeasure :=
      aestronglyMeasurable_corrKernel_div hQ ht a
    have hint : IntegrableOn (fun z ↦ ‖k a z‖ ^ 2) (U n) areaMeasure := by
      refine ((integrable_norm_corrKernel_sq hQ ht a).div_const ((c * n) ^ 2)).integrableOn.mono'
        (hkm.norm.pow 2).restrict ?_
      filter_upwards [ae_restrict_mem (hU n)] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_div_sq_le (mul_pos hc hn0) (hdn z hz)
    have hLm : AEStronglyMeasurable (L a) areaMeasure :=
      (hkm.pow 2).mul ((hQ.isL2Space_weightedPoly hn0).memLp _ (hl a ha)).aestronglyMeasurable
    have hLi : IntegrableOn (L a) (U n) areaMeasure :=
      hint.mono' hLm.restrict (ae_of_all _ (hLk a ha))
    exact ⟨hLi, (integral_mono hLi.norm hint (hLk a ha)).trans (h65 n hn hdn a)⟩
  have h := setIntegral_norm_sq_sum_le (hU n) (fun a ha ↦ (hLint a ha).1) hC₆
    (fun a ha ↦ (hLint a ha).2)
    (fun z hz ↦ (Finset.sum_le_sum fun a ha ↦ hLk a ha z).trans
      (by
        have hD : ∀ a ∈ F n, c * n ≤ ‖corrKernel Q (n * ε) z z‖ := fun _ _ ↦ hdn z hz
        refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ ↦ ?_) (h66 n hn z _ hD)
        simp only [hk, norm_div, norm_corrKernel_comm hQ ht a z])) f
  rw [setIntegral_congr_fun (hU n) fun z hz ↦ by rw [hrep z hz]]
  refine h.trans_eq ?_
  have := hn0.ne'
  have := hρ.ne'
  field_simp

end Families

/-! ### The diagonal of the kernel on the inner sets -/

section Diagonal

variable {Q : ℂ → WithTop ℝ} {ε : ℝ}

private lemma measurableSet_innerDroplet (hQ : IsAdmissible Q) (n : ℕ) :
    MeasurableSet (innerDroplet Q n) :=
  (hQ.isCompact_droplet.isClosed.inter
    (isClosed_le continuous_const (continuous_infDist_pt _))).measurableSet

private lemma measurableSet_deep (hQ : IsAdmissible Q) (M : ℝ) (n : ℕ) :
    MeasurableSet {z ∈ droplet Q | M ≤ √n * infDist z (droplet Q)ᶜ} :=
  (hQ.isCompact_droplet.isClosed.inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_infDist_pt _)))).measurableSet

private lemma exists_le_corrKernel_deep (hQ : IsAdmissible Q) (hε : 0 < ε) :
    ∃ c M : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ {z ∈ droplet Q | M ≤ √n * infDist z (droplet Q)ᶜ},
        c * n ≤ ‖corrKernel Q (n * ε) z z‖ := by
  obtain ⟨c, M, t₀, hc, h⟩ := hQ.exists_le_norm_corrKernel_self
  refine ⟨c * ε, M / √ε, mul_pos hc hε, ?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hε
  filter_upwards [ht.eventually_ge_atTop t₀] with n hn z hz
  have hM : M ≤ √(n * ε) * infDist z (droplet Q)ᶜ := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.2 hε)).1 hz.2
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    linarith
  calc c * ε * n = c * (n * ε) := by ring
    _ ≤ _ := h _ hn z hz.1 hM

private lemma exists_le_corrKernel_innerDroplet (hQ : IsAdmissible Q) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n,
      c * n ≤ ‖corrKernel Q (n * ε) z z‖ := by
  obtain ⟨c, M, hc, h⟩ := exists_le_corrKernel_deep hQ hε
  refine ⟨c, hc, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hlog.eventually_ge_atTop (max M 1), eventually_gt_atTop 0]
    with n hn hl hn0 z hz
  refine hn z ⟨hz.1, ?_⟩
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have h1 := mul_le_mul_of_nonneg_left hz.2 hsn.le
  have h2 : √(n : ℝ) * (2 * logScale n) = 2 * Real.log n ^ 2 := by
    rw [logScale]
    field_simp
  have h3 : M ≤ Real.log n := (le_max_left _ _).trans hl
  have h4 : 1 ≤ Real.log n := (le_max_right _ _).trans hl
  nlinarith

end Diagonal

/-! ### From the densities of subfamilies to those of the Fekete sets -/

section Transfer

variable {Q : ℂ → WithTop ℝ} {F : ℕ → Finset ℂ} {ζ : ℕ → ℂ} {U : ℕ → Set ℂ}

open Classical in
private lemma coe_filter_subset {S : Set ℂ} (h : ∀ n, (F n : Set ℂ) ⊆ S) (n : ℕ) :
    (((F n).filter (· ∈ U n) : Finset ℂ) : Set ℂ) ⊆ S :=
  (Finset.coe_subset.2 (Finset.filter_subset _ _)).trans (h n)

open Classical in
private lemma upperDensity_filter_eq (h : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, ball (ζ n) (R / √n) ⊆ U n) :
    upperDensity Q (fun n ↦ (F n).filter (· ∈ U n)) ζ = upperDensity Q F ζ := by
  refine congrArg (fun g : ℝ → ℝ≥0∞ ↦ limsup g atTop) (funext fun R ↦ limsup_congr ?_)
  filter_upwards [h R] with n hn
  have : ((F n).filter (· ∈ U n) : Set ℂ) ∩ ball (ζ n) (R / √n) =
      (F n : Set ℂ) ∩ ball (ζ n) (R / √n) := by
    ext z
    simp only [Finset.coe_filter, mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe]
    exact ⟨fun hz ↦ ⟨hz.1.1, hz.2⟩, fun hz ↦ ⟨⟨hz.1, hn hz.2⟩, hz.2⟩⟩
  simp only [densityQuotient, this]

private lemma density_eq_one (hl : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ENNReal.ofReal ρ ≤ lowerDensity Q F ζ)
    (hu : ∀ ρ : ℝ, 1 < ρ → upperDensity Q F ζ ≤ ENNReal.ofReal ρ) :
    lowerDensity Q F ζ = 1 ∧ upperDensity Q F ζ = 1 := by
  have hT : Tendsto ENNReal.ofReal (𝓝 1) (𝓝 1) := by
    simpa using ENNReal.continuous_ofReal.tendsto 1
  have h1 : 1 ≤ lowerDensity Q F ζ := by
    refine le_of_tendsto (hT.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ρ hρ
    exact hl ρ hρ.1 hρ.2
  have h2 : upperDensity Q F ζ ≤ 1 := by
    refine ge_of_tendsto (hT.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact hu ρ hρ
  have h3 := lowerDensity_le_upperDensity Q F ζ
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩

end Transfer

namespace IsAdmissible

variable {Q : ℂ → WithTop ℝ} {ε : ℝ} {F : ℕ → Finset ℂ}

/-- **Lemma 6.2**, for the factor `(𝐊_{εn}(z, a) / 𝐊_{εn}(a, a))²` of `Lⱼ`. -/
theorem lemma6_2 (hQ : IsAdmissible Q) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ a ∈ innerDroplet Q n,
      ∫ z, ‖corrKernel Q (n * ε) z a / corrKernel Q (n * ε) a a‖ ^ 2 ∂areaMeasure ≤ C / n := by
  obtain ⟨c, hc, h⟩ := exists_le_corrKernel_innerDroplet hQ hε
  refine ⟨1 / c, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1 a ha
  exact (integral_norm_div_sq_le hQ hε hc hn1 (hn a ha)).2

/-- **Lemma 6.3**. -/
theorem lemma6_3 (hQ : IsAdmissible Q) (hε : 0 < ε) (hF : IsUniformlySeparated F) : ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ z, ∑ a ∈ innerPart Q F n,
      ‖corrKernel Q (n * ε) z a / corrKernel Q (n * ε) a a‖ ^ 2 ≤ C := by
  classical
  obtain ⟨c, hc, h⟩ := exists_le_corrKernel_innerDroplet hQ hε
  have hsub : ∀ n, ∀ a ∈ innerPart Q F n, a ∈ F n ∧ a ∈ innerDroplet Q n := fun n a ha ↦
    Finset.mem_filter.1 ha
  obtain ⟨C, -, hC⟩ := exists_sum_norm_div_sq_le (Z := innerPart Q F) hQ hε hc (by
      obtain ⟨s, hs, hsep⟩ := hF
      exact ⟨s, hs, fun n hn a ha b hb ↦ hsep n hn a (hsub n a ha).1 b (hsub n b hb).1⟩)
    fun n a ha ↦ (hsub n a ha).2.1
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1 z
  exact hC n hn1 z _ fun a ha ↦ hn a (hsub n a ha).2

/-- **Lemma 2.5 (2)** and Lemma 6.4. -/
theorem lemma2_5_interpolating (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) {ρ : ℝ}
    (hρ : 1 < ρ) : IsInterpolating Q ρ (innerPart Q F) := by
  obtain ⟨c, hc, h⟩ := exists_le_corrKernel_innerDroplet hQ (half_pos (sub_pos.2 hρ))
  exact isInterpolating_filter hQ hF hρ hc h

/-- **Lemma 6.5**. -/
theorem lemma6_5 (hQ : IsAdmissible Q) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ a ∈ droplet Q, ∫ z in innerDroplet Q n,
      ‖corrKernel Q (n * ε) a z / corrKernel Q (n * ε) z z‖ ^ 2 ∂areaMeasure ≤ C / n := by
  obtain ⟨c, hc, h⟩ := exists_le_corrKernel_innerDroplet hQ hε
  obtain ⟨C, -, hC⟩ := exists_setIntegral_norm_div_sq_le hQ hε hc (measurableSet_innerDroplet hQ)
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1 a _
  exact hC n hn1 hn a

/-- **Lemma 6.6**. -/
theorem lemma6_6 (hQ : IsAdmissible Q) (hε : 0 < ε) (hF : IsUniformlySeparated F)
    (hFS : ∀ n, (F n : Set ℂ) ⊆ droplet Q) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ innerDroplet Q n, ∑ a ∈ F n,
        ‖corrKernel Q (n * ε) a z / corrKernel Q (n * ε) z z‖ ^ 2 ≤ C := by
  obtain ⟨c, hc, h⟩ := exists_le_corrKernel_innerDroplet hQ hε
  obtain ⟨C, -, hC⟩ := exists_sum_norm_div_sq_le hQ hε hc hF hFS
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1 z hz
  have ht : (0 : ℝ) < n * ε := mul_pos (by exact_mod_cast hn1) hε
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ ↦ ?_)
    (hC n hn1 z (fun _ ↦ corrKernel Q (n * ε) z z) fun _ _ ↦ hn z hz)
  simp only [norm_div, norm_corrKernel_comm hQ ht a z]

/-- **Lemma 2.5 (3)**. -/
theorem lemma2_5_innerMFamily (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) : IsInnerMFamily Q ρ F := by
  obtain ⟨c, hc, h⟩ := exists_le_corrKernel_innerDroplet hQ (half_pos (sub_pos.2 hρ1))
  exact ⟨fun n ↦ hQ.theorem1_1_subset (hF n), hQ.lemma2_5_separated hF,
    exists_setIntegral_le_sum hQ hF hρ hρ1 hc (measurableSet_innerDroplet hQ) h⟩

/-- **Theorem 1.3**. The hypothesis is only needed for large `n` (for all `n` it can be impossible,
because `3δₙ > 6` for `n = 55`). -/
theorem theorem1_3 (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) {ζ : ℕ → ℂ}
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : ∀ᶠ n in atTop, 3 * logScale n ≤ infDist (ζ n) (droplet Q)ᶜ) :
    lowerDensity Q F ζ = 1 ∧ upperDensity Q F ζ = 1 := by
  classical
  refine density_eq_one
    (fun ρ hρ hρ1 ↦ hQ.lemma2_4_i hρ (hQ.lemma2_5_innerMFamily hF hρ hρ1) hζ hd) fun ρ hρ ↦ ?_
  have hball : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, ball (ζ n) (R / √n) ⊆ innerDroplet Q n := by
    intro R
    have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hd, hlog.eventually_ge_atTop (max R 1), eventually_gt_atTop 0]
      with n hn hl hn0 w hw
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    have h1 : 1 ≤ Real.log n := (le_max_right _ _).trans hl
    have h2 : R / √n ≤ logScale n :=
      div_le_div_of_nonneg_right (by nlinarith [le_max_left R 1]) hsn.le
    have h3 : 0 < logScale n := div_pos (by positivity) hsn
    have h4 : dist w (ζ n) < logScale n := (mem_ball.1 hw).trans_le h2
    have h5 : infDist (ζ n) (droplet Q)ᶜ ≤ infDist w (droplet Q)ᶜ + dist (ζ n) w :=
      infDist_le_infDist_add_dist
    rw [dist_comm] at h5
    refine ⟨by_contra fun hwS ↦ ?_, by linarith⟩
    have h6 : infDist (ζ n) (droplet Q)ᶜ ≤ dist (ζ n) w := infDist_le_dist_of_mem hwS
    rw [dist_comm] at h6
    linarith
  have hsub : ∀ n, (innerPart Q F n : Set ℂ) ⊆ droplet Q :=
    coe_filter_subset fun n ↦ hQ.theorem1_1_subset (hF n)
  have h := hQ.lemma2_4_ii (zero_lt_one.trans hρ) hsub (hQ.lemma2_5_interpolating hF hρ) hζ hd
  rwa [show innerPart Q F = fun n ↦ (F n).filter (· ∈ innerDroplet Q n) from rfl,
    upperDensity_filter_eq hball] at h

/-- Theorem 1.3 under the weaker hypothesis `√n dist(zₙ, ℂ ∖ S) → ∞`. This is the part (i) of the
conjecture of Section 1.4, for potentials of class `C³`. -/
theorem theorem1_3_strong (hQ : IsAdmissible Q) (hF : ∀ n, IsFekete Q n (F n)) {ζ : ℕ → ℂ}
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) :
    lowerDensity Q F ζ = 1 ∧ upperDensity Q F ζ = 1 := by
  classical
  have hsub : ∀ n, (F n : Set ℂ) ⊆ droplet Q := fun n ↦ hQ.theorem1_1_subset (hF n)
  refine density_eq_one (fun ρ hρ hρ1 ↦ ?_) fun ρ hρ ↦ ?_
  · obtain ⟨c, M, hc, h⟩ := exists_le_corrKernel_deep hQ (half_pos (sub_pos.2 hρ1))
    obtain ⟨C, hC⟩ := exists_setIntegral_le_sum hQ hF hρ hρ1 hc (measurableSet_deep hQ M) h
    exact hQ.lemma2_4_i_strong hρ hsub (hQ.lemma2_5_separated hF) hC hζ hd
  obtain ⟨c, M, hc, h⟩ := exists_le_corrKernel_deep hQ (half_pos (sub_pos.2 hρ))
  have hball : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop,
      ball (ζ n) (R / √n) ⊆ {z ∈ droplet Q | M ≤ √n * infDist z (droplet Q)ᶜ} := by
    intro R
    filter_upwards [hd.eventually_ge_atTop (max M 0 + max R 0 + 1), eventually_gt_atTop 0]
      with n hn hn0 w hw
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    have h1 : √n * dist w (ζ n) < R := by
      rw [mul_comm]
      exact (lt_div_iff₀ hsn).1 (mem_ball.1 hw)
    have h5 : infDist (ζ n) (droplet Q)ᶜ ≤ infDist w (droplet Q)ᶜ + dist (ζ n) w :=
      infDist_le_infDist_add_dist
    rw [dist_comm] at h5
    have h7 := mul_le_mul_of_nonneg_left h5 hsn.le
    rw [mul_add] at h7
    have hM := le_max_left M 0
    have hM0 := le_max_right M 0
    have hR := le_max_left R 0
    refine ⟨by_contra fun hwS ↦ ?_, by linarith⟩
    have h6 : infDist (ζ n) (droplet Q)ᶜ ≤ dist (ζ n) w := infDist_le_dist_of_mem hwS
    rw [dist_comm] at h6
    have h8 := mul_le_mul_of_nonneg_left h6 hsn.le
    linarith
  have hI := isInterpolating_filter hQ hF hρ hc h
  have h' := hQ.lemma2_4_ii_strong (zero_lt_one.trans hρ) (coe_filter_subset hsub) hI hζ hd
  rwa [upperDensity_filter_eq hball] at h'
  

end IsAdmissible

end WeightedFekete

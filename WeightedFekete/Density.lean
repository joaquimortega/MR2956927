/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Landau

/-!
# Beurling–Landau densities of `M`-families and of interpolating families

Section 5: the two parts of Lemma 2.4, and elementary facts on the densities and the limits in `n`
and `R` that are used with them.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace WeightedFekete

variable {Q : ℂ → WithTop ℝ} {Z : ℕ → Finset ℂ} {ζ : ℕ → ℂ}

/-- The density quotient is the quotient of the corresponding real numbers. -/
private theorem densityQuotient_eq {R : ℝ} {n : ℕ} (hR : 0 < R) (hl : 0 < lap Q (ζ n)) :
    densityQuotient Q Z ζ R n = ENNReal.ofReal
      (((Z n : Set ℂ) ∩ ball (ζ n) (R / √n)).ncard / (R ^ 2 * lap Q (ζ n))) := by
  rw [densityQuotient, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ← ((Z n).finite_toSet.inter_of_left _).cast_ncard_eq, ENat.toENNReal_coe]

/-- An error `o(R²)`, divided by `c₀ R²`, tends to `0`. -/
private theorem tendsto_abs_div_sq {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    (c₀ : ℝ) : Tendsto (fun R ↦ |E R| / (c₀ * R ^ 2)) atTop (𝓝 0) := by
  have h := hE.abs.div_const c₀
  rw [abs_zero, zero_div] at h
  refine h.congr fun R ↦ ?_
  rw [abs_div, abs_of_nonneg (sq_nonneg R), div_div, mul_comm]

/-- A linear function of `R` is `o(R²)`. -/
theorem tendsto_linear_div_sq (a b : ℝ) :
    Tendsto (fun R : ℝ ↦ (a * R + b) / R ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.const_mul a).add
    ((tendsto_inv_atTop_zero.pow 2).const_mul (b : ℝ))
  rw [mul_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with R hR
  field_simp

/-- An error `o(R²)` stays `o(R²)` after a shift of the radius. -/
private theorem tendsto_shift_div_sq {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    (s : ℝ) : Tendsto (fun R ↦ E (R + s) / R ^ 2) atTop (𝓝 0) := by
  have h1 := hE.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  have h2 : Tendsto (fun R : ℝ ↦ 1 + (2 * s * R + s ^ 2) / R ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_linear_div_sq (2 * s) (s ^ 2)).const_add 1
  have h := h1.mul h2
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-s)] with R hR hRs
  have : R + s ≠ 0 := by linarith
  simp only [Function.comp_apply, id_eq]
  field_simp
  ring

/-- `εₙ → 0`. -/
private theorem tendsto_errorScale : Tendsto errorScale atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, errorScale, Real.sqrt_eq_rpow]
  norm_cast

/-- Points at distance `3 δₙ` from the complement of the droplet belong to `Sₙ`. -/
private theorem mem_innerDroplet_of_le {n : ℕ} {z : ℂ} (hz : z ∈ droplet Q)
    (hd : 3 * logScale n ≤ infDist z (droplet Q)ᶜ) : z ∈ innerDroplet Q n := by
  have : 0 ≤ logScale n := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨hz, by linarith⟩

/-- The levels `n ρ` are positive for large `n`. -/
theorem eventually_pos_natCast_mul {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * ρ :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const hρ).eventually_gt_atTop 0

/-- `D⁻ ≤ D⁺`. -/
theorem lowerDensity_le_upperDensity (Q : ℂ → WithTop ℝ) (Z : ℕ → Finset ℂ) (ζ : ℕ → ℂ) :
    lowerDensity Q Z ζ ≤ upperDensity Q Z ζ :=
  (liminf_le_liminf (Eventually.of_forall fun _ ↦ liminf_le_limsup)).trans liminf_le_limsup

/-- If `ρ α` is a lower bound of the lower density for all `ρ < 1`, and an upper bound of the upper
density for all `ρ > 1`, then both densities are `α`. -/
theorem densities_eq_of_forall {α : ℝ}
    (hlow : ∀ ρ, 0 < ρ → ρ < 1 → ENNReal.ofReal (ρ * α) ≤ lowerDensity Q Z ζ)
    (hup : ∀ ρ, 1 < ρ → upperDensity Q Z ζ ≤ ENNReal.ofReal (ρ * α)) :
    lowerDensity Q Z ζ = ENNReal.ofReal α ∧ upperDensity Q Z ζ = ENNReal.ofReal α := by
  have ht : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ * α)) (𝓝 1) (𝓝 (ENNReal.ofReal α)) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const α)
    rwa [one_mul] at h
  have h1 : ENNReal.ofReal α ≤ lowerDensity Q Z ζ := by
    refine le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ using hlow ρ hρ.1 hρ.2
  have h2 : upperDensity Q Z ζ ≤ ENNReal.ofReal α := by
    refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
    exact eventually_mem_nhdsWithin.mono hup
  have h3 := lowerDensity_le_upperDensity Q Z ζ
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩

/-- A lower bound of the counting function gives a lower bound of the density. -/
theorem le_lowerDensity {a : ℝ} {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ᶠ n in atTop, c₀ ≤ lap Q (ζ n))
    (h : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop, a * (R ^ 2 * lap Q (ζ n)) - E R ≤
      ((Z n : Set ℂ) ∩ ball (ζ n) (R / √n)).ncard) :
    ENNReal.ofReal a ≤ lowerDensity Q Z ζ := by
  have hlim : Tendsto (fun R ↦ ENNReal.ofReal (a - |E R| / (c₀ * R ^ 2))) atTop
      (𝓝 (ENNReal.ofReal a)) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_abs_div_sq hE c₀).const_sub a)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h, eventually_gt_atTop 0] with R hR hR0
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hR, hc] with n hn hcn
  have hl : 0 < lap Q (ζ n) := hc₀.trans_le hcn
  rw [densityQuotient_eq hR0 hl]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : E R / (R ^ 2 * lap Q (ζ n)) ≤ |E R| / (c₀ * R ^ 2) := by
    rw [mul_comm c₀]
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity) (by gcongr)
  have h2 : a - E R / (R ^ 2 * lap Q (ζ n)) =
      (a * (R ^ 2 * lap Q (ζ n)) - E R) / (R ^ 2 * lap Q (ζ n)) := by
    have : R ^ 2 * lap Q (ζ n) ≠ 0 := by positivity
    rw [sub_div, mul_div_cancel_right₀ _ this]
  have h3 := div_le_div_of_nonneg_right hn (by positivity : 0 ≤ R ^ 2 * lap Q (ζ n))
  linarith

/-- An upper bound of the counting function gives an upper bound of the density. -/
theorem upperDensity_le {a : ℝ} {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ᶠ n in atTop, c₀ ≤ lap Q (ζ n))
    (h : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      (((Z n : Set ℂ) ∩ ball (ζ n) (R / √n)).ncard : ℝ) ≤ a * (R ^ 2 * lap Q (ζ n)) + E R) :
    upperDensity Q Z ζ ≤ ENNReal.ofReal a := by
  have hlim : Tendsto (fun R ↦ ENNReal.ofReal (a + |E R| / (c₀ * R ^ 2))) atTop
      (𝓝 (ENNReal.ofReal a)) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_abs_div_sq hE c₀).const_add a)
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_gt_atTop 0] with R hR hR0
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hR, hc] with n hn hcn
  have hl : 0 < lap Q (ζ n) := hc₀.trans_le hcn
  rw [densityQuotient_eq hR0 hl]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : E R / (R ^ 2 * lap Q (ζ n)) ≤ |E R| / (c₀ * R ^ 2) := by
    rw [mul_comm c₀]
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity) (by gcongr)
  have h2 : a + E R / (R ^ 2 * lap Q (ζ n)) =
      (a * (R ^ 2 * lap Q (ζ n)) + E R) / (R ^ 2 * lap Q (ζ n)) := by
    have : R ^ 2 * lap Q (ζ n) ≠ 0 := by positivity
    rw [add_div, mul_div_cancel_right₀ _ this]
  have h3 := div_le_div_of_nonneg_right hn (by positivity : 0 ≤ R ^ 2 * lap Q (ζ n))
  linarith

/-- Section 5.1: the trace estimates and Lemma 4.1 or 4.3 give a lower bound of the density. -/
theorem le_lowerDensity_of_trace {t : ℕ → ℝ} (hQ : IsAdmissible Q) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hZ : IsUniformlySeparated Z) (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q) {a s γ : ℝ} (hγ : γ < 1)
    (hcount : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop, eigenCount Q (t n) (ball (ζ n) (R / √n)) γ ≤
      ((Z n : Set ℂ) ∩ ball (ζ n) ((R + s) / √n)).ncard)
    {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    (htr : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      a * (R ^ 2 * lap Q (ζ n)) - E R ≤ concTrace Q (t n) (ball (ζ n) (R / √n)) ∧
      concTrace Q (t n) (ball (ζ n) (R / √n)) - concTraceSq Q (t n) (ball (ζ n) (R / √n)) ≤ E R) :
    ENNReal.ofReal a ≤ lowerDensity Q Z ζ := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, -, -, hb, -⟩ := hQ.exists_local_bounds
  obtain ⟨C, hC⟩ := hZ.exists_ncard_shell_le s
  have hg : 0 < 1 - γ := by linarith
  refine le_lowerDensity (E := fun R ↦ E R + 1 / (1 - γ) * E R + C * R) ?_ hc₀ ?_ ?_
  · have h := (hE.add (hE.const_mul (1 / (1 - γ)))).add (tendsto_linear_div_sq C 0)
    rw [mul_zero, add_zero, add_zero] at h
    refine h.congr fun R ↦ ?_
    ring
  · filter_upwards [hζ] with n hn
    exact (hb _ (self_subset_thickening (by positivity) _ hn)).2.2.1
  · filter_upwards [hcount, htr, eventually_ge_atTop 1] with R h1 h2 hR
    filter_upwards [h1, h2, ht, eventually_ge_atTop 1] with n hc h3 htn hn
    have h4 := (hQ.isL2Space_weightedPoly htn).le_card_eigenvalue (ball (ζ n) (R / √n)) hγ
    have h5 : Nat.card {i // γ < concentrationEigenvalue areaMeasure (weightedPoly Q (t n))
        (ball (ζ n) (R / √n)) i} ≤ eigenCount Q (t n) (ball (ζ n) (R / √n)) γ :=
      Nat.card_le_card_of_injective (Subtype.map id fun _ h ↦ le_of_lt h)
        (Subtype.map_injective _ Function.injective_id)
    have h6 := (Nat.cast_le (α := ℝ)).2 (h5.trans hc)
    have h7 := mul_le_mul_of_nonneg_left h3.2 (one_div_nonneg.2 hg.le)
    have h8 := hC R hR n hn (ζ n)
    have h9 := h3.1
    simp only [concTrace, concTraceSq] at h7 h9
    linarith

/-- Section 5.2: the trace estimates and Lemma 4.4 give an upper bound of the density. -/
theorem upperDensity_le_of_trace {t : ℕ → ℝ} (hQ : IsAdmissible Q) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q) {a s δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ((Z n : Set ℂ) ∩ ball (ζ n) ((R - s) / √n)).ncard ≤
        eigenCount Q (t n) (ball (ζ n) (R / √n)) δ)
    {E : ℝ → ℝ} (hE : Tendsto (fun R ↦ E R / R ^ 2) atTop (𝓝 0))
    (htr : ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      concTrace Q (t n) (ball (ζ n) (R / √n)) ≤ a * (R ^ 2 * lap Q (ζ n)) + E R ∧
      concTrace Q (t n) (ball (ζ n) (R / √n)) - concTraceSq Q (t n) (ball (ζ n) (R / √n)) ≤ E R) :
    upperDensity Q Z ζ ≤ ENNReal.ofReal a := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, -, -, hb, -⟩ := hQ.exists_local_bounds
  refine upperDensity_le (E := fun R ↦
    E (R + s) + 1 / δ * E (R + s) + |a| * K * |2 * s * R + s ^ 2|) ?_ hc₀ ?_ ?_
  · have h1 := tendsto_shift_div_sq hE s
    have h2 := (tendsto_linear_div_sq (2 * s) (s ^ 2)).abs.const_mul (|a| * K)
    have h := (h1.add (h1.const_mul (1 / δ))).add h2
    rw [abs_zero, mul_zero, mul_zero, add_zero, add_zero] at h
    refine h.congr fun R ↦ ?_
    rw [abs_div, abs_of_nonneg (sq_nonneg R)]
    ring
  · filter_upwards [hζ] with n hn
    exact (hb _ (self_subset_thickening (by positivity) _ hn)).2.2.1
  · have hshift := tendsto_atTop_add_const_right atTop s tendsto_id
    filter_upwards [hshift.eventually hcount, hshift.eventually htr] with R h1 h2
    filter_upwards [h1, h2, ht, hζ] with n hc h3 htn hn
    simp only [id_eq, add_sub_cancel_right] at hc h3
    have h4 := (hQ.isL2Space_weightedPoly htn).card_eigenvalue_le (ball (ζ n) ((R + s) / √n)) hδ
    have h6 := (Nat.cast_le (α := ℝ)).2 hc
    have h7 := mul_le_mul_of_nonneg_left h3.2 (one_div_nonneg.2 hδ.le)
    have h9 := h3.1
    simp only [eigenCount] at h6
    simp only [concTrace, concTraceSq] at h7 h9
    have hl := hb _ (self_subset_thickening (by positivity : 0 < 4 * r₀) _ hn)
    have hl0 : 0 ≤ lap Q (ζ n) := hc₀.le.trans hl.2.2.1
    have h10 : a * ((2 * s * R + s ^ 2) * lap Q (ζ n)) ≤ |a| * K * |2 * s * R + s ^ 2| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hl0, mul_comm |2 * s * R + s ^ 2|, ← mul_assoc]
      gcongr
      exact hl.2.2.2
    linarith

namespace IsAdmissible

variable {ρ : ℝ}

/-- **Lemma 2.4 (i)**. -/
theorem lemma2_4_i (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZ : IsInnerMFamily Q ρ Z)
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : ∀ᶠ n in atTop, 3 * logScale n ≤ infDist (ζ n) (droplet Q)ᶜ) :
    ENNReal.ofReal ρ ≤ lowerDensity Q Z ζ := by
  obtain ⟨s, -, γ, hγ, h43⟩ := hQ.lemma4_3 hρ hZ
  obtain ⟨C, h73⟩ := hQ.lemma7_3 hρ
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, -, -, hb, -⟩ := hQ.exists_local_bounds
  refine le_lowerDensity_of_trace (t := fun n ↦ n * ρ) (s := s) (E := fun R ↦ |C| * R + 1)
    hQ (eventually_pos_natCast_mul hρ) hZ.2.1 hζ hγ ?_ (tendsto_linear_div_sq _ _) ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    filter_upwards [h43 R hR, hζ, hd] with n hn hz hdz
    exact hn _ hz hdz
  · filter_upwards [eventually_ge_atTop 1] with R hR
    obtain ⟨C₁, h71⟩ := hQ.lemma7_1 hρ (zero_lt_one.trans_le hR)
    have h1 : ∀ᶠ n in atTop, C₁ * errorScale n < 1 :=
      (tendsto_errorScale.const_mul C₁).eventually_lt_const (by simp)
    have h3 : ∀ᶠ n in atTop, |C| * (R ^ 2 * ρ * K + R ^ 4) * errorScale n < 1 :=
      (tendsto_errorScale.const_mul _).eventually_lt_const (by simp)
    filter_upwards [h71, h73 R hR, h1, h3, hζ, hd] with n h71 h73 h1 h3 hz hdz
    have hzi := mem_innerDroplet_of_le hz hdz
    have hl := hb _ (self_subset_thickening (by positivity : 0 < 4 * r₀) _ hz)
    have hl0 : 0 ≤ lap Q (ζ n) := hc₀.le.trans hl.2.2.1
    have he : 0 ≤ errorScale n := by
      have : Even 6 := by decide
      exact div_nonneg (this.pow_nonneg _) (Real.sqrt_nonneg _)
    have h4 := (abs_le.1 (h71 _ hzi)).1
    have h5 : C * (R ^ 2 * ρ * lap Q (ζ n) + R ^ 4) * errorScale n ≤
        |C| * (R ^ 2 * ρ * K + R ^ 4) * errorScale n := by
      gcongr
      exacts [le_abs_self C, hl.2.2.2]
    have h6 : C * R ≤ |C| * R := by gcongr; exact le_abs_self C
    have h7 := h73 _ hzi
    have h8 : 0 ≤ |C| * R := by positivity
    constructor <;> linarith

/-- **Lemma 2.4 (ii)**. -/
theorem lemma2_4_ii (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q)
    (hZ : IsInterpolating Q ρ Z) (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : ∀ᶠ n in atTop, 3 * logScale n ≤ infDist (ζ n) (droplet Q)ᶜ) :
    upperDensity Q Z ζ ≤ ENNReal.ofReal ρ := by
  obtain ⟨s, -, δ, hδ, h44⟩ := hQ.lemma4_4 hρ hZS hZ
  obtain ⟨C, h73⟩ := hQ.lemma7_3 hρ
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, -, -, hb, -⟩ := hQ.exists_local_bounds
  refine upperDensity_le_of_trace (t := fun n ↦ n * ρ) (s := s) (E := fun R ↦ |C| * R + 1)
    hQ (eventually_pos_natCast_mul hρ) hζ hδ ?_ (tendsto_linear_div_sq _ _) ?_
  · refine Eventually.of_forall fun R ↦ ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact h44 n hn _ R
  · filter_upwards [eventually_ge_atTop 1] with R hR
    obtain ⟨C₁, h71⟩ := hQ.lemma7_1 hρ (zero_lt_one.trans_le hR)
    have h1 : ∀ᶠ n in atTop, C₁ * errorScale n < 1 :=
      (tendsto_errorScale.const_mul C₁).eventually_lt_const (by simp)
    have h3 : ∀ᶠ n in atTop, |C| * (R ^ 2 * ρ * K + R ^ 4) * errorScale n < 1 :=
      (tendsto_errorScale.const_mul _).eventually_lt_const (by simp)
    filter_upwards [h71, h73 R hR, h1, h3, hζ, hd] with n h71 h73 h1 h3 hz hdz
    have hzi := mem_innerDroplet_of_le hz hdz
    have hl := hb _ (self_subset_thickening (by positivity : 0 < 4 * r₀) _ hz)
    have hl0 : 0 ≤ lap Q (ζ n) := hc₀.le.trans hl.2.2.1
    have he : 0 ≤ errorScale n := by
      have : Even 6 := by decide
      exact div_nonneg (this.pow_nonneg _) (Real.sqrt_nonneg _)
    have h4 := (abs_le.1 (h71 _ hzi)).2
    have h5 : C * (R ^ 2 * ρ * lap Q (ζ n) + R ^ 4) * errorScale n ≤
        |C| * (R ^ 2 * ρ * K + R ^ 4) * errorScale n := by
      gcongr
      exacts [le_abs_self C, hl.2.2.2]
    have h6 : C * R ≤ |C| * R := by gcongr; exact le_abs_self C
    have h7 := h73 _ hzi
    have h8 : 0 ≤ |C| * R := by positivity
    constructor <;> linarith

/-- Lemma 2.4 (i) when only `√n dist(zₙ, ℂ ∖ S) → ∞`. -/
theorem lemma2_4_i_strong (hQ : IsAdmissible Q) (hρ : 0 < ρ)
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (hs : IsUniformlySeparated Z) {C M : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z in {z ∈ droplet Q | M ≤ √n * infDist z (droplet Q)ᶜ}, ‖f z‖ ^ 2 ∂areaMeasure ≤
        C * (1 / (n * ρ)) * ∑ z ∈ Z n, ‖f z‖ ^ 2)
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) :
    ENNReal.ofReal ρ ≤ lowerDensity Q Z ζ := by
  obtain ⟨s', -, γ, hγ, h43⟩ := hQ.lemma4_3_strong hρ hZS hs hC
  obtain ⟨C₁, htr⟩ := hQ.exists_trace_estimates hρ
  refine le_lowerDensity_of_trace (t := fun n ↦ n * ρ) (s := s') (E := fun R ↦ |C₁| * R + 1)
    hQ (eventually_pos_natCast_mul hρ) hs hζ hγ ?_ (tendsto_linear_div_sq _ _) ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    obtain ⟨M', h⟩ := h43 R hR
    filter_upwards [h, hζ, hd.eventually_ge_atTop M'] with n hn hz hdz
    exact hn _ hz hdz
  · filter_upwards [eventually_ge_atTop 1] with R hR
    obtain ⟨M', h⟩ := htr R hR 1 one_pos
    filter_upwards [h, hζ, hd.eventually_ge_atTop M'] with n hn hz hdz
    obtain ⟨h1, h2⟩ := hn _ hz hdz
    have h4 := (abs_le.1 h1).1
    have h6 : C₁ * R ≤ |C₁| * R := by gcongr; exact le_abs_self C₁
    have h8 : 0 ≤ |C₁| * R := by positivity
    constructor <;> linarith

/-- Lemma 2.4 (ii) when only `√n dist(zₙ, ℂ ∖ S) → ∞`. -/
theorem lemma2_4_ii_strong (hQ : IsAdmissible Q) (hρ : 0 < ρ)
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (hZ : IsInterpolating Q ρ Z)
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) :
    upperDensity Q Z ζ ≤ ENNReal.ofReal ρ := by
  obtain ⟨s, -, δ, hδ, h44⟩ := hQ.lemma4_4 hρ hZS hZ
  obtain ⟨C₁, htr⟩ := hQ.exists_trace_estimates hρ
  refine upperDensity_le_of_trace (t := fun n ↦ n * ρ) (s := s) (E := fun R ↦ |C₁| * R + 1)
    hQ (eventually_pos_natCast_mul hρ) hζ hδ ?_ (tendsto_linear_div_sq _ _) ?_
  · refine Eventually.of_forall fun R ↦ ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact h44 n hn _ R
  · filter_upwards [eventually_ge_atTop 1] with R hR
    obtain ⟨M', h⟩ := htr R hR 1 one_pos
    filter_upwards [h, hζ, hd.eventually_ge_atTop M'] with n hn hz hdz
    obtain ⟨h1, h2⟩ := hn _ hz hdz
    have h4 := (abs_le.1 h1).2
    have h6 : C₁ * R ≤ |C₁| * R := by gcongr; exact le_abs_self C₁
    have h8 : 0 ≤ |C₁| * R := by positivity
    constructor <;> linarith

end IsAdmissible

end WeightedFekete

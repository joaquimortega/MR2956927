/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Asymptotics
import AnalysisToolkit.Complex.Polar

/-!
# Trace estimates for the concentration operator in the bulk

Lemmas 7.1, 7.2 and 7.3. The traces are written as sums of eigenvalues.

Following the paper, `concTrace = ∫_Ω 𝐊(z, z)` and `concTraceSq = ∬_{Ω×Ω} |𝐊|²`, and the kernel is
compared with the Gaussian `a e^{-a |z-w|²/2}`, where `a = t ΔQ(z₀)` and `z₀` is the centre of the
disc `Ω`. In the bulk this comparison follows from Lemma 7.4; near the boundary of the droplet it
is `exists_asymptotics`.

## Implementation notes

* Both asymptotics are brought to the same form, with the constant density `a` of the centre
  (`bulk_approx`), so that the Gaussian computation (`trace_bounds`) is done only once.
* For a fixed `R` the errors in Lemmas 7.2 and 7.3 tend to `0`, so they are eventually `≤ R`
  and are absorbed in the term `C * R`; the terms with `errorScale n` of the statements are
  then only used to have the right sign.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ComplexConjugate Topology

namespace WeightedFekete

/-- The trace of the concentration operator `𝐊ₜ^Ω`. -/
noncomputable def concTrace (Q : ℂ → WithTop ℝ) (t : ℝ) (Ω : Set ℂ) : ℝ :=
  ∑ i, concentrationEigenvalue areaMeasure (weightedPoly Q t) Ω i

/-- The trace of `𝐊ₜ^Ω ∘ 𝐊ₜ^Ω`. -/
noncomputable def concTraceSq (Q : ℂ → WithTop ℝ) (t : ℝ) (Ω : Set ℂ) : ℝ :=
  ∑ i, concentrationEigenvalue areaMeasure (weightedPoly Q t) Ω i ^ 2

variable {Q : ℂ → WithTop ℝ}

/-- `εₙ = log⁶ n / √n`. -/
noncomputable def errorScale (n : ℕ) : ℝ := Real.log n ^ 6 / √n

/-- `εₙ → 0`. -/
private lemma tendsto_errorScale : Tendsto errorScale atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ Real.log x ^ 6 / √x) atTop (𝓝 0) := by
    have h' := (isLittleO_log_rpow_rpow_atTop (6 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h'.congr' (.of_forall fun x ↦ ?_)
    simp only [Real.sqrt_eq_rpow, Real.rpow_ofNat]
  exact h.comp tendsto_natCast_atTop_atTop

private lemma errorScale_nonneg (n : ℕ) : 0 ≤ errorScale n := by
  unfold errorScale
  positivity

/-- The integral of a radial function on a disc, for the normalized area measure. -/
private lemma setIntegral_ball_radial {g : ℝ → ℝ} (hg : Continuous g) (x : ℂ) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫ y in ball x r, g ‖y - x‖ ∂areaMeasure = ∫ s in (0 : ℝ)..r, 2 * s * g s := by
  have hint : IntegrableOn (fun y ↦ g ‖y - x‖) (ball x r) :=
    ((hg.comp (continuous_id.sub continuous_const).norm).continuousOn.integrableOn_compact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  rw [areaMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le),
    AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage x hr hint, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr] at hs
  have h : Real.circleAverage (fun y ↦ g ‖y - x‖) x s = g s :=
    Real.circleAverage_const_on_circle fun y hy ↦ by
      rw [mem_sphere_iff_norm, abs_of_nonneg hs.1] at hy
      rw [hy]
  rw [h, smul_eq_mul]
  field_simp

private lemma integrableOn_ball_areaMeasure {f : ℂ → ℝ} (hf : Continuous f) (x : ℂ) (r : ℝ) :
    IntegrableOn f (ball x r) areaMeasure := by
  have : IntegrableOn f (ball x r) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  rw [IntegrableOn, areaMeasure, Measure.restrict_smul]
  exact this.integrable.smul_measure ENNReal.ofReal_ne_top

private lemma areaMeasure_real_ball (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    areaMeasure.real (ball x r) = r ^ 2 := by
  rw [areaMeasure, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le), measureReal_def, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal,
    NNReal.coe_real_pi]
  field_simp

/-- The integral of the square of the Gaussian on a disc around its centre. -/
private lemma setIntegral_ball_gaussian (a : ℝ) (x : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    ∫ y in ball x d, a ^ 2 * Real.exp (-(a * ‖y - x‖ ^ 2)) ∂areaMeasure =
      a * (1 - Real.exp (-(a * d ^ 2))) := by
  rw [setIntegral_ball_radial (g := fun s ↦ a ^ 2 * Real.exp (-(a * s ^ 2))) (by fun_prop) x hd]
  have h (s : ℝ) : HasDerivAt (fun s ↦ -(a * Real.exp (-(a * s ^ 2))))
      (2 * s * (a ^ 2 * Real.exp (-(a * s ^ 2)))) s := by
    refine ((((hasDerivAt_pow 2 s).const_mul a).neg.exp).const_mul a).neg.congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- The loss at the boundary of a disc. -/
private lemma setIntegral_ball_loss_le {a : ℝ} (ha : 0 < a) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in ball z r, Real.exp (-(a * (r - ‖x - z‖) ^ 2)) ∂areaMeasure ≤ r * √(Real.pi / a) := by
  rw [setIntegral_ball_radial (g := fun s ↦ Real.exp (-(a * (r - s) ^ 2))) (by fun_prop) z hr]
  have h1 : ∫ s in (0 : ℝ)..r, Real.exp (-(a * (r - s) ^ 2)) ≤ √(Real.pi / a) / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (-(a * u ^ 2))), sub_self,
      sub_zero, intervalIntegral.integral_of_le hr, ← integral_gaussian_Ioi a]
    simp_rw [neg_mul]
    exact setIntegral_mono_set (by simpa [neg_mul] using
        (integrable_exp_neg_mul_sq ha).integrableOn (s := Ioi 0))
      (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ hu ↦ hu.1)
  calc ∫ s in (0 : ℝ)..r, 2 * s * Real.exp (-(a * (r - s) ^ 2))
      ≤ ∫ s in (0 : ℝ)..r, 2 * r * Real.exp (-(a * (r - s) ^ 2)) := by
        refine intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop)
          _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
        gcongr
        exact hs.2
    _ = 2 * r * ∫ s in (0 : ℝ)..r, Real.exp (-(a * (r - s) ^ 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ 2 * r * (√(Real.pi / a) / 2) := by gcongr
    _ = r * √(Real.pi / a) := by ring

/-- The function `x ↦ ∫_Ω |𝐊(x, y)|²` is integrable on `Ω`. -/
private lemma integrable_setIntegral_norm_kernel_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {H : Submodule ℂ (X → ℂ)} (hH : IsL2Space μ H) (Ω : Set X) :
    Integrable (fun x ↦ ∫ y in Ω, ‖kernel μ H x y‖ ^ 2 ∂μ) (μ.restrict Ω) := by
  obtain ⟨b, hb⟩ := hH.exists_isONB
  set ν := μ.restrict Ω
  have hm (j) : MemLp (b j : X → ℂ) 2 ν := (hH.memLp _ (b j).property).restrict Ω
  set S : X → ℝ := fun x ↦ ∑ j, ‖(b j : X → ℂ) x‖ ^ 2
  have hS : Integrable S ν :=
    integrable_finsetSum _ fun j _ ↦ (hm j).integrable_norm_pow two_ne_zero
  have hprod : Integrable (fun p : X × X ↦ ‖kernel μ H p.1 p.2‖ ^ 2) (ν.prod ν) := by
    refine (hS.mul_prod hS).mono' ?_ (.of_forall fun p ↦ ?_)
    · simp_rw [hH.kernel_eq_sum hb]
      refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_).norm.pow 2
      exact (hm j).aestronglyMeasurable.comp_fst.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (hm j).aestronglyMeasurable.comp_snd)
    · rw [Real.norm_of_nonneg (sq_nonneg _), hH.kernel_eq_sum hb]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simp only [norm_mul, RCLike.norm_conj]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  exact hprod.integral_prod_left

private lemma sq_sub_le_sq {g k a σ : ℝ} (hg : 0 ≤ g) (hga : g ≤ a) (hσ : 0 ≤ σ)
    (h : g - σ ≤ k) : g ^ 2 - 2 * a * σ ≤ k ^ 2 := by
  have h1 : g * σ ≤ a * σ := mul_le_mul_of_nonneg_right hga hσ
  rcases le_total σ g with h2 | h2
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 h2) h 2]
  · nlinarith [sq_nonneg k, mul_le_mul_of_nonneg_left h2 hg]

/-- The Gaussian computation common to all the trace estimates: the traces on a disc of a kernel
which is uniformly close to `a e^{-a |x-y|²/2}`. -/
private lemma trace_bounds {Q : ℂ → WithTop ℝ} {t : ℝ}
    (hH : IsL2Space areaMeasure (weightedPoly Q t)) {z : ℂ} {r a σ : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hσ : 0 ≤ σ) (h : ∀ x ∈ ball z r, ∀ y ∈ ball z r,
      |‖corrKernel Q t x y‖ - a * Real.exp (-(a * dist x y ^ 2 / 2))| ≤ σ) :
    |concTrace Q t (ball z r) - r ^ 2 * a| ≤ r ^ 2 * σ ∧
      r ^ 2 * a - r * √(Real.pi * a) - 2 * a * σ * r ^ 4 ≤ concTraceSq Q t (ball z r) := by
  have : SFinite areaMeasure := by unfold areaMeasure; infer_instance
  have hlt : areaMeasure (ball z r) < ⊤ := by
    rw [areaMeasure, smul_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hfin : IsFiniteMeasure (areaMeasure.restrict (ball z r)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hD := areaMeasure_real_ball z hr.le
  constructor
  · have hd : ∀ x ∈ ball z r, |‖corrKernel Q t x x‖ - a| ≤ σ := fun x hx ↦ by
      simpa using h x hx x hx
    have hint : IntegrableOn (fun x ↦ ‖corrKernel Q t x x‖) (ball z r) areaMeasure := by
      obtain ⟨b, hb⟩ := hH.exists_isONB
      have hsum : IntegrableOn (fun x ↦ ∑ j, (b j : ℂ → ℂ) x *
          conj ((b j : ℂ → ℂ) x)) (ball z r) areaMeasure :=
        integrable_finsetSum _ fun j _ ↦ ((hH.memLp _ (b j).property).restrict _).integrable_mul
          ((hH.memLp _ (b j).property).restrict _).star
      refine hsum.norm.congr (.of_forall fun x ↦ ?_)
      simp only [corrKernel, hH.kernel_eq_sum hb]
    rw [concTrace, hH.sum_concentrationEigenvalue]
    have e : ∫ x in ball z r, ‖kernel areaMeasure (weightedPoly Q t) x x‖ ∂areaMeasure -
        r ^ 2 * a = ∫ x in ball z r, (‖corrKernel Q t x x‖ - a) ∂areaMeasure := by
      rw [integral_sub hint (integrable_const _), setIntegral_const, smul_eq_mul, hD]
      rfl
    rw [e, ← Real.norm_eq_abs, mul_comm (r ^ 2), ← hD]
    exact norm_setIntegral_le_of_norm_le_const hlt hd
  · have hinner : ∀ x ∈ ball z r, a - a * Real.exp (-(a * (r - ‖x - z‖) ^ 2)) -
        2 * a * σ * r ^ 2 ≤ ∫ y in ball z r, ‖corrKernel Q t x y‖ ^ 2 ∂areaMeasure := by
      intro x hx
      have hx' : ‖x - z‖ < r := mem_ball_iff_norm.1 hx
      set d := r - ‖x - z‖ with hd_def
      have hd : 0 ≤ d := by linarith
      have hsub : ball x d ⊆ ball z r :=
        ball_subset_ball' (by rw [dist_eq_norm, hd_def]; linarith)
      have hint : IntegrableOn (fun y ↦ ‖corrKernel Q t x y‖ ^ 2) (ball z r) areaMeasure := by
        refine (((hH.memLp _ (hH.kernel_mem x)).integrable_norm_pow two_ne_zero).congr
          (.of_forall fun y ↦ ?_)).restrict
        simp only [corrKernel]
        rw [← hH.conj_kernel y x, RCLike.norm_conj]
      set g : ℂ → ℝ := fun y ↦ a ^ 2 * Real.exp (-(a * ‖y - x‖ ^ 2))
      have hg : Continuous g := by fun_prop
      have hle : ∀ y ∈ ball z r, g y - 2 * a * σ ≤ ‖corrKernel Q t x y‖ ^ 2 := fun y hy ↦ by
        have e : g y = (a * Real.exp (-(a * dist x y ^ 2 / 2))) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul, dist_comm, dist_eq_norm]
          exact congrArg (fun u ↦ a ^ 2 * Real.exp u) (by push_cast; ring)
        rw [e]
        refine sq_sub_le_sq (by positivity) ?_ hσ ?_
        · exact mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.2
            (by have := mul_nonneg ha.le (sq_nonneg (dist x y)); linarith))
        · linarith [(abs_le.1 (h x hx y hy)).1]
      have h1 : ∫ y in ball z r, (g y - 2 * a * σ) ∂areaMeasure ≤
          ∫ y in ball z r, ‖corrKernel Q t x y‖ ^ 2 ∂areaMeasure :=
        setIntegral_mono_on ((integrableOn_ball_areaMeasure hg z r).sub (integrable_const _))
          hint measurableSet_ball hle
      rw [integral_sub (integrableOn_ball_areaMeasure hg z r) (integrable_const _),
        setIntegral_const, smul_eq_mul, hD] at h1
      have h2 : ∫ y in ball x d, g y ∂areaMeasure ≤ ∫ y in ball z r, g y ∂areaMeasure :=
        setIntegral_mono_set (integrableOn_ball_areaMeasure hg z r)
          (.of_forall fun y ↦ by positivity) (.of_forall hsub)
      rw [setIntegral_ball_gaussian a x hd] at h2
      linarith
    have hloss : Continuous fun x : ℂ ↦ Real.exp (-(a * (r - ‖x - z‖) ^ 2)) := by fun_prop
    have hlossint := (integrableOn_ball_areaMeasure hloss z r).const_mul a
    have h1 : ∫ x in ball z r, (a - a * Real.exp (-(a * (r - ‖x - z‖) ^ 2)) -
          2 * a * σ * r ^ 2) ∂areaMeasure ≤
        ∫ x in ball z r, ∫ y in ball z r, ‖corrKernel Q t x y‖ ^ 2 ∂areaMeasure ∂areaMeasure :=
      setIntegral_mono_on (((integrable_const _).sub hlossint).sub (integrable_const _))
        (integrable_setIntegral_norm_kernel_sq hH _) measurableSet_ball hinner
    have hsub : Integrable (fun x ↦ a - a * Real.exp (-(a * (r - ‖x - z‖) ^ 2)))
        (areaMeasure.restrict (ball z r)) := (integrable_const _).sub hlossint
    rw [integral_sub hsub (integrable_const _), integral_sub (integrable_const _) hlossint,
      setIntegral_const, setIntegral_const, integral_const_mul, hD, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (setIntegral_ball_loss_le ha z hr.le) ha.le
    have h3 : a * (r * √(Real.pi / a)) = r * √(Real.pi * a) := by
      have : a * √(Real.pi / a) = √(Real.pi * a) := by
        conv_lhs => arg 1; rw [← Real.sqrt_sq ha.le]
        rw [← Real.sqrt_mul (sq_nonneg a)]
        congr 1
        field_simp
      rw [← this]
      ring
    rw [concTraceSq, hH.sum_concentrationEigenvalue_sq]
    change _ ≤ ∫ x in ball z r, ∫ y in ball z r, ‖corrKernel Q t x y‖ ^ 2 ∂areaMeasure ∂areaMeasure
    linarith

/-- The trace estimates for a disc of radius `R / √n`, if the kernel is close to the Gaussian up
to the error `ρ n ε`. -/
private lemma disc_estimates {Q : ℂ → WithTop ℝ} {ρ R ε K lam : ℝ} {n : ℕ} {z : ℂ}
    (hH : IsL2Space areaMeasure (weightedPoly Q (n * ρ))) (hρ : 0 < ρ) (hR : 0 < R)
    (hn : 0 < n) (hε : 0 ≤ ε) (hlam : lap Q z = lam) (h0 : 0 < lam) (hK : lam ≤ K)
    (h : ∀ x ∈ ball z (R / √n), ∀ y ∈ ball z (R / √n),
      |‖corrKernel Q (n * ρ) x y‖ -
        n * ρ * lam * Real.exp (-(n * ρ * lam * dist x y ^ 2 / 2))| ≤ ρ * n * ε) :
    |concTrace Q (n * ρ) (ball z (R / √n)) - R ^ 2 * ρ * lap Q z| ≤ R ^ 2 * ρ * ε ∧
      concTrace Q (n * ρ) (ball z (R / √n)) - concTraceSq Q (n * ρ) (ball z (R / √n)) ≤
        √(Real.pi * ρ * K) * R + R ^ 2 * ρ * ε * (1 + 2 * (R ^ 2 * ρ * K)) ∧
      R ^ 2 * ρ * lap Q z - √(Real.pi * ρ * K) * R - 2 * (R ^ 2 * ρ * K) * (R ^ 2 * ρ * ε) ≤
        concTraceSq Q (n * ρ) (ball z (R / √n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set r := R / √n with hr_def
  set a := (n : ℝ) * ρ * lam with ha_def
  have hr : 0 < r := by positivity
  have hr2 : r ^ 2 = R ^ 2 / n := by rw [hr_def, div_pow, Real.sq_sqrt hn'.le]
  have hra : r ^ 2 * a = R ^ 2 * ρ * lam := by rw [hr2, ha_def]; field_simp
  have hrσ : r ^ 2 * (ρ * n * ε) = R ^ 2 * ρ * ε := by rw [hr2]; field_simp
  obtain ⟨h1, h2⟩ := trace_bounds (σ := ρ * n * ε) hH hr (by positivity : 0 < a)
    (by positivity) h
  have h4 : 2 * a * (ρ * n * ε) * r ^ 4 = 2 * (R ^ 2 * ρ * lam) * (R ^ 2 * ρ * ε) := by
    rw [← hra, ← hrσ]; ring
  have h5 : 2 * (R ^ 2 * ρ * lam) * (R ^ 2 * ρ * ε) ≤
      2 * (R ^ 2 * ρ * K) * (R ^ 2 * ρ * ε) := by gcongr
  have h6 : r * √(Real.pi * a) ≤ √(Real.pi * ρ * K) * R := by
    have e : r * √(Real.pi * a) = √(Real.pi * ρ * lam) * R := by
      have : √(Real.pi * a) = √(Real.pi * ρ * lam) * √n := by
        rw [← Real.sqrt_mul (by positivity), ha_def]
        ring_nf
      rw [this, hr_def]
      have := (Real.sqrt_pos.2 hn').ne'
      field_simp
    rw [e]
    gcongr
  rw [hra, hrσ] at h1
  rw [hra, h4] at h2
  rw [hlam]
  refine ⟨h1, ?_, by linarith⟩
  have := (abs_le.1 h1).2
  linarith

/-- Comparison of the Gaussians of densities `t l` and `t m`, one of them perturbed by `e`. -/
private lemma abs_gaussian_sub_le {t l m K s e d₁ d₂ : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hmK : m ≤ K) (hlm : |l - m| ≤ d₁) (he : |-(t * l * s ^ 2 / 2) + e - -(t * m * s ^ 2 / 2)| ≤ d₂)
    (hd : d₂ ≤ 1) :
    |t * l * Real.exp (-(t * l * s ^ 2 / 2) + e) - t * m * Real.exp (-(t * m * s ^ 2 / 2))| ≤
      t * (3 * d₁ + 2 * K * d₂) := by
  set v := -(t * l * s ^ 2 / 2) + e
  set w := -(t * m * s ^ 2 / 2) with hw
  have hw1 : Real.exp w ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [hw]; have : 0 ≤ t * m * s ^ 2 := by positivity
                              linarith)
  have hvw : |v - w| ≤ 1 := he.trans hd
  have hv : Real.exp v ≤ 3 := by
    have : v ≤ 1 := by
      have := (abs_le.1 hvw).2
      have := Real.exp_le_one_iff.1 hw1
      linarith
    exact (Real.exp_le_exp.2 this).trans Real.exp_one_lt_three.le
  have h1 : |Real.exp v - Real.exp w| ≤ 2 * d₂ := by
    have e' : Real.exp v - Real.exp w = Real.exp w * (Real.exp (v - w) - 1) := by
      rw [mul_sub, ← Real.exp_add]
      ring_nf
    rw [e', abs_mul, Real.abs_exp]
    calc Real.exp w * |Real.exp (v - w) - 1| ≤ 1 * (2 * |v - w|) := by
          gcongr
          exact Real.abs_exp_sub_one_le hvw
      _ ≤ 2 * d₂ := by linarith
  have e' : t * l * Real.exp v - t * m * Real.exp w =
      t * ((l - m) * Real.exp v + m * (Real.exp v - Real.exp w)) := by ring
  rw [e', abs_mul, abs_of_nonneg ht]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg hm]
  have h2 : |l - m| * Real.exp v ≤ d₁ * 3 :=
    mul_le_mul hlm hv (Real.exp_pos _).le ((abs_nonneg _).trans hlm)
  have h3 : m * |Real.exp v - Real.exp w| ≤ K * (2 * d₂) :=
    mul_le_mul hmK h1 (abs_nonneg _) (hm.trans hmK)
  linarith

/-- The modulus of the approximate kernel. -/
private lemma norm_approxKernel {Q : ℂ → WithTop ℝ} {t : ℝ} (ht : 0 ≤ t) {x y : ℂ}
    (hx : 0 ≤ lap Q x) :
    ‖approxKernel Q t x y‖ = t * lap Q x * Real.exp (-(t * lap Q x * dist x y ^ 2 / 2) +
      -(t * (finitePart Q y - finitePart Q x - 2 * (holPart Q x y).re -
        lap Q x * dist y x ^ 2) / 2)) := by
  rw [approxKernel, norm_mul, norm_mul, Complex.norm_of_nonneg ht, Complex.norm_of_nonneg hx,
    Complex.norm_exp]
  congr 2
  simp [Complex.sub_re, Complex.mul_re, dist_comm x y]
  ring

/-- In the bulk the modulus of the approximate kernel at `(x, y)` is close to the Gaussian of
the density at the centre `z` of the disc. -/
private lemma abs_norm_approxKernel_sub_le {Q : ℂ → WithTop ℝ} {t K r : ℝ} {x y z : ℂ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hz : 0 ≤ lap Q z) (hzK : lap Q z ≤ K) (hx : 0 ≤ lap Q x)
    (hxy : dist y x ≤ 2 * r) (hlam : |lap Q x - lap Q z| ≤ K * r)
    (hT : |finitePart Q y - finitePart Q x - 2 * (holPart Q x y).re - lap Q x * dist y x ^ 2| ≤
      K * dist y x ^ 3) (hsmall : 6 * K * (t * r ^ 3) ≤ 1) :
    |‖approxKernel Q t x y‖ - t * lap Q z * Real.exp (-(t * lap Q z * dist x y ^ 2 / 2))| ≤
      t * (3 * (K * r) + 2 * K * (6 * K * (t * r ^ 3))) := by
  set e := -(t * (finitePart Q y - finitePart Q x - 2 * (holPart Q x y).re -
    lap Q x * dist y x ^ 2) / 2) with he_def
  have he : |e| ≤ 4 * K * (t * r ^ 3) := by
    rw [he_def, abs_neg, abs_div, abs_mul, abs_of_nonneg ht,
      abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    have : dist y x ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ dist_nonneg hxy 3
    have := mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left this hK)) ht
    linarith
  have hvw : |-(t * lap Q x * dist x y ^ 2 / 2) + e - -(t * lap Q z * dist x y ^ 2 / 2)| ≤
      6 * K * (t * r ^ 3) := by
    have e' : -(t * lap Q x * dist x y ^ 2 / 2) + e - -(t * lap Q z * dist x y ^ 2 / 2) =
        e - t * dist x y ^ 2 / 2 * (lap Q x - lap Q z) := by ring
    rw [e']
    refine (abs_sub _ _).trans ?_
    have h2 : |t * dist x y ^ 2 / 2 * (lap Q x - lap Q z)| ≤ t * (2 * r) ^ 2 / 2 * (K * r) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t * dist x y ^ 2 / 2), dist_comm]
      gcongr
    linarith
  have h := abs_gaussian_sub_le ht hz hzK hlam hvw hsmall
  rwa [he_def, ← norm_approxKernel ht hx] at h

/-- The elementary conditions on `n` in the bulk. -/
private lemma eventually_scales {ρ : ℝ} (hρ : 0 < ρ) (A c : ℝ) (hc : 0 < c) (R : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ (n : ℝ) * ρ ∧
      A ≤ n * ρ * (logScale n / 2) ^ 2 ∧ errorScale n ≤ η ∧
      (n : ℝ) * ρ * (logScale n / 2) ^ 3 = ρ / 8 * errorScale n ∧
      4 * R / √n ≤ logScale n ∧ 1 / √n ≤ errorScale n ∧
      Real.exp (-(c * (n * ρ) * (logScale n / 2) ^ 2)) ≤ n * ρ * (logScale n / 2) ^ 3 := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ρ),
    hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4 * A / ρ),
    hlog.eventually_ge_atTop (4 * R), hlog.eventually_ge_atTop (4 / (c * ρ)),
    hlog.eventually_ge_atTop (8 / ρ), tendsto_errorScale.eventually_le_const hη]
    with n hn hnρ hL1 hLA hLR hLc hLρ hε
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log n with hL
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have e2 : (n : ℝ) * ρ * (logScale n / 2) ^ 2 = ρ * L ^ 4 / 4 := by
    rw [logScale, ← hL, div_pow, div_pow, hs2]
    field_simp
    ring
  have e3 : (n : ℝ) * ρ * (logScale n / 2) ^ 3 = ρ / 8 * errorScale n := by
    rw [logScale, errorScale, ← hL]
    have : (n : ℝ) = √(n : ℝ) ^ 2 := hs2.symm
    conv_lhs => arg 1; arg 1; rw [this]
    field_simp
    ring
  have hL4 : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
  have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
  have hL6 : L ≤ L ^ 6 := le_self_pow₀ hL1 (by norm_num)
  refine ⟨hn, (div_le_iff₀ hρ).1 hnρ, ?_, hε, e3, ?_, ?_, ?_⟩
  · rw [e2]
    have := (div_le_iff₀ hρ).1 hLA
    have := mul_le_mul_of_nonneg_left hL4 hρ.le
    linarith
  · exact div_le_div_of_nonneg_right (hLR.trans hL2) hs.le
  · exact div_le_div_of_nonneg_right (one_le_pow₀ hL1) hs.le
  · have h1 : L ≤ c * (n * ρ) * (logScale n / 2) ^ 2 := by
      rw [mul_assoc c, e2]
      have h4 := (div_le_iff₀ (mul_pos hc hρ)).1 hLc
      have h5 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      have h6 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hL1)
      have h7 := mul_le_mul_of_nonneg_left h5 (mul_pos hc hρ).le
      nlinarith
    have h2 : Real.exp (-L) = 1 / n := by rw [Real.exp_neg, hL, Real.exp_log hn', one_div]
    refine (Real.exp_le_exp.2 (neg_le_neg h1)).trans ?_
    rw [h2, e3, errorScale, ← hL]
    have h3 : √(n : ℝ) ≤ n := by
      have := Real.one_le_sqrt.2 hn1
      nlinarith
    have h4 : 8 ≤ ρ * L ^ 6 := by
      have := (div_le_iff₀ hρ).1 hLρ
      have := mul_le_mul_of_nonneg_left hL6 hρ.le
      linarith
    calc 1 / (n : ℝ) ≤ 1 / √n := one_div_le_one_div_of_le hs h3
      _ ≤ ρ / 8 * (L ^ 6 / √n) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hs (by positivity), one_mul]
        exact mul_le_mul_of_nonneg_right h4 hs.le

namespace IsAdmissible

/-- In the bulk the kernel is close to the Gaussian of the density at the centre of the disc. -/
private lemma bulk_approx (hQ : IsAdmissible Q) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) : ∃ B : ℝ,
    0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n,
      ∀ x ∈ ball z (R / √n), ∀ y ∈ ball z (R / √n),
        |‖corrKernel Q (n * ρ) x y‖ -
          n * ρ * lap Q z * Real.exp (-(n * ρ * lap Q z * dist x y ^ 2 / 2))| ≤
          ρ * n * (B * errorScale n) := by
  obtain ⟨A, c, C, -, hc, hC, hker⟩ := hQ.exists_norm_corrKernel_sub_approxKernel_le
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, hK, -, hb, htay⟩ := hQ.exists_local_bounds
  refine ⟨C * ρ / 4 + (3 * K * R + 12 * ρ * K ^ 2 * R ^ 3), by positivity, ?_⟩
  have hη : 0 < min (min (8 / ρ) (r₀ / (2 * R))) (1 / (6 * ρ * K * R ^ 3)) :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  filter_upwards [eventually_scales hρ A c hc R hη]
    with n ⟨hn, ht1, hA, hε, e3, h4R, h1s, hexp⟩ z hz x hx y hy
  obtain ⟨hz, hzd⟩ := hz
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hε8 : errorScale n ≤ 8 / ρ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεr : errorScale n ≤ r₀ / (2 * R) := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε6 : errorScale n ≤ 1 / (6 * ρ * K * R ^ 3) := hε.trans (min_le_right _ _)
  set t := (n : ℝ) * ρ with ht_def
  set δ := logScale n / 2 with hδ
  set r := R / √n with hr_def
  have hr : 0 < r := by positivity
  have hrε : r ≤ R * errorScale n := by
    rw [hr_def, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1s hR.le
  have h4r : 4 * r ≤ logScale n := by rwa [hr_def, ← mul_div_assoc]
  have h2r : 2 * r ≤ δ := by rw [hδ]; linarith
  have h2r0 : 2 * r ≤ r₀ := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * R)).1 hεr
    linarith
  have hδ0 : 0 < δ := by linarith
  have hxz : dist x z < r := hx
  have hxy : dist y x ≤ 2 * r := by
    have := dist_triangle_right y x z
    have : dist y z < r := hy
    linarith
  have hxd : 2 * δ ≤ infDist x (droplet Q)ᶜ := by
    have := infDist_le_infDist_add_dist (s := (droplet Q)ᶜ) (x := z) (y := x)
    rw [dist_comm] at this
    have : logScale n = 2 * δ := by rw [hδ]; ring
    linarith
  have hxS : x ∈ droplet Q := by
    by_contra hxS
    have := infDist_zero_of_mem (mem_compl hxS)
    linarith
  have htδ3 : t * δ ^ 3 ≤ 1 := by
    rw [e3]
    have := (le_div_iff₀ hρ).1 hε8
    linarith
  have h1 : ‖corrKernel Q t x y - approxKernel Q t x y‖ ≤ ρ * n * (C * ρ / 4 * errorScale n) := by
    refine (hker t ht1 δ hδ0 hA htδ3 x hxS hxd y
      (mem_closedBall.2 (hxy.trans h2r))).trans ?_
    have h' : t * Real.exp (-(c * t * δ ^ 2)) ≤ t ^ 2 * δ ^ 3 := by
      refine (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ t)).trans (le_of_eq ?_)
      ring
    calc C * (t ^ 2 * δ ^ 3 + t * Real.exp (-(c * t * δ ^ 2)))
        ≤ C * (t ^ 2 * δ ^ 3 + t ^ 2 * δ ^ 3) := by gcongr
      _ = 2 * C * t * (t * δ ^ 3) := by ring
      _ = ρ * n * (C * ρ / 4 * errorScale n) := by rw [e3, ht_def]; ring
  have hself := self_subset_cthickening (δ := 2 * r₀) (droplet Q)
  have hthick := self_subset_thickening (by positivity : 0 < 4 * r₀) (droplet Q)
  obtain ⟨-, -, hlz, hlzK⟩ := hb z (hthick hz)
  obtain ⟨-, -, hlx, -⟩ := hb x (hthick hxS)
  have hlam : |lap Q x - lap Q z| ≤ K * r :=
    (htay z (hself hz) x (mem_closedBall.2 (by linarith))).1.trans
      (mul_le_mul_of_nonneg_left hxz.le hK.le)
  have hT := (htay x (hself hxS) y (mem_closedBall.2 (hxy.trans h2r0))).2.2.1
  have htr3 : t * r ^ 3 = ρ * R ^ 3 * (1 / √n) := by
    have : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn'.le).symm
    rw [ht_def, hr_def]
    conv_lhs => arg 1; arg 1; rw [this]
    have := (Real.sqrt_pos.2 hn').ne'
    field_simp
  have hsmall : 6 * K * (t * r ^ 3) ≤ 1 := by
    have h' := (le_div_iff₀ (by positivity : 0 < 6 * ρ * K * R ^ 3)).1 hε6
    have := mul_le_mul_of_nonneg_left h1s (by positivity : 0 ≤ 6 * ρ * K * R ^ 3)
    rw [htr3]
    linarith
  have h2 := abs_norm_approxKernel_sub_le (by positivity : 0 ≤ t) hK.le (hc₀.le.trans hlz) hlzK
    (hc₀.le.trans hlx) hxy hlam hT hsmall
  have h3 : t * (3 * (K * r) + 2 * K * (6 * K * (t * r ^ 3))) ≤
      ρ * n * ((3 * K * R + 12 * ρ * K ^ 2 * R ^ 3) * errorScale n) := by
    have hb1 : 3 * (K * r) ≤ 3 * K * R * errorScale n := by
      have := mul_le_mul_of_nonneg_left hrε (by positivity : 0 ≤ 3 * K)
      linarith
    have hb2 : 2 * K * (6 * K * (t * r ^ 3)) ≤ 12 * ρ * K ^ 2 * R ^ 3 * errorScale n := by
      have := mul_le_mul_of_nonneg_left h1s (by positivity : 0 ≤ 12 * ρ * K ^ 2 * R ^ 3)
      rw [htr3]
      linarith
    rw [show ρ * n = t by rw [ht_def, mul_comm], add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)
  have h4 := (abs_norm_sub_norm_le (corrKernel Q t x y) (approxKernel Q t x y)).trans h1
  refine (abs_sub_le _ ‖approxKernel Q t x y‖ _).trans ((add_le_add h4 (h2.trans h3)).trans
    (le_of_eq ?_))
  ring

/-- The three estimates in the bulk, for a fixed disc and large `n`. -/
private lemma bulk_estimates (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ R : ℝ, 1 ≤ R → ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n, 0 ≤ lap Q z ∧
      concTrace Q (n * ρ) (ball z (R / √n)) - concTraceSq Q (n * ρ) (ball z (R / √n)) ≤ C * R ∧
      R ^ 2 * ρ * lap Q z - C * R ≤ concTraceSq Q (n * ρ) (ball z (R / √n)) := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, hK, -, hb, -⟩ := hQ.exists_local_bounds
  refine ⟨√(Real.pi * ρ * K) + 1, by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨B, hB, h⟩ := hQ.bulk_approx hρ hR0
  have h1 : Tendsto (fun n ↦ R ^ 2 * ρ * (B * errorScale n) * (1 + 2 * (R ^ 2 * ρ * K))) atTop
      (𝓝 0) := by
    simpa using ((tendsto_errorScale.const_mul B).const_mul (R ^ 2 * ρ)).mul_const
      (1 + 2 * (R ^ 2 * ρ * K))
  filter_upwards [h, h1.eventually_le_const zero_lt_one, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n h hsmall hn hn' z hz
  obtain ⟨-, -, hl, hlK⟩ := hb z (self_subset_thickening (by positivity) _ hz.1)
  have hε := mul_nonneg hB (errorScale_nonneg n)
  obtain ⟨-, h2, h3⟩ := disc_estimates (hQ.isL2Space_weightedPoly (mul_pos hn' hρ)) hρ hR0 hn hε
    rfl (hc₀.trans_le hl) hlK (h z hz)
  have h4 : 0 ≤ R ^ 2 * ρ * (B * errorScale n) := mul_nonneg (by positivity) hε
  refine ⟨hc₀.le.trans hl, by linarith, ?_⟩
  linarith

/-- **Lemma 7.1**. The constant in `O(εₙ)` depends on `R`. -/
theorem lemma7_1 (hQ : IsAdmissible Q) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) : ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n,
      |concTrace Q (n * ρ) (ball z (R / √n)) - R ^ 2 * ρ * lap Q z| ≤ C * errorScale n := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, -, -, hb, -⟩ := hQ.exists_local_bounds
  obtain ⟨B, hB, h⟩ := hQ.bulk_approx hρ hR
  refine ⟨R ^ 2 * ρ * B, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n h hn hn' z hz
  obtain ⟨-, -, hl, hlK⟩ := hb z (self_subset_thickening (by positivity) _ hz.1)
  refine (disc_estimates (hQ.isL2Space_weightedPoly (mul_pos hn' hρ)) hρ hR hn
    (mul_nonneg hB (errorScale_nonneg n)) rfl (hc₀.trans_le hl) hlK (h z hz)).1.trans
    (le_of_eq ?_)
  ring

/-- **Lemma 7.2**. -/
theorem lemma7_2 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n,
      R ^ 2 * ρ * lap Q z * (1 - C * errorScale n) - C * R ^ 4 * errorScale n - C * R ≤
        concTraceSq Q (n * ρ) (ball z (R / √n)) := by
  obtain ⟨C, hC, h⟩ := hQ.bulk_estimates hρ
  refine ⟨C, fun R hR ↦ ?_⟩
  filter_upwards [h R hR] with n h z hz
  obtain ⟨hl, -, h2⟩ := h z hz
  have hε := errorScale_nonneg n
  have h3 : 0 ≤ R ^ 2 * ρ * lap Q z * (C * errorScale n) :=
    mul_nonneg (mul_nonneg (by positivity) hl) (mul_nonneg hC hε)
  have h4 : 0 ≤ C * R ^ 4 * errorScale n := by positivity
  linarith

/-- **Lemma 7.3**. -/
theorem lemma7_3 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ innerDroplet Q n,
      concTrace Q (n * ρ) (ball z (R / √n)) - concTraceSq Q (n * ρ) (ball z (R / √n)) ≤
        C * (R ^ 2 * ρ * lap Q z + R ^ 4) * errorScale n + C * R := by
  obtain ⟨C, hC, h⟩ := hQ.bulk_estimates hρ
  refine ⟨C, fun R hR ↦ ?_⟩
  filter_upwards [h R hR] with n h z hz
  obtain ⟨hl, h2, -⟩ := h z hz
  have hε := errorScale_nonneg n
  have h3 : 0 ≤ C * (R ^ 2 * ρ * lap Q z + R ^ 4) * errorScale n :=
    mul_nonneg (mul_nonneg hC (add_nonneg (mul_nonneg (by positivity) hl) (by positivity))) hε
  linarith

/-- The trace estimates when only `√n dist(z, ℂ ∖ S)` is large; for the Ginibre potential this is
formula (8.3). -/
theorem exists_trace_estimates (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ,
    ∀ R : ℝ, 1 ≤ R → ∀ η > 0, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q,
      M ≤ √n * infDist z (droplet Q)ᶜ →
        |concTrace Q (n * ρ) (ball z (R / √n)) - R ^ 2 * ρ * lap Q z| ≤ η ∧
          concTrace Q (n * ρ) (ball z (R / √n)) - concTraceSq Q (n * ρ) (ball z (R / √n)) ≤
            C * R + η := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, hK, -, hb, -⟩ := hQ.exists_local_bounds
  refine ⟨√(Real.pi * ρ * K), fun R hR η hη ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set D := R ^ 2 * ρ * (1 + 2 * (R ^ 2 * ρ * K)) with hD
  have hD0 : 0 < D := by positivity
  set ε := η / D with hε_def
  have hε : 0 < ε := div_pos hη hD0
  have hDε : R ^ 2 * ρ * ε * (1 + 2 * (R ^ 2 * ρ * K)) = η := by
    rw [hε_def, hD]
    field_simp
  have hDε' : R ^ 2 * ρ * ε ≤ η := by
    refine le_of_le_of_eq (le_mul_of_one_le_right (by positivity) ?_) hDε
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨M, t₀, h⟩ := hQ.exists_asymptotics (R := R * √ρ) hε
  refine ⟨M / √ρ, ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hρ
  filter_upwards [ht.eventually_ge_atTop t₀, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n ht0 hn hn' z hz hM
  obtain ⟨-, -, hl, hlK⟩ := hb z (self_subset_thickening (by positivity) _ hz)
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hM' : M ≤ √(n * ρ) * infDist z (droplet Q)ᶜ := by
    rw [Real.sqrt_mul hn'.le, mul_right_comm]
    exact (div_le_iff₀ hsρ).1 hM
  have hrad : R * √ρ / √(n * ρ) = R / √n := by
    rw [Real.sqrt_mul hn'.le, mul_div_mul_right _ _ hsρ.ne']
  have happ : ∀ x ∈ ball z (R / √n), ∀ y ∈ ball z (R / √n),
      |‖corrKernel Q (n * ρ) x y‖ -
        n * ρ * lap Q z * Real.exp (-(n * ρ * lap Q z * dist x y ^ 2 / 2))| ≤ ρ * n * ε :=
    fun x hx y hy ↦ by
      rw [← hrad] at hx hy
      exact (h _ ht0 z hz hM' x (ball_subset_closedBall hx) y
        (ball_subset_closedBall hy)).trans_eq (by ring)
  obtain ⟨h1, h2, -⟩ := disc_estimates (hQ.isL2Space_weightedPoly (mul_pos hn' hρ)) hρ hR0 hn
    hε.le rfl (hc₀.trans_le hl) hlK happ
  exact ⟨h1.trans hDε', h2.trans_eq (by rw [hDε])⟩

end IsAdmissible

end WeightedFekete

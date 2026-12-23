/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Local
import AnalysisToolkit.Complex.Polar
import AnalysisToolkit.Complex.Wirtinger.Laplacian
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# The equilibrium measure and the properties of the equilibrium potential

The properties of `Q̂` recalled in the Appendix of the paper (`Q̂ ∈ C^{1,1}`, harmonic off the
droplet, `Δ Q̂ = 1_S ΔQ`), and the facts on the equilibrium measure which are needed for
Theorem 1.1 (2): it is a probability measure and it does not charge the boundary of the droplet.
None of this involves Fekete sets.

## Implementation notes

* `Q̂ ∈ C^{1,1}`: the second differences of `Q̂` are bounded above; hence the same holds for the
  regularizations, which are subharmonic, and their derivatives are uniformly Lipschitz. The
  limit is taken along an ultrafilter.
* `ΔQ̂ = ΔQ` a.e. on `S` uses Rademacher's theorem and density points of `S`.
* In the computation of the total mass the cut-off is `g(log max(|z|², 1) / L)`; the integral of
  `log⁺ |z|² ∂∂̄χ` is exactly `1`.
* The boundary of the droplet has no area, because `S` is porous at every boundary point.
* The porosity is obtained from a maximum principle for `Q - Q̂ - (c/2) |z - z₂|²` on the closure
  of `D(z₂, r/2) ∖ S`, where `ΔQ ≥ c`, and from the second derivative test.
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit InnerProductSpace
open scoped Topology

namespace WeightedFekete

/-- The equilibrium measure `dσ = 1_S ΔQ dA`, formula (1.1). -/
noncomputable def equilibriumMeasure (Q : ℂ → WithTop ℝ) : Measure ℂ :=
  (areaMeasure.restrict (droplet Q)).withDensity fun z ↦ ENNReal.ofReal (lap Q z)

/-- The integral for the normalized area measure. -/
lemma integral_areaMeasure (f : ℂ → ℝ) :
    ∫ z, f z ∂areaMeasure = Real.pi⁻¹ * ∫ z, f z := by
  rw [areaMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le), smul_eq_mul]

/-! ### Second derivatives -/

/-- The second derivative is nonpositive at a local maximum. -/
private lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra hpos
  have hmin := isLocalMin_of_deriv_deriv_pos (not_le.1 hpos) h.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] fun _ ↦ f x := by
    filter_upwards [h, hmin] with y h1 h2 using le_antisymm h1 h2
  have h2 := heq.deriv.deriv_eq
  simp only [deriv_const'] at h2
  exact hpos h2.le

/-- The derivative of the line `s ↦ z + s v`. -/
private lemma hasDerivAt_line (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

/-- The derivative of `Df · v` along a line in the direction `w`. -/
private lemma hasDerivAt_fderiv_line {f : ℂ → ℝ} {z : ℂ} {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hd : HasFDerivAt (fderiv ℝ f) B z) (w v : ℂ) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (z + t • w) v) (B w v) 0 := by
  have h1 : HasFDerivAt (fderiv ℝ f) B (z + (0 : ℝ) • w) := by rwa [zero_smul, add_zero]
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (z + t • w)) (B w) 0 :=
    h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line z w 0)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2

/-- The Hessian is nonpositive at a local maximum. -/
private lemma fderiv_fderiv_apply_le_of_isLocalMax {g : ℂ → ℝ} {x : ℂ}
    (hg : ContDiffAt ℝ 2 g x) (h : IsLocalMax g x) (v : ℂ) :
    fderiv ℝ (fderiv ℝ g) x v v ≤ 0 := by
  have hline : Tendsto (fun s : ℝ ↦ x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using (hasDerivAt_line x v 0).continuousAt.tendsto
  have hev : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ g (x + t • v) :=
    hline.eventually ((hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
  have h1 : deriv (fun t : ℝ ↦ g (x + t • v)) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ g (x + t • v) v := by
    filter_upwards [hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x v t)).deriv
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x + t • v) v)
      (fderiv ℝ (fderiv ℝ g) x v v) 0 :=
    hasDerivAt_fderiv_line (differentiableAt_fderiv_of_contDiffAt hg).hasFDerivAt v v
  have hmax : IsLocalMax (fun t : ℝ ↦ g (x + t • v)) 0 := by
    have := hline.eventually (show ∀ᶠ y in 𝓝 x, g y ≤ g x from h)
    simpa [IsLocalMax, IsMaxFilter] using this
  have hc : ContinuousAt (fun t : ℝ ↦ g (x + t • v)) 0 :=
    (hev.self_of_nhds.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x v 0)).continuousAt
  have := deriv_deriv_nonpos_of_isLocalMax hmax hc
  rwa [h1.deriv_eq, h2.deriv] at this

/-- `∂∂̄` is a quarter of the trace of the second derivative. -/
private lemma ddbar_eq_fderiv_fderiv (g : ℂ → ℝ) (z : ℂ) :
    ddbar g z = (fderiv ℝ (fderiv ℝ g) z 1 1 +
      fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I) / 4 := by
  rw [ddbar, congrFun (laplacian_eq_iteratedFDeriv_complexPlane g) z]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- The norm of a symmetric bilinear form is bounded by its values on the diagonal. -/
private lemma opNorm_le_of_diagonal {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ v w, B v w = B w v) (hd : ∀ v, |B v v| ≤ C * ‖v‖ ^ 2) : ‖B‖ ≤ C := by
  have hunit : ∀ v w : ℂ, ‖v‖ = 1 → ‖w‖ = 1 → |B v w| ≤ C := fun v w hv hw ↦ by
    have h1 : B v w = (B (v + w) (v + w) - B (v - w) (v - w)) / 4 := by
      simp only [map_add, map_sub, add_apply, sub_apply, hs w v]
      ring
    have h2 := parallelogram_law_with_norm ℝ v w
    rw [hv, hw] at h2
    rw [h1, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4), div_le_iff₀ four_pos]
    refine (abs_sub _ _).trans ((add_le_add (hd _) (hd _)).trans_eq ?_)
    linear_combination C * h2
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun v hv ↦ ?_
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hC fun w hw ↦ hunit v w hv hw

/-- A smooth function with `∂∂̄f ≥ 0` whose second differences are bounded above has a Lipschitz
derivative. -/
private lemma norm_fderiv_fderiv_le {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (h2 : ∀ z h : ℂ, ‖h‖ ≤ r → f (z + h) + f (z - h) - 2 * f z ≤ C * ‖h‖ ^ 2)
    (hsub : ∀ z, 0 ≤ ddbar f z) (z : ℂ) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
  set B := fderiv ℝ (fderiv ℝ f) z with hB
  have hup : ∀ v : ℂ, B v v ≤ C * ‖v‖ ^ 2 := fun v ↦ by
    set g : ℂ → ℝ := fun y ↦ f y + f (2 * z - y)
    have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hDf : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    set φ : ℝ → ℝ := fun t ↦ f (z + t • v) + f (z - t • v) - 2 * f z - C * ‖v‖ ^ 2 * t ^ 2
      with hφ
    have hm : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z - s • v) (-v) t := fun t ↦ by
      simpa [sub_eq_add_neg] using hasDerivAt_line z (-v) t
    have h1 : deriv φ = fun t ↦ fderiv ℝ f (z + t • v) v - fderiv ℝ f (z - t • v) v -
        C * ‖v‖ ^ 2 * (2 * t) := by
      funext t
      have ha := (hfd _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line z v t)
      have hb := (hfd _).hasFDerivAt.comp_hasDerivAt t (hm t)
      have := ((ha.add hb).sub_const (2 * f z)).sub ((hasDerivAt_pow 2 t).const_mul (C * ‖v‖ ^ 2))
      refine this.deriv.trans ?_
      rw [map_neg]
      simp [sub_eq_add_neg]
    have h3 : HasDerivAt (deriv φ) (B v v + B v v - C * ‖v‖ ^ 2 * 2) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (z + t • v) v) (B v v) 0 :=
        hasDerivAt_fderiv_line (hDf z).hasFDerivAt v v
      have hb : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (z - t • v) v) (-(B v v)) 0 := by
        have := hasDerivAt_fderiv_line (hDf z).hasFDerivAt (-v) v
        rw [map_neg, neg_apply] at this
        simpa only [smul_neg, ← sub_eq_add_neg] using this
      rw [h1]
      refine HasDerivAt.congr_deriv ((ha.sub hb).sub
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul (C * ‖v‖ ^ 2))) ?_
      ring
    have hmax : IsLocalMax φ 0 := by
      have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ ≤ r := by
        have : Tendsto (fun t : ℝ ↦ ‖t • v‖) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_id.smul continuous_const).norm.tendsto (0 : ℝ) :
            Tendsto (fun t : ℝ ↦ ‖t • v‖) _ _)
        exact this.eventually_le_const hr
      filter_upwards [hsmall] with t ht
      have h4 := h2 z _ ht
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h4
      have h0 : φ 0 = 0 := by simp [hφ, two_mul]
      rw [h0]
      simp only [hφ]
      linarith
    have hc : ContinuousAt φ 0 := by
      have := hf.continuous
      exact (by fun_prop : Continuous φ).continuousAt
    have h4 := deriv_deriv_nonpos_of_isLocalMax hmax hc
    rw [h3.deriv] at h4
    linarith
  have htr : 0 ≤ B 1 1 + B Complex.I Complex.I := by
    have := hsub z
    rw [ddbar_eq_fderiv_fderiv, ← hB] at this
    linarith
  have hlow : ∀ v : ℂ, -(C * ‖v‖ ^ 2) ≤ B v v := fun v ↦ by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    have hIv : Complex.I * v = (-v.im) • (1 : ℂ) + v.re • Complex.I := by
      apply Complex.ext <;> simp
    have hsum : B v v + B (Complex.I * v) (Complex.I * v) =
        (v.re ^ 2 + v.im ^ 2) * (B 1 1 + B Complex.I Complex.I) := by
      conv_lhs => rw [hIv]
      conv_lhs => arg 1; rw [hv]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    have h1 := hup (Complex.I * v)
    rw [norm_mul, Complex.norm_I, one_mul] at h1
    have h3 : 0 ≤ (v.re ^ 2 + v.im ^ 2) * (B 1 1 + B Complex.I Complex.I) :=
      mul_nonneg (by positivity) htr
    linarith
  refine opNorm_le_of_diagonal hC (fun v w ↦ ?_) fun v ↦ abs_le.2 ⟨hlow v, hup v⟩
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

/-! ### Averages over discs -/

/-- A continuous subharmonic function is below its averages over discs. -/
private lemma le_setAverage_of_isSubharmonic {u : ℂ → ℝ} (hu : IsSubharmonic u)
    (hc : Continuous u) (x : ℂ) {s : ℝ} (hs : 0 < s) : u x ≤ ⨍ y in ball x s, u y := by
  have hint : IntegrableOn u (ball x s) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall x s)).mono_set
      ball_subset_closedBall
  have hav : Continuous fun t ↦ Real.circleAverage u x t := by
    have h2 : Continuous fun p : ℝ × ℝ ↦ u (circleMap x p.1 p.2) :=
      hc.comp (by unfold circleMap; fun_prop)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ ↦ u (circleMap x t θ)) h2 0 (2 * Real.pi)).const_smul (2 * Real.pi)⁻¹
  have hmono : ∫ t in (0 : ℝ)..s, (2 * Real.pi * t) • u x ≤
      ∫ t in (0 : ℝ)..s, (2 * Real.pi * t) • Real.circleAverage u x t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable ((continuous_const.mul continuous_id).smul hav) _ _)
      fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (hu.le_circleAverage x t ht.1)
      (mul_nonneg Real.two_pi_pos.le ht.1.le)
  rw [← setIntegral_ball_eq_intervalIntegral_circleAverage x hs.le hint,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul] at hmono
  have hvol : volume.real (ball x s) = Real.pi * s ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  rw [setAverage_eq, hvol, smul_eq_mul, le_inv_mul_iff₀ (by positivity)]
  linarith

/-! ### Density points -/

/-- At a density point of `S`, the small discs of proportional size nearby meet `S`. -/
private lemma eventually_inter_ball_nonempty {S : Set ℂ} {x : ℂ}
    (hx : Tendsto (fun r ↦ volume (S ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y,
      ball y (ε * r) ⊆ closedBall x r → (S ∩ ball y (ε * r)).Nonempty := by
  have hlt : ENNReal.ofReal (1 - ε ^ 2) < 1 :=
    ENNReal.ofReal_lt_one.2 (by linarith [pow_pos hε 2])
  filter_upwards [hx.eventually_const_lt hlt, self_mem_nhdsWithin] with r hr (hr0 : 0 < r) y hsub
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hπ := Real.pi_pos
  have h1 : volume (closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hr0.le, mul_comm, ENNReal.ofReal_mul hπ.le,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have h2 : volume (ball y (ε * r)) = ENNReal.ofReal (Real.pi * (ε * r) ^ 2) := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), mul_comm,
      ENNReal.ofReal_mul hπ.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have h3 : volume (S ∩ closedBall x r) + volume (ball y (ε * r)) ≤ volume (closedBall x r) := by
    rw [← measure_union _ measurableSet_ball]
    · exact measure_mono (union_subset inter_subset_right hsub)
    · rw [disjoint_iff_inter_eq_empty, ← subset_empty_iff, ← hne]
      exact fun w hw ↦ ⟨hw.1.1, hw.2⟩
  have h4 := ENNReal.mul_lt_of_lt_div hr
  rw [h1] at h3 h4
  have h5 : ENNReal.ofReal (Real.pi * r ^ 2) <
      volume (S ∩ closedBall x r) + volume (ball y (ε * r)) := by
    have h6 : ENNReal.ofReal (Real.pi * r ^ 2) =
        ENNReal.ofReal (1 - ε ^ 2) * ENNReal.ofReal (Real.pi * r ^ 2) +
          volume (ball y (ε * r)) := by
      have he : 0 ≤ 1 - ε ^ 2 := by nlinarith
      rw [h2, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add (mul_nonneg he (by positivity))
        (by positivity)]
      ring_nf
    conv_lhs => rw [h6]
    exact ENNReal.add_lt_add_right (h2 ▸ ENNReal.ofReal_ne_top) h4
  exact (h5.trans_le h3).false

/-- At a density point of `S` the derivative of a map which vanishes on `S` is zero. -/
private lemma eq_zero_of_hasFDerivAt_of_density {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set ℂ} {x : ℂ} {G : ℂ → F} {T : ℂ →L[ℝ] F}
    (hx : Tendsto (fun r ↦ volume (S ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    (hG : HasFDerivAt G T x) (hGx : G x = 0) (h0 : ∀ y ∈ S, G y = 0) : T = 0 := by
  have hunit : ∀ v : ℂ, ‖v‖ = 1 → T v = 0 := fun v hv ↦ by
    by_contra hne
    have hpos : 0 < ‖T v‖ := norm_pos_iff.2 hne
    set ε := min (1 / 4) (‖T v‖ / (8 * (‖T‖ + 1)))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε4 : ε ≤ 1 / 4 := min_le_left _ _
    have hTε : ‖T‖ * ε ≤ ‖T v‖ / 8 := by
      have h1 : ε * (8 * (‖T‖ + 1)) ≤ ‖T v‖ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith [norm_nonneg T]
    have ho := hG.isLittleO.def (show 0 < ‖T v‖ / 8 by positivity)
    obtain ⟨δ, hδ, hδG⟩ := Metric.eventually_nhds_iff.1 ho
    obtain ⟨r, hr, hr0, hrδ⟩ := ((eventually_inter_ball_nonempty hx hε0
      (hε4.trans (by norm_num))).and (eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (Iio_mem_nhds hδ)))).exists
    replace hr0 : 0 < r := hr0
    replace hrδ : r < δ := hrδ
    have hnv : ‖(r / 2) • v‖ = r / 2 := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
    have hsub : ball (x + (r / 2) • v) (ε * r) ⊆ closedBall x r := fun y hy ↦ by
      rw [mem_ball] at hy
      rw [mem_closedBall]
      refine (dist_triangle y (x + (r / 2) • v) x).trans ?_
      rw [dist_self_add_left, hnv]
      nlinarith
    obtain ⟨y, hyS, hy⟩ := hr _ hsub
    have hyx : dist y x ≤ r := hsub hy
    have h1 := hδG (hyx.trans_lt hrδ)
    rw [h0 y hyS, hGx, sub_zero, zero_sub, norm_neg] at h1
    have h2 : ‖y - x - (r / 2) • v‖ ≤ ε * r := by
      rw [sub_sub, ← dist_eq_norm]
      exact (mem_ball.1 hy).le
    have h3 : ‖T ((r / 2) • v)‖ ≤ ‖T (y - x)‖ + ‖T‖ * (ε * r) := by
      have h4 : T ((r / 2) • v) = T (y - x) - T (y - x - (r / 2) • v) := by
        rw [← map_sub, sub_sub_cancel]
      rw [h4]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (T.le_opNorm_of_le h2))
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h3
    rw [← dist_eq_norm y x] at h1
    have h5 : ‖T v‖ / 8 * dist y x ≤ ‖T v‖ / 8 * r := by gcongr
    have h6 : ‖T‖ * (ε * r) ≤ ‖T v‖ / 8 * r := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hTε hr0.le
    nlinarith
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h1 := hunit (‖v‖⁻¹ • v) (norm_smul_inv_norm (𝕜 := ℝ) hv ▸ rfl)
  rw [map_smul, smul_eq_zero] at h1
  simpa using h1.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hv))

/-! ### The cut-off of the computation of the total mass -/

/-- A smooth step: `1` on `(-∞, 1]` and `0` on `[2, ∞)`. -/
private noncomputable def step (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

/-- The step is of class `C²`. -/
private lemma contDiff_step : ContDiff ℝ 2 step :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The step is `1` on `(-∞, 1]`. -/
private lemma step_of_le {x : ℝ} (h : x ≤ 1) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is `0` on `[2, ∞)`. -/
private lemma step_of_ge {x : ℝ} (h : 2 ≤ x) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The derivative vanishes on a closed left ray where the function is constant. -/
private lemma deriv_eq_zero_of_eqOn_Iic {f : ℝ → ℝ} (hf : Continuous (deriv f)) {a c : ℝ}
    (h : ∀ x ≤ a, f x = c) : ∀ x ≤ a, deriv f x = 0 := by
  have h1 : EqOn (deriv f) 0 (Iio a) := fun x hx ↦ by
    have : f =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [Iio_mem_nhds hx] with y hy using h y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const, Pi.zero_apply]
  have h2 := h1.closure hf continuous_const
  rw [closure_Iio] at h2
  exact fun x hx ↦ h2 hx

/-- The derivative vanishes on a closed right ray where the function is constant. -/
private lemma deriv_eq_zero_of_eqOn_Ici {f : ℝ → ℝ} (hf : Continuous (deriv f)) {a c : ℝ}
    (h : ∀ x, a ≤ x → f x = c) : ∀ x, a ≤ x → deriv f x = 0 := by
  have h1 : EqOn (deriv f) 0 (Ioi a) := fun x hx ↦ by
    have : f =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using h y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const, Pi.zero_apply]
  have h2 := h1.closure hf continuous_const
  rw [closure_Ioi] at h2
  exact fun x hx ↦ h2 hx

/-- The derivative of the step is of class `C¹`. -/
private lemma contDiff_deriv_step : ContDiff ℝ 1 (deriv step) :=
  contDiff_step.deriv'

/-- The second derivative of the step is continuous. -/
private lemma continuous_deriv_deriv_step : Continuous (deriv (deriv step)) :=
  contDiff_deriv_step.continuous_deriv le_rfl

/-- `g'` vanishes on `(-∞, 1]`. -/
private lemma deriv_step_of_le : ∀ x ≤ 1, deriv step x = 0 :=
  deriv_eq_zero_of_eqOn_Iic contDiff_deriv_step.continuous fun _ h ↦ step_of_le h

/-- `g'` vanishes on `[2, ∞)`. -/
private lemma deriv_step_of_ge : ∀ x, 2 ≤ x → deriv step x = 0 :=
  deriv_eq_zero_of_eqOn_Ici contDiff_deriv_step.continuous fun _ h ↦ step_of_ge h

/-- `g''` vanishes on `(-∞, 1]`. -/
private lemma deriv_deriv_step_of_le : ∀ x ≤ 1, deriv (deriv step) x = 0 :=
  deriv_eq_zero_of_eqOn_Iic continuous_deriv_deriv_step deriv_step_of_le

/-- `g''` vanishes on `[2, ∞)`. -/
private lemma deriv_deriv_step_of_ge : ∀ x, 2 ≤ x → deriv (deriv step) x = 0 :=
  deriv_eq_zero_of_eqOn_Ici continuous_deriv_deriv_step deriv_step_of_ge

/-- `g''` is bounded. -/
private lemma exists_abs_deriv_deriv_step_le : ∃ M, ∀ x, |deriv (deriv step) x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    continuous_deriv_deriv_step.continuousOn
  refine ⟨max M 0, fun x ↦ ?_⟩
  rcases le_or_gt x 1 with h1 | h1
  · simp [deriv_deriv_step_of_le x h1]
  rcases le_or_gt 2 x with h2 | h2
  · simp [deriv_deriv_step_of_ge x h2]
  exact (hM x ⟨h1.le, h2.le⟩).trans (le_max_left _ _)

/-- `t ↦ step (log⁺ t / L)`. -/
private noncomputable def radialCut (L t : ℝ) : ℝ := step (Real.log (max t 1) / L)

/-- The function of `t = |z|²` which equals `∂∂̄` of the cut-off. -/
private noncomputable def radialLap (L t : ℝ) : ℝ :=
  deriv (deriv step) (Real.log t / L) / (L ^ 2 * t)

/-- The cut-off is `1` near the points `t < e^L`. -/
private lemma radialCut_eventuallyEq_one {L t : ℝ} (hL : 0 < L) (ht : t < Real.exp L) :
    radialCut L =ᶠ[𝓝 t] fun _ ↦ 1 := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  refine step_of_le ((div_le_one hL).2 ?_)
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_right one_pos)]
  exact max_le (le_of_lt hs) (Real.one_le_exp hL.le)

/-- Near `t > 1` the cut-off is `g(log t / L)`. -/
private lemma radialCut_eventuallyEq_log {L t : ℝ} (ht : 1 < t) :
    radialCut L =ᶠ[𝓝 t] fun s ↦ step (Real.log s / L) := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [radialCut, max_eq_left (le_of_lt hs)]

/-- The cut-off is of class `C²`. -/
private lemma contDiff_radialCut {L : ℝ} (hL : 0 < L) : ContDiff ℝ 2 (radialCut L) := by
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  rcases lt_or_ge t (Real.exp L) with ht | ht
  · exact contDiffAt_const.congr_of_eventuallyEq (radialCut_eventuallyEq_one hL ht)
  have h1 : 1 < t := (Real.one_lt_exp_iff.2 hL).trans_le ht
  refine ContDiffAt.congr_of_eventuallyEq ?_ (radialCut_eventuallyEq_log h1)
  exact contDiff_step.contDiffAt.comp t
    ((Real.contDiffAt_log.2 (zero_lt_one.trans h1).ne').div_const L)

/-- The radial Laplacian of the cut-off. -/
private lemma deriv_radialCut_add {L : ℝ} (hL : 0 < L) (t : ℝ) (ht : 0 ≤ t) :
    deriv (radialCut L) t + t * deriv (deriv (radialCut L)) t = radialLap L t := by
  rcases lt_or_ge t (Real.exp L) with h | h
  · have h1 := radialCut_eventuallyEq_one hL h
    have h2 : deriv (radialCut L) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      simpa only [deriv_const'] using h1.deriv
    have h3 : Real.log t / L ≤ 1 := by
      rcases ht.eq_or_lt with rfl | ht
      · simp
      exact (div_le_one hL).2 ((Real.log_le_iff_le_exp ht).2 h.le)
    rw [h2.self_of_nhds, h2.deriv_eq, deriv_const, radialLap, deriv_deriv_step_of_le _ h3]
    simp
  have h1 : 1 < t := (Real.one_lt_exp_iff.2 hL).trans_le h
  have hlog : ∀ s : ℝ, s ≠ 0 → HasDerivAt (fun x ↦ Real.log x / L) (s⁻¹ / L) s :=
    fun s hs ↦ (Real.hasDerivAt_log hs).div_const L
  have h2 : deriv (radialCut L) =ᶠ[𝓝 t] fun s ↦ deriv step (Real.log s / L) * (s⁻¹ / L) := by
    filter_upwards [(radialCut_eventuallyEq_log (L := L) h1).eventuallyEq_nhds,
      isOpen_ne.mem_nhds (zero_lt_one.trans h1).ne'] with s hs hs0
    rw [hs.deriv_eq]
    exact ((contDiff_step.differentiable (by norm_num) _).hasDerivAt.comp s (hlog s hs0)).deriv
  have ht0 : t ≠ 0 := (zero_lt_one.trans h1).ne'
  have h3 := ((contDiff_deriv_step.differentiable one_ne_zero _).hasDerivAt.comp t
    (hlog t ht0)).mul ((hasDerivAt_inv ht0).div_const L)
  simp only [Function.comp_def] at h3
  rw [h2.self_of_nhds, h2.deriv_eq,
    show deriv (fun s ↦ deriv step (Real.log s / L) * (s⁻¹ / L)) t = _ from h3.deriv, radialLap]
  field_simp
  ring

/-- `∂∂̄` of the cut-off in the plane. -/
private lemma ddbar_radialCut {L : ℝ} (hL : 0 < L) (z : ℂ) :
    ddbar (fun w ↦ radialCut L (‖w‖ ^ 2)) z = radialLap L (‖z‖ ^ 2) := by
  rw [ddbar_comp_norm_sq (contDiff_radialCut hL).contDiffAt,
    deriv_radialCut_add hL _ (sq_nonneg _)]

/-- The Laplacian of the cut-off lives on `e^L ≤ t ≤ e^{2L}`. -/
private lemma radialLap_eq_zero {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (h : t ∉ Icc (Real.exp L) (Real.exp (2 * L))) : radialLap L t = 0 := by
  rw [radialLap]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rcases not_and_or.1 h with h | h
  · rw [deriv_deriv_step_of_le, zero_div]
    exact (div_le_one hL).2 ((Real.log_le_iff_le_exp ht).2 (le_of_not_ge h))
  · rw [deriv_deriv_step_of_ge, zero_div]
    rw [le_div_iff₀ hL, Real.le_log_iff_exp_le ht]
    exact le_of_not_ge h

/-- Restriction of the integral to the interval which carries the integrand. -/
private lemma setIntegral_Ioi_eq_intervalIntegral {L : ℝ} (hL : 0 < L) {F : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → t ∉ Icc (Real.exp L) (Real.exp (2 * L)) → F t = 0) :
    ∫ t in Ioi (0 : ℝ), F t = ∫ t in (1 : ℝ)..Real.exp (2 * L), F t := by
  have h1 : (1 : ℝ) < Real.exp L := Real.one_lt_exp_iff.2 hL
  have h2 : Real.exp L ≤ Real.exp (2 * L) := Real.exp_le_exp.2 (by linarith)
  rw [intervalIntegral.integral_of_le (h1.le.trans h2)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t ht ↦ zero_lt_one.trans ht.1) fun t ht ↦ h t (le_of_lt ht.1) fun hI ↦ ?_
  exact ht.2 ⟨h1.trans_le hI.1, hI.2⟩

/-- Continuity of the radial Laplacian on `(0, ∞)`. -/
private lemma continuousOn_radialLap {L : ℝ} (hL : 0 < L) : ContinuousOn (radialLap L) (Ioi 0) := by
  refine ContinuousOn.div (continuous_deriv_deriv_step.comp_continuousOn
    ((Real.continuousOn_log.mono
      (subset_compl_singleton_iff.2 (lt_irrefl (0 : ℝ)))).div_const L))
    (by fun_prop) fun t (ht : 0 < t) ↦ by positivity

/-- The integral of `log⁺ t` against the Laplacian of the cut-off is `1`. -/
private lemma integral_log_mul_radialLap {L : ℝ} (hL : 0 < L) :
    ∫ t in Ioi (0 : ℝ), Real.log (max 1 t) * radialLap L t = 1 := by
  rw [setIntegral_Ioi_eq_intervalIntegral hL fun t ht h ↦ by
    rw [radialLap_eq_zero hL ht h, mul_zero]]
  have h1 : (1 : ℝ) ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
  have hpos : ∀ t ∈ uIcc (1 : ℝ) (Real.exp (2 * L)), 0 < t := fun t ht ↦ by
    rw [uIcc_of_le h1] at ht
    exact zero_lt_one.trans_le ht.1
  set H : ℝ → ℝ := fun t ↦ Real.log t * deriv step (Real.log t / L) / L - step (Real.log t / L)
  have hH : ∀ t ∈ uIcc (1 : ℝ) (Real.exp (2 * L)),
      HasDerivAt H (Real.log (max 1 t) * radialLap L t) t := fun t ht ↦ by
    have ht0 := (hpos t ht).ne'
    have ht1 : 1 ≤ t := by
      rw [uIcc_of_le h1] at ht
      exact ht.1
    have hlog := (Real.hasDerivAt_log ht0).div_const L
    have ha := (contDiff_deriv_step.differentiable one_ne_zero _).hasDerivAt.comp t hlog
    have hb := (contDiff_step.differentiable (by norm_num) _).hasDerivAt.comp t hlog
    have := (((Real.hasDerivAt_log ht0).mul ha).div_const L).sub hb
    refine this.congr_deriv ?_
    rw [max_eq_right ht1, radialLap]
    simp only [Function.comp_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH]
  · have h2 : Real.log (Real.exp (2 * L)) / L = 2 := by
      rw [Real.log_exp, mul_div_assoc, div_self hL.ne', mul_one]
    simp only [H, h2, Real.log_one, zero_div, deriv_step_of_ge 2 le_rfl,
      step_of_ge (le_refl (2 : ℝ)), step_of_le zero_le_one]
    ring
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ ?_)
    · exact (continuous_const.max continuous_id).continuousOn.log fun t _ ↦
        (lt_max_of_lt_left one_pos).ne'
    · exact (continuousOn_radialLap hL).mono fun t ht ↦ hpos t ht

/-- The total variation of the Laplacian of the cut-off is `O(1/L)`. -/
private lemma integral_abs_radialLap_le {L M : ℝ} (hL : 0 < L)
    (hM : ∀ x, |deriv (deriv step) x| ≤ M) : ∫ t in Ioi (0 : ℝ), |radialLap L t| ≤ M / L := by
  have h2 : Real.exp L ≤ Real.exp (2 * L) := Real.exp_le_exp.2 (by linarith)
  have h3 : ∫ t in Ioi (0 : ℝ), |radialLap L t| =
      ∫ t in Real.exp L..Real.exp (2 * L), |radialLap L t| := by
    rw [intervalIntegral.integral_of_le h2, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht ↦ (Real.exp_pos _).trans_le ht.1) fun t ht ↦ ?_
    rw [radialLap_eq_zero hL (le_of_lt ht.1) ht.2, abs_zero]
  have hpos : ∀ t ∈ uIcc (Real.exp L) (Real.exp (2 * L)), 0 < t := fun t ht ↦ by
    rw [uIcc_of_le h2] at ht
    exact (Real.exp_pos _).trans_le ht.1
  have h4 : ∫ t in Real.exp L..Real.exp (2 * L), M / L ^ 2 * t⁻¹ = M / L := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (Real.exp_pos _) (Real.exp_pos _),
      ← Real.exp_sub, Real.log_exp]
    field_simp
    ring
  rw [h3, ← h4]
  refine intervalIntegral.integral_mono_on h2 ?_ ?_ fun t ht ↦ ?_
  · exact (((continuousOn_radialLap hL).mono fun t ht ↦ hpos t ht).abs).intervalIntegrable
  · exact (continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦
      (hpos t ht).ne')).intervalIntegrable
  · have ht0 : 0 < t := (Real.exp_pos _).trans_le ht.1
    rw [radialLap, abs_div, abs_of_pos (by positivity : 0 < L ^ 2 * t), ← div_eq_mul_inv,
      div_div]
    exact div_le_div_of_nonneg_right (hM _) (by positivity)

/-- The Laplacian of the cut-off is integrable on the plane. -/
private lemma integrable_comp_norm_sq_radialLap {L : ℝ} (hL : 0 < L) :
    Integrable fun z : ℂ ↦ radialLap L (‖z‖ ^ 2) := by
  have h : (fun z : ℂ ↦ radialLap L (‖z‖ ^ 2)) =
      fun z ↦ ddbar (fun w ↦ radialCut L (‖w‖ ^ 2)) z :=
    funext fun z ↦ (ddbar_radialCut hL z).symm
  rw [h]
  have hC : ContDiff ℝ 2 fun w : ℂ ↦ radialCut L (‖w‖ ^ 2) :=
    (contDiff_radialCut hL).comp (contDiff_norm_sq ℝ)
  have hc : Continuous fun z ↦ ddbar (fun w ↦ radialCut L (‖w‖ ^ 2)) z :=
    continuousOn_univ.1 (continuousOn_ddbar isOpen_univ hC.contDiffOn)
  refine hc.integrable_of_hasCompactSupport (hasCompactSupport_ddbar ?_)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (Real.exp L)) fun z hz ↦ ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  have h2 : Real.exp (2 * L) ≤ ‖z‖ ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
    exact mul_le_mul hz.le hz.le (Real.exp_pos _).le (norm_nonneg _)
  refine step_of_ge ((le_div_iff₀ hL).2 ?_)
  rw [max_eq_left ((Real.one_le_exp (by linarith)).trans h2),
    Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h2)]
  exact h2

/-! ### The equilibrium potential -/

namespace IsAdmissible

variable {Q : ℂ → WithTop ℝ}

/-- On the droplet `Q` is finite and equal to `Q̂`. -/
private lemma finitePart_eq_of_mem (hz : ℂ) (h : hz ∈ droplet Q) :
    Q hz ≠ ⊤ ∧ finitePart Q hz = equilibriumPotential Q hz := by
  have h' : Q hz = (equilibriumPotential Q hz : WithTop ℝ) := h
  refine ⟨h' ▸ WithTop.coe_ne_top, ?_⟩
  rw [finitePart, h', WithTop.untopD_coe]

/-- `Q̂ ≤ Q`, for the finite values of `Q`. -/
lemma le_finitePart (hQ : IsAdmissible Q) {z : ℂ} (h : Q z ≠ ⊤) :
    equilibriumPotential Q z ≤ finitePart Q z := by
  have h1 := hQ.equilibriumPotential_le z
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 h
  rw [← hx, WithTop.coe_le_coe] at h1
  rwa [finitePart, ← hx, WithTop.untopD_coe]

/-- `Q` is smooth near the droplet, and its gradient is Lipschitz at the points of the droplet. -/
private lemma exists_near (hQ : IsAdmissible Q) : ∃ r c M : ℝ, 0 < r ∧ 0 < c ∧ 0 ≤ M ∧
    ContDiffOn ℝ 3 (finitePart Q) (thickening (4 * r) (droplet Q)) ∧
    (∀ z ∈ thickening (4 * r) (droplet Q), Q z ≠ ⊤ ∧ c ≤ lap Q z) ∧
    ∀ y ∈ droplet Q, ∀ a ∈ closedBall y r,
      ‖fderiv ℝ (finitePart Q) a - fderiv ℝ (finitePart Q) y‖ ≤ M * ‖a - y‖ := by
  obtain ⟨r, c, K, hr, -, hc, -, hcd, hb, -⟩ := hQ.exists_local_bounds
  set T := thickening (4 * r) (droplet Q)
  have hsub : cthickening (2 * r) (droplet Q) ⊆ T :=
    cthickening_subset_thickening' (by positivity) (by linarith) _
  have hcd2 : ContDiffOn ℝ 2 (fderiv ℝ (finitePart Q)) T :=
    hcd.fderiv_of_isOpen isOpen_thickening (by norm_num)
  have hloc : LocallyLipschitzOn (cthickening (2 * r) (droplet Q)) (fderiv ℝ (finitePart Q)) := by
    intro x hx
    obtain ⟨L, t, ht, h⟩ := ((hcd2.contDiffAt (isOpen_thickening.mem_nhds (hsub hx))).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨M, hM⟩ := hloc.exists_lipschitzOnWith_of_compact
    (hQ.isCompact_droplet.cthickening (r := 2 * r))
  refine ⟨r, c, M, hr, hc, M.coe_nonneg, hcd,
    fun z hz ↦ ⟨(hb z hz).1, (hb z hz).2.2.1⟩, fun y hy a ha ↦ ?_⟩
  have hball : closedBall y r ⊆ cthickening (2 * r) (droplet Q) :=
    (closedBall_subset_closedBall (by linarith)).trans
      (closedBall_subset_cthickening hy (2 * r))
  exact hM.norm_sub_le (hball ha) (hball (mem_closedBall_self hr.le))

/-- A point near a point of the droplet lies in the thickening of the droplet. -/
private lemma mem_thickening_of_dist_lt {y a : ℂ} {δ : ℝ} (hy : y ∈ droplet Q)
    (ha : dist a y < δ) : a ∈ thickening δ (droplet Q) :=
  mem_thickening_iff.2 ⟨y, hy, ha⟩

/-- The second differences of `Q̂` are bounded above. -/
private lemma exists_second_difference (hQ : IsAdmissible Q) : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ z h : ℂ, ‖h‖ ≤ r → equilibriumPotential Q (z + h) + equilibriumPotential Q (z - h) -
      2 * equilibriumPotential Q z ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨r, c, M, hr, -, hM, hcd, hb, hlip⟩ := exists_near hQ
  obtain ⟨C₀, hC₀⟩ := hQ.exists_equilibriumPotential_le
  refine ⟨min r 1, 2 * M, lt_min hr one_pos, by positivity, fun z h hh ↦ ?_⟩
  have hhr : ‖h‖ ≤ r := hh.trans (min_le_left _ _)
  have hh1 : ‖h‖ ≤ 1 := hh.trans (min_le_right _ _)
  set V := equilibriumPotential Q with hV
  set u : ℂ → ℝ := fun x ↦ 1 / 2 * V (x + h) + 1 / 2 * V (x + -h) + 0 with hu
  have hVs := hQ.equilibriumPotential_mem.1
  have husub : IsSubharmonic u :=
    (hVs.comp_add_const h).combination (hVs.comp_add_const (-h)) (by norm_num) (by norm_num) 0
  have hgrow : ∀ x k : ℂ, ‖k‖ ≤ 1 → V (x + k) ≤ Real.posLog (‖x‖ ^ 2) + Real.log 4 + C₀ := by
    intro x k hk
    refine (hC₀ _).trans (add_le_add ?_ le_rfl)
    have h1 : ‖x + k‖ ^ 2 ≤ 4 * max 1 (‖x‖ ^ 2) := by
      have h2 : ‖x + k‖ ≤ ‖x‖ + 1 := (norm_add_le _ _).trans (by linarith)
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖x‖ - 1), le_max_left 1 (‖x‖ ^ 2), le_max_right 1 (‖x‖ ^ 2)]
    have h4 : (1 : ℝ) ≤ max 1 (‖x‖ ^ 2) := le_max_left _ _
    rw [Real.posLog_eq_log_max_one (sq_nonneg _), Real.posLog_eq_log_max_one (sq_nonneg _),
      add_comm (Real.log _), ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) h1)
  have hug : ∃ C : ℝ, ∀ x, u x ≤ Real.posLog (‖x‖ ^ 2) + C := by
    refine ⟨Real.log 4 + C₀, fun x ↦ ?_⟩
    have h1 := hgrow x h hh1
    have h2 := hgrow x (-h) (by rwa [norm_neg])
    simp only [hu]
    linarith
  have hS : ∀ x ∈ droplet Q, u x ≤ finitePart Q x + M * ‖h‖ ^ 2 := by
    intro x hx
    have htay : ∀ k : ℂ, ‖k‖ = ‖h‖ → V (x + k) ≤
        finitePart Q x + fderiv ℝ (finitePart Q) x k + M * ‖h‖ ^ 2 := by
      intro k hk
      have hmem : ∀ a ∈ closedBall x ‖h‖, a ∈ thickening (4 * r) (droplet Q) := fun a ha ↦
        mem_thickening_of_dist_lt hx (by
          rw [mem_closedBall] at ha
          linarith)
      have hxk : x + k ∈ closedBall x ‖h‖ := by
        rw [mem_closedBall, dist_self_add_left, hk]
      have h1 := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
        (f := finitePart Q) (φ := fderiv ℝ (finitePart Q) x) (C := M * ‖h‖)
        (fun a ha ↦ (hcd.differentiableOn (by norm_num)).differentiableAt
          (isOpen_thickening.mem_nhds (hmem a ha)))
        (fun a ha ↦ by
          rw [mem_closedBall, dist_eq_norm] at ha
          exact (hlip x hx a (by rw [mem_closedBall, dist_eq_norm]; linarith)).trans
            (mul_le_mul_of_nonneg_left ha hM))
        (mem_closedBall_self (norm_nonneg h)) hxk
      rw [add_sub_cancel_left, hk, Real.norm_eq_abs] at h1
      refine (le_finitePart hQ (hb _ (hmem _ hxk)).1).trans ?_
      have h2 := (le_abs_self _).trans h1
      rw [sq, ← mul_assoc]
      linarith
    have h1 := htay h rfl
    have h2 := htay (-h) (norm_neg h)
    rw [map_neg] at h2
    simp only [hu]
    linarith
  have := hQ.le_equilibriumPotential_of_le_on_droplet husub hug hS z
  simp only [hu, ← sub_eq_add_neg, ← hV] at this
  linarith

/-- A pointwise limit, as `s → 0⁺`, of functions whose derivatives are uniformly Lipschitz is
differentiable, with a Lipschitz derivative. -/
private lemma differentiable_of_tendsto_of_lipschitzWith_fderiv {f : ℝ → ℂ → ℝ} {V : ℂ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hfd : ∀ s, 0 < s → Differentiable ℝ (f s))
    (hlip : ∀ s, 0 < s → LipschitzWith C.toNNReal (fderiv ℝ (f s)))
    (hlim : ∀ z, Tendsto (fun s ↦ f s z) (𝓝[>] 0) (𝓝 (V z))) :
    Differentiable ℝ V ∧ ∃ K, LipschitzWith K (fderiv ℝ V) := by
  have htay : ∀ s : ℝ, 0 < s → ∀ z h : ℂ,
      ‖f s (z + h) - f s z - fderiv ℝ (f s) z h‖ ≤ C * ‖h‖ ^ 2 := by
    intro s hs z h
    have h1 := (convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := f s) (φ := fderiv ℝ (f s) z) (C := C * ‖h‖) (x := z) (y := z + h)
      (fun a _ ↦ hfd s hs a)
      (fun a ha ↦ by
        rw [mem_closedBall, dist_eq_norm] at ha
        refine ((hlip s hs).norm_sub_le a z).trans ?_
        rw [Real.coe_toNNReal C hC]
        exact mul_le_mul_of_nonneg_left ha hC)
      (mem_closedBall_self (norm_nonneg h)) (by rw [mem_closedBall, dist_self_add_left])
    rwa [add_sub_cancel_left, mul_assoc, ← sq] at h1
  set 𝒰 : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have h𝒰le : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hpos : ∀ᶠ s in (𝒰 : Filter ℝ), 0 < s := h𝒰le eventually_mem_nhdsWithin
  have hL : ∀ z, ∃ L : ℂ →L[ℝ] ℝ, Tendsto (fun s ↦ fderiv ℝ (f s) z) 𝒰 (𝓝 L) := by
    intro z
    have hbd : ∀ v : ℂ, ∀ᶠ s in (𝒰 : Filter ℝ),
        ‖fderiv ℝ (f s) z v‖ ≤ ‖V (z + v) - V z‖ + 1 + C * ‖v‖ ^ 2 := by
      intro v
      have h1 := (((hlim (z + v)).sub (hlim z)).norm.mono_left h𝒰le).eventually_le_const
        (lt_add_one ‖V (z + v) - V z‖)
      filter_upwards [h1, hpos] with s hs hs0
      have h2 := norm_le_norm_add_norm_sub (f s (z + v) - f s z) (fderiv ℝ (f s) z v)
      exact h2.trans (add_le_add hs (htay s hs0 z v))
    set R : ℝ := (‖V (z + 1) - V z‖ + 1 + C * ‖(1 : ℂ)‖ ^ 2) +
      (‖V (z + Complex.I) - V z‖ + 1 + C * ‖Complex.I‖ ^ 2) with hR
    have hmem : ∀ᶠ s in (𝒰 : Filter ℝ), fderiv ℝ (f s) z ∈ closedBall 0 R := by
      filter_upwards [hbd 1, hbd Complex.I] with s h1 h2
      rw [mem_closedBall_zero_iff]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      set D := fderiv ℝ (f s) z
      have hv : D v = v.re * D 1 + v.im * D Complex.I := by
        conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
          simp [Complex.real_smul, Complex.re_add_im]]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hv, hR, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul h1 (Complex.abs_re_le_norm v) (norm_nonneg _) (by positivity)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul h2 (Complex.abs_im_le_norm v) (norm_nonneg _) (by positivity)
    obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ →L[ℝ] ℝ) R).ultrafilter_le_nhds
      (𝒰.map fun s ↦ fderiv ℝ (f s) z) (le_principal_iff.2 hmem)
    exact ⟨L, hL⟩
  choose L hL using hL
  have hLlip : LipschitzWith C.toNNReal L := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ le_of_tendsto ((hL a).dist (hL b)) ?_
    filter_upwards [hpos] with s hs using (hlip s hs).dist_le_mul a b
  have hLtay : ∀ z h : ℂ, ‖V (z + h) - V z - L z h‖ ≤ C * ‖h‖ ^ 2 := by
    intro z h
    have h1 : Tendsto (fun s ↦ fderiv ℝ (f s) z h) 𝒰 (𝓝 (L z h)) :=
      ((ContinuousLinearMap.apply ℝ ℝ h).continuous.tendsto _).comp (hL z)
    refine le_of_tendsto ((((hlim (z + h)).sub (hlim z)).mono_left h𝒰le).sub h1).norm ?_
    filter_upwards [hpos] with s hs using htay s hs z h
  have hd : ∀ z, HasFDerivAt V (L z) z := by
    intro z
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun h ↦ ?_)).trans_isLittleO
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    exact hLtay z h
  refine ⟨fun z ↦ (hd z).differentiableAt, C.toNNReal, ?_⟩
  rwa [show fderiv ℝ V = L from funext fun z ↦ (hd z).fderiv]

/-- `Q̂` is of class `C¹` and its gradient is Lipschitz: property (i) of the Appendix. -/
theorem exists_lipschitzWith_fderiv (hQ : IsAdmissible Q) :
    Differentiable ℝ (equilibriumPotential Q) ∧
      ∃ K, LipschitzWith K (fderiv ℝ (equilibriumPotential Q)) := by
  obtain ⟨r, C, hr, hC, h2⟩ := exists_second_difference hQ
  set V := equilibriumPotential Q
  have hVs := hQ.equilibriumPotential_mem.1
  have hVc : Continuous V := hQ.continuous_equilibriumPotential
  have hint : ∀ s : ℝ, 0 < s → ∀ z : ℂ, Integrable fun y ↦ mollifierKernel s y * V (z + y) :=
    fun s hs z ↦ ((contDiff_mollifierKernel s).continuous.mul
      (hVc.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierKernel hs).mul_right
  have htr : ∀ s z, mollify s V z = ∫ y, mollifierKernel s y * V (z + y) := fun s z ↦ by
    rw [mollify, ← integral_add_left_eq_self _ z]
    simp only [add_sub_cancel_left]
  have hlip : ∀ s : ℝ, 0 < s → LipschitzWith C.toNNReal (fderiv ℝ (mollify s V)) := by
    intro s hs
    have hf : ContDiff ℝ 2 (mollify s V) :=
      (hVs.contDiff_mollify hs).of_le (WithTop.coe_le_coe.2 le_top)
    have hfd : ∀ z h : ℂ, ‖h‖ ≤ r →
        mollify s V (z + h) + mollify s V (z - h) - 2 * mollify s V z ≤ C * ‖h‖ ^ 2 := by
      intro z h hh
      have h3 : ∫ y, (mollifierKernel s y * V (z + h + y) + mollifierKernel s y * V (z - h + y) -
          2 * (mollifierKernel s y * V (z + y))) ≤ ∫ y, mollifierKernel s y * (C * ‖h‖ ^ 2) := by
        refine integral_mono (((hint s hs _).add (hint s hs _)).sub ((hint s hs z).const_mul 2))
          (((contDiff_mollifierKernel s).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_mollifierKernel hs)).mul_const _) fun y ↦ ?_
        have h4 := mul_le_mul_of_nonneg_left (h2 (z + y) h hh) (mollifierKernel_nonneg hs y)
        rw [add_right_comm z y h, show z + y - h = z - h + y by ring] at h4
        refine le_of_eq_of_le ?_ h4
        ring
      have h5 := integral_mollifierKernel_sub hs 0
      simp only [sub_zero] at h5
      have h6 : Integrable fun y ↦ mollifierKernel s y * V (z + h + y) +
          mollifierKernel s y * V (z - h + y) := (hint s hs _).add (hint s hs _)
      rw [integral_sub h6 ((hint s hs z).const_mul 2), integral_add (hint s hs _) (hint s hs _),
        integral_const_mul, integral_mul_const, h5, one_mul] at h3
      simpa only [htr] using h3
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC]
    exact norm_fderiv_fderiv_le hf hr hC hfd
      (fun x ↦ (hVs.mollify hs).ddbar_nonneg hf x) z
  exact differentiable_of_tendsto_of_lipschitzWith_fderiv hC
    (fun s hs ↦ (hVs.contDiff_mollify hs).differentiable (by simp)) hlip fun z ↦
    tendsto_integral_mollifierKernel_mul one_pos
      (hVc.continuousOn.integrableOn_compact (isCompact_closedBall z 1)) hVc.continuousAt

/-- `Q̂` is harmonic off the droplet: property (ii) of the Appendix. -/
theorem harmonicOnNhd_equilibriumPotential (hQ : IsAdmissible Q) :
    InnerProductSpace.HarmonicOnNhd (equilibriumPotential Q) (droplet Q)ᶜ := by
  intro z₀ hz₀
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (hQ.isCompact_droplet.isClosed.isOpen_compl.mem_nhds hz₀)
  set V := equilibriumPotential Q
  have hVc : Continuous V := hQ.continuous_equilibriumPotential
  have hVs := hQ.equilibriumPotential_mem.1
  obtain ⟨v, hv, hvc, hve⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := z₀) (r := r)
      (g := V) hVc.continuousOn
  have hVsub : TauCeti.SubharmonicOn V (ball z₀ r) := by
    refine ⟨hVc.continuousOn, fun x _ ↦ Eventually.frequently ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    exact le_setAverage_of_isSubharmonic hVs hVc x hs
  have hVv : ∀ x ∈ closedBall z₀ r, V x ≤ v x :=
    hVsub.le_of_le_sphere hVc.continuousOn hv hvc fun x hx ↦ (hve hx).ge
  classical
  set W : ℂ → ℝ := (closedBall z₀ r).piecewise v V with hW
  have hWc : Continuous W := by
    refine continuous_piecewise (fun x hx ↦ ?_) ?_ hVc.continuousOn
    · rw [frontier_closedBall z₀ hr.ne'] at hx
      exact hve hx
    · rwa [isClosed_closedBall.closure_eq]
  have hVW : ∀ x, V x ≤ W x := fun x ↦ by
    by_cases hx : x ∈ closedBall z₀ r
    · rw [hW, piecewise_eq_of_mem _ _ _ hx]
      exact hVv x hx
    · rw [hW, piecewise_eq_of_notMem _ _ _ hx]
  have hWsub : TauCeti.SubharmonicOn W univ := by
    refine ⟨hWc.continuousOn, fun x _ ↦ Eventually.frequently ?_⟩
    by_cases hx : x ∈ ball z₀ r
    · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), closedBall x s ⊆ ball z₀ r :=
        nhdsWithin_le_nhds (eventually_closedBall_subset (isOpen_ball.mem_nhds hx))
      filter_upwards [eventually_mem_nhdsWithin, hev] with s (hs : 0 < s) hsub'
      have h1 : EqOn W v (ball x s) := fun y hy ↦
        piecewise_eq_of_mem _ _ _ (ball_subset_closedBall (hsub' (ball_subset_closedBall hy)))
      rw [setAverage_congr_fun measurableSet_ball (ae_of_all _ h1), hW,
        piecewise_eq_of_mem _ _ _ (ball_subset_closedBall hx)]
      have h2 : InnerProductSpace.HarmonicOnNhd v (closedBall x s) := fun y hy ↦ hv y (hsub' hy)
      exact (InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq h2 hs).ge
    · have hxV : W x = V x := by
        by_cases hx' : x ∈ closedBall z₀ r
        · have : x ∈ sphere z₀ r := by
            rw [mem_sphere]
            exact le_antisymm (mem_closedBall.1 hx') (not_lt.1 fun h ↦ hx (mem_ball.2 h))
          rw [hW, piecewise_eq_of_mem _ _ _ hx', hve this]
        · rw [hW, piecewise_eq_of_notMem _ _ _ hx']
      filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
      refine hxV.le.trans ((le_setAverage_of_isSubharmonic hVs hVc x hs).trans ?_)
      have h1 : IntegrableOn V (ball x s) :=
        (hVc.continuousOn.integrableOn_compact (isCompact_closedBall x s)).mono_set
          ball_subset_closedBall
      have h2 : IntegrableOn W (ball x s) :=
        (hWc.continuousOn.integrableOn_compact (isCompact_closedBall x s)).mono_set
          ball_subset_closedBall
      rw [setAverage_eq, setAverage_eq]
      exact smul_le_smul_of_nonneg_left (setIntegral_mono h1 h2 hVW) (by positivity)
  have hWS := isSubharmonic_of_subharmonicOn hWsub
  have hWg : ∃ C : ℝ, ∀ x, W x ≤ Real.posLog (‖x‖ ^ 2) + C := by
    obtain ⟨C, hC⟩ := hQ.exists_equilibriumPotential_le
    obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hvc
    refine ⟨max C B, fun x ↦ ?_⟩
    by_cases hx : x ∈ closedBall z₀ r
    · rw [hW, piecewise_eq_of_mem _ _ _ hx]
      have h0 : 0 ≤ Real.posLog (‖x‖ ^ 2) := Real.posLog_nonneg
      linarith [le_abs_self (v x), (hB x hx), Real.norm_eq_abs (v x), le_max_right C B]
    · rw [hW, piecewise_eq_of_notMem _ _ _ hx]
      linarith [hC x, le_max_left C B]
  have hWle : ∀ x, W x ≤ V x := fun x ↦ by
    have h1 := hQ.le_equilibriumPotential_of_le_on_droplet hWS hWg (c := 0) (fun y hy ↦ by
      have hy' : y ∉ closedBall z₀ r := fun h ↦ hsub h hy
      rw [hW, piecewise_eq_of_notMem _ _ _ hy', add_zero, (finitePart_eq_of_mem y hy).2]) x
    rwa [add_zero] at h1
  have heq : V =ᶠ[𝓝 z₀] v := by
    filter_upwards [ball_mem_nhds z₀ hr] with x hx
    have h1 := hWle x
    rw [hW, piecewise_eq_of_mem _ _ _ (ball_subset_closedBall hx)] at h1
    exact le_antisymm (hVv x (ball_subset_closedBall hx)) h1
  exact (harmonicAt_congr_nhds heq).2 (hv z₀ (mem_ball_self hr))

/-! ### The equilibrium measure -/

/-- The droplet has finite area. -/
private lemma isFiniteMeasure_restrict_area (hQ : IsAdmissible Q) :
    IsFiniteMeasure (areaMeasure.restrict (droplet Q)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, areaMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ.isCompact_droplet.measure_lt_top

/-- `ΔQ` is continuous on the droplet. -/
private lemma continuousOn_lap (hQ : IsAdmissible Q) : ContinuousOn (lap Q) (droplet Q) := by
  obtain ⟨Λ, hΛ, hSΛ, -, hcd, -⟩ := hQ.smooth
  exact (continuousOn_ddbar hΛ (hcd.of_le (by norm_num))).mono hSΛ

/-- `ΔQ > 0` on the droplet. -/
private lemma lap_pos (hQ : IsAdmissible Q) {z : ℂ} (hz : z ∈ droplet Q) : 0 < lap Q z := by
  obtain ⟨Λ, -, hSΛ, -, -, h⟩ := hQ.smooth
  exact h z (hSΛ hz)

/-- The integral for the equilibrium measure. -/
lemma integral_equilibriumMeasure (hQ : IsAdmissible Q) (f : ℂ → ℝ) :
    ∫ z, f z ∂equilibriumMeasure Q = Real.pi⁻¹ * ∫ z in droplet Q, lap Q z * f z := by
  have hS : MeasurableSet (droplet Q) := hQ.isCompact_droplet.measurableSet
  have hm : AEMeasurable (lap Q) (areaMeasure.restrict (droplet Q)) :=
    (continuousOn_lap hQ).aemeasurable hS
  rw [equilibriumMeasure, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), areaMeasure, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le), smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun hS fun z hz ↦ ?_
  simp only [ENNReal.toReal_ofReal (lap_pos hQ hz).le, smul_eq_mul]

/-- The equilibrium measure is finite. -/
private lemma isFiniteMeasure_equilibriumMeasure (hQ : IsAdmissible Q) :
    IsFiniteMeasure (equilibriumMeasure Q) := by
  have := isFiniteMeasure_restrict_area hQ
  obtain ⟨M, hM⟩ := hQ.isCompact_droplet.exists_bound_of_continuousOn (continuousOn_lap hQ)
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc ∫⁻ z in droplet Q, ENNReal.ofReal (lap Q z) ∂areaMeasure
      ≤ ∫⁻ _ in droplet Q, ENNReal.ofReal M ∂areaMeasure :=
        setLIntegral_mono measurable_const fun z hz ↦
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z hz))
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- At almost every point of the droplet, `∂∂̄Q̂ = ΔQ`, and `∂∂̄Q̂ = 0` off the droplet. -/
private lemma ae_ddbar_equilibriumPotential (hQ : IsAdmissible Q) :
    ∀ᵐ z : ℂ, DifferentiableAt ℝ (fderiv ℝ (equilibriumPotential Q)) z →
      ddbar (equilibriumPotential Q) z = (droplet Q).indicator (lap Q) z := by
  have hS : MeasurableSet (droplet Q) := hQ.isCompact_droplet.measurableSet
  have hdens := (ae_restrict_iff' hS).1
    (Besicovitch.ae_tendsto_measure_inter_div volume (droplet Q))
  filter_upwards [hdens] with z hz hd
  by_cases hzS : z ∈ droplet Q
  swap
  · rw [indicator_of_notMem hzS]
    exact (hQ.harmonicOnNhd_equilibriumPotential z hzS).ddbar_eq_zero
  rw [indicator_of_mem hzS]
  set V := equilibriumPotential Q with hV
  set q := finitePart Q with hq
  obtain ⟨r, c, M, hr, -, -, hcd, hb, -⟩ := exists_near hQ
  have hVd := hQ.exists_lipschitzWith_fderiv.1
  have hmem : ∀ y ∈ droplet Q, thickening (4 * r) (droplet Q) ∈ 𝓝 y := fun y hy ↦
    isOpen_thickening.mem_nhds (self_subset_thickening (by positivity) _ hy)
  have hqd : ∀ y ∈ droplet Q, DifferentiableAt ℝ q y := fun y hy ↦
    (hcd.differentiableOn (by norm_num)).differentiableAt (hmem y hy)
  have hG0 : ∀ y ∈ droplet Q, fderiv ℝ q y - fderiv ℝ V y = 0 := fun y hy ↦ by
    have hmin : IsLocalMin (fun x ↦ q x - V x) y := by
      filter_upwards [hmem y hy] with x hx
      rw [hq, hV, (finitePart_eq_of_mem y hy).2, sub_self]
      exact sub_nonneg.2 (le_finitePart hQ (hb x hx).1)
    have h1 := hmin.fderiv_eq_zero
    rwa [fderiv_fun_sub (hqd y hy) (hVd y)] at h1
  have hq2 : ContDiffAt ℝ 2 q z := (hcd.contDiffAt (hmem z hzS)).of_le (by norm_num)
  have hT := eq_zero_of_hasFDerivAt_of_density (hz hzS)
    ((differentiableAt_fderiv_of_contDiffAt hq2).hasFDerivAt.sub hd.hasFDerivAt)
    (hG0 z hzS) hG0
  rw [sub_eq_zero] at hT
  rw [lap, ddbar_eq_fderiv_fderiv, ddbar_eq_fderiv_fderiv, ← hq, hT]

/-- The distributional Laplacian of `Q̂` is the equilibrium measure. -/
theorem integral_equilibriumPotential_mul_ddbar (hQ : IsAdmissible Q) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hs : HasCompactSupport χ) :
    ∫ z, equilibriumPotential Q z * ddbar χ z ∂areaMeasure =
      ∫ z, χ z ∂equilibriumMeasure Q := by
  set V := equilibriumPotential Q with hV
  obtain ⟨hVd, L, hL⟩ := hQ.exists_lipschitzWith_fderiv
  rw [← hV] at hVd hL
  have hVc : Continuous V := hQ.continuous_equilibriumPotential
  have hdir : ∀ v : ℂ,
      Integrable (fun x ↦ V x * fderiv ℝ (fderiv ℝ χ) x v v) ∧
      Integrable (fun x ↦ lineDeriv ℝ (fun y ↦ fderiv ℝ V y v) x v * χ x) ∧
      ∫ x, V x * fderiv ℝ (fderiv ℝ χ) x v v =
        ∫ x, lineDeriv ℝ (fun y ↦ fderiv ℝ V y v) x v * χ x := by
    intro v
    set g : ℂ → ℝ := fun y ↦ fderiv ℝ χ y v with hg
    have hg1 : ContDiff ℝ 1 g :=
      (hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hgs : HasCompactSupport g := hs.fderiv_apply (𝕜 := ℝ) v
    have hgd : ∀ x, fderiv ℝ g x v = fderiv ℝ (fderiv ℝ χ) x v v := fun x ↦ by
      have hd := differentiableAt_fderiv_of_contDiffAt (𝕜 := ℝ) (z := x) hχ.contDiffAt
      rw [hg, fderiv_clm_apply hd (differentiableAt_const v)]
      simp
    have hg'c : Continuous fun x ↦ fderiv ℝ g x v :=
      (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hg's : HasCompactSupport fun x ↦ fderiv ℝ g x v := hgs.fderiv_apply (𝕜 := ℝ) v
    set P : ℂ → ℝ := fun y ↦ fderiv ℝ V y v with hP
    have hPlip : LipschitzWith (‖ContinuousLinearMap.apply ℝ ℝ v‖₊ * L) P :=
      (ContinuousLinearMap.apply ℝ ℝ v).lipschitzWith.comp hL
    obtain ⟨Cχ, hCχ⟩ := (hχ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      ).lipschitzWith_of_hasCompactSupport hs one_ne_zero
    have i1 : Integrable fun x ↦ V x * fderiv ℝ g x v :=
      (hVc.mul hg'c).integrable_of_hasCompactSupport hg's.mul_left
    have i2 : Integrable fun x ↦ fderiv ℝ V x v * g x :=
      (hPlip.continuous.mul hg1.continuous).integrable_of_hasCompactSupport hgs.mul_left
    have i3 : Integrable fun x ↦ V x * g x :=
      (hVc.mul hg1.continuous).integrable_of_hasCompactSupport hgs.mul_left
    have i4 : Integrable fun x ↦ lineDeriv ℝ P x v * χ x :=
      (hχ.continuous.integrable_of_hasCompactSupport hs).bdd_mul
        (measurable_lineDeriv hPlip.continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ norm_lineDeriv_le_of_lipschitz ℝ hPlip)
    refine ⟨by simpa only [hgd] using i1, i4, ?_⟩
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := V)
      (g := g) (v := v) i2 i1 i3 (fun x _ ↦ hVd x)
      (fun x _ ↦ hg1.differentiable one_ne_zero x)
    have h2 := hPlip.integral_lineDeriv_mul_eq (μ := volume) hCχ hs v
    have h3 : ∫ x, lineDeriv ℝ χ x (-v) * P x = -∫ x, fderiv ℝ V x v * g x := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [(hχ.differentiable (by norm_num) x).lineDeriv_eq_fderiv, map_neg, hP, hg]
      ring
    simp only [← hgd]
    rw [h1, ← h3, ← h2]
  have hae : ∀ᵐ x : ℂ, DifferentiableAt ℝ (fderiv ℝ V) x := hL.ae_differentiableAt
  have hkey : ∀ᵐ x : ℂ, (lineDeriv ℝ (fun y ↦ fderiv ℝ V y 1) x 1 * χ x +
      lineDeriv ℝ (fun y ↦ fderiv ℝ V y Complex.I) x Complex.I * χ x) / 4 =
        (droplet Q).indicator (fun z ↦ lap Q z * χ z) x := by
    filter_upwards [hae, ae_ddbar_equilibriumPotential hQ] with x hx h1
    have h2 : ∀ v : ℂ, lineDeriv ℝ (fun y ↦ fderiv ℝ V y v) x v = fderiv ℝ (fderiv ℝ V) x v v := by
      intro v
      have h3 : HasFDerivAt (fun y ↦ fderiv ℝ V y v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ V) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hx.hasFDerivAt
      exact (h3.hasLineDerivAt v).lineDeriv
    have h4 := h1 hx
    rw [ddbar_eq_fderiv_fderiv] at h4
    rw [h2, h2, ← add_mul, mul_div_right_comm, h4, indicator_mul_left]
  have hχdd : ∀ z, ddbar χ z = (fderiv ℝ (fderiv ℝ χ) z 1 1 +
      fderiv ℝ (fderiv ℝ χ) z Complex.I Complex.I) / 4 := ddbar_eq_fderiv_fderiv χ
  obtain ⟨a1, b1, e1⟩ := hdir 1
  obtain ⟨a2, b2, e2⟩ := hdir Complex.I
  rw [integral_areaMeasure, integral_equilibriumMeasure hQ,
    ← integral_indicator hQ.isCompact_droplet.measurableSet, ← integral_congr_ae hkey]
  congr 1
  simp only [hχdd, mul_div_assoc', mul_add]
  rw [integral_div, integral_div, integral_add a1 a2, integral_add b1 b2, e1, e2]

/-! ### The total mass and the boundary of the droplet -/

/-- `Q̂ - log⁺ |z|²` is bounded. -/
private lemma exists_abs_equilibriumPotential_sub_le (hQ : IsAdmissible Q) :
    ∃ B : ℝ, ∀ z, |equilibriumPotential Q z - Real.log (max 1 (‖z‖ ^ 2))| ≤ B := by
  obtain ⟨C, hC⟩ := hQ.exists_equilibriumPotential_le
  have hfar : ∀ᶠ z in Bornology.cobounded ℂ,
      (Real.posLog (‖z‖ ^ 2) : WithTop ℝ) ≤ Q z := by
    filter_upwards [hQ.growth 2, tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z h1 h2
    refine le_trans (WithTop.coe_le_coe.2 ?_) h1
    have h3 : (1 : ℝ) ≤ ‖z‖ ^ 2 := one_le_pow₀ h2
    rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (sq_nonneg _)])]
    linarith [Real.log_nonneg h3]
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 hfar
  have hlc : Continuous fun z : ℂ ↦ Real.log (max 1 (‖z‖ ^ 2)) :=
    (continuous_const.max (continuous_norm.pow 2)).log fun z ↦ (lt_max_of_lt_left one_pos).ne'
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hlc.sub hQ.continuous_equilibriumPotential).continuousOn
  set D := max M 0
  have hmem : (fun z ↦ 1 * Real.log (max (‖Polynomial.X.eval z‖ ^ 2) 1) + -D) ∈
      subharmonicMinorants Q := by
    have he : ∀ z : ℂ, 1 * Real.log (max (‖Polynomial.X.eval z‖ ^ 2) 1) + -D =
        Real.posLog (‖z‖ ^ 2) - D := fun z ↦ by
      rw [Polynomial.eval_X, one_mul, max_comm,
        ← Real.posLog_eq_log_max_one (sq_nonneg _), sub_eq_add_neg]
    have hD0 : 0 ≤ D := le_max_right _ _
    refine ⟨isSubharmonic_log_max _ zero_le_one one_pos _, ⟨0, fun z ↦ ?_⟩, fun z ↦ ?_⟩
    · dsimp only
      rw [he]
      linarith
    dsimp only
    rw [he]
    by_cases hz : ‖z‖ ≤ R
    · refine le_trans (WithTop.coe_le_coe.2 ?_) (hQ.equilibriumPotential_le z)
      have h1 := (le_abs_self _).trans (hM z (by rwa [mem_closedBall_zero_iff]))
      rw [Pi.sub_apply, ← Real.posLog_eq_log_max_one (sq_nonneg _)] at h1
      linarith [le_max_left M 0]
    · refine le_trans (WithTop.coe_le_coe.2 ?_) (hR (le_of_not_ge hz))
      linarith
  refine ⟨max C D, fun z ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 := hQ.le_equilibriumPotential hmem z
    rw [Polynomial.eval_X, one_mul, max_comm] at h1
    linarith [le_max_right C D]
  · have h1 := hC z
    rw [Real.posLog_eq_log_max_one (sq_nonneg _)] at h1
    linarith [le_max_left C D]

/-- The equilibrium measure is a probability measure. -/
theorem equilibriumMeasure_univ (hQ : IsAdmissible Q) :
    equilibriumMeasure Q univ = 1 := by
  have := isFiniteMeasure_equilibriumMeasure hQ
  obtain ⟨B, hB⟩ := exists_abs_equilibriumPotential_sub_le hQ
  obtain ⟨M, hM⟩ := exists_abs_deriv_deriv_step_le
  obtain ⟨R, hR⟩ := hQ.isBounded_droplet.exists_norm_le
  have hπ := Real.pi_pos
  set V := equilibriumPotential Q with hV
  set m := (equilibriumMeasure Q).real univ
  set l : ℂ → ℝ := fun z ↦ Real.log (max 1 (‖z‖ ^ 2)) with hl
  have hlc : Continuous l :=
    (continuous_const.max (continuous_norm.pow 2)).log fun z ↦ (lt_max_of_lt_left one_pos).ne'
  have hVc : Continuous V := hQ.continuous_equilibriumPotential
  have hbound : ∀ᶠ L : ℝ in atTop, |m - 1| ≤ B * (M / L) := by
    filter_upwards [eventually_gt_atTop 0, Real.tendsto_exp_atTop.eventually_gt_atTop (R ^ 2)]
      with L hL hRL
    set χ : ℂ → ℝ := fun w ↦ radialCut L (‖w‖ ^ 2) with hχdef
    have hχ : ContDiff ℝ 2 χ := (contDiff_radialCut hL).comp (contDiff_norm_sq ℝ)
    have hχs : HasCompactSupport χ := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (Real.exp L)) fun z hz ↦ ?_
      rw [mem_closedBall_zero_iff, not_le] at hz
      have h2 : Real.exp (2 * L) ≤ ‖z‖ ^ 2 := by
        rw [two_mul, Real.exp_add, sq]
        exact mul_le_mul hz.le hz.le (Real.exp_pos _).le (norm_nonneg _)
      refine step_of_ge ((le_div_iff₀ hL).2 ?_)
      rw [max_eq_left ((Real.one_le_exp (by linarith)).trans h2),
        Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h2)]
      exact h2
    have hχS : ∀ z ∈ droplet Q, χ z = 1 := fun z hz ↦
      (radialCut_eventuallyEq_one hL ((pow_le_pow_left₀ (norm_nonneg _) (hR z hz) 2).trans_lt
        hRL)).self_of_nhds
    have h1 : ∫ z, χ z ∂equilibriumMeasure Q = m := by
      have h2 : ∀ᵐ z ∂equilibriumMeasure Q, χ z = 1 := by
        have h3 : ∀ᵐ z ∂areaMeasure.restrict (droplet Q), χ z = 1 :=
          (ae_restrict_iff' hQ.isCompact_droplet.measurableSet).2 (ae_of_all _ hχS)
        exact (withDensity_absolutelyContinuous _ _).ae_le h3
      rw [integral_congr_ae h2, integral_const, smul_eq_mul, mul_one]
    have h2 := hQ.integral_equilibriumPotential_mul_ddbar hχ hχs
    rw [h1, integral_areaMeasure, ← hV] at h2
    simp only [hχdef, ddbar_radialCut hL] at h2
    have hh := integrable_comp_norm_sq_radialLap hL
    have hzero : ∀ z : ℂ, z ∉ closedBall (0 : ℂ) (Real.exp L) → radialLap L (‖z‖ ^ 2) = 0 := by
      intro z hz
      rw [mem_closedBall_zero_iff, not_le] at hz
      refine radialLap_eq_zero hL (sq_nonneg _) fun h ↦ ?_
      have h3 : Real.exp (2 * L) < ‖z‖ ^ 2 := by
        rw [two_mul, Real.exp_add, sq]
        exact mul_lt_mul'' hz hz (Real.exp_pos _).le (Real.exp_pos _).le
      exact absurd h.2 (not_le.2 h3)
    have hint : ∀ f : ℂ → ℝ, Continuous f →
        Integrable fun z ↦ f z * radialLap L (‖z‖ ^ 2) := by
      intro f hf
      have h3 := hh.integrableOn.continuousOn_mul (g := f) (K := closedBall (0 : ℂ) (Real.exp L))
        hf.continuousOn (isCompact_closedBall _ _)
      exact h3.integrable_of_forall_notMem_eq_zero fun z hz ↦ by rw [hzero z hz, mul_zero]
    have h3 : Real.pi⁻¹ * ∫ z, l z * radialLap L (‖z‖ ^ 2) = 1 := by
      have h4 := integral_comp_norm_sub_sq 0
        (fun t ↦ Real.log (max 1 t) * radialLap L t)
      simp only [sub_zero, smul_eq_mul] at h4
      rw [hl, h4, integral_log_mul_radialLap hL, mul_one, inv_mul_cancel₀ hπ.ne']
    have h4 : |Real.pi⁻¹ * ∫ z, (V z - l z) * radialLap L (‖z‖ ^ 2)| ≤ B * (M / L) := by
      have h5 := integral_comp_norm_sub_sq 0 (fun t ↦ |radialLap L t|)
      simp only [sub_zero, smul_eq_mul] at h5
      have h6 : ‖∫ z, (V z - l z) * radialLap L (‖z‖ ^ 2)‖ ≤
          ∫ z : ℂ, B * |radialLap L (‖z‖ ^ 2)| := by
        refine norm_integral_le_of_norm_le (hh.abs.const_mul B) (ae_of_all _ fun z ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)
      rw [integral_const_mul, h5, Real.norm_eq_abs] at h6
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
      rw [abs_mul, abs_of_pos (inv_pos.2 hπ), inv_mul_le_iff₀ hπ]
      refine h6.trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (integral_abs_radialLap_le hL hM) hB0) hπ.le
    have h7 : m - 1 = Real.pi⁻¹ * ∫ z, (V z - l z) * radialLap L (‖z‖ ^ 2) := by
      simp only [sub_mul]
      rw [integral_sub (hint V hVc) (hint l hlc), mul_sub, h2, h3]
    rwa [h7]
  have hlim : Tendsto (fun L : ℝ ↦ B * (M / L)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul B
  have h0 : |m - 1| ≤ 0 := ge_of_tendsto hlim hbound
  have h1 : m = 1 := by
    rw [abs_nonpos_iff, sub_eq_zero] at h0
    exact h0
  rw [← ENNReal.toReal_eq_one_iff]
  exact h1

/-- A maximum principle: every disc centred off the droplet contains, on its boundary circle, a
point where `Q - Q̂` is large. -/
private lemma exists_sphere_lt_sub (hQ : IsAdmissible Q) {r₀ c ρ : ℝ} {z₂ : ℂ} (hc : 0 < c)
    (hρ : 0 < ρ) (hcd : ContDiffOn ℝ 3 (finitePart Q) (thickening (4 * r₀) (droplet Q)))
    (hb : ∀ z ∈ thickening (4 * r₀) (droplet Q), Q z ≠ ⊤ ∧ c ≤ lap Q z)
    (hthick : ∀ x ∈ closedBall z₂ ρ, x ∈ thickening (4 * r₀) (droplet Q))
    (hz₂S : z₂ ∉ droplet Q) : ∃ x, dist x z₂ = ρ ∧
      c / 2 * ρ ^ 2 < finitePart Q x - equilibriumPotential Q x := by
  set V := equilibriumPotential Q with hV
  set q := finitePart Q with hq
  set v : ℂ → ℝ := fun x ↦ q x - V x - c / 2 * ‖x - z₂‖ ^ 2 with hv
  have hqc : ContinuousOn v (closedBall z₂ ρ) := by
    have hVc : Continuous V := hQ.continuous_equilibriumPotential
    exact ((hcd.continuousOn.mono hthick).sub hVc.continuousOn).sub (by fun_prop)
  set Ω := ball z₂ ρ ∩ (droplet Q)ᶜ
  have hΩo : IsOpen Ω := isOpen_ball.inter hQ.isCompact_droplet.isClosed.isOpen_compl
  have hz₂Ω : z₂ ∈ Ω := ⟨mem_ball_self hρ, hz₂S⟩
  have hclos : closure Ω ⊆ closedBall z₂ ρ :=
    closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  obtain ⟨x, hx, hmax⟩ :=
    ((isCompact_closedBall z₂ ρ).of_isClosed_subset isClosed_closure hclos).exists_isMaxOn
      ⟨z₂, subset_closure hz₂Ω⟩ (hqc.mono hclos)
  have hvz₂ : 0 < v z₂ := by
    have hfin := (hb z₂ (hthick z₂ (mem_closedBall_self hρ.le))).1
    have h1 : V z₂ < q z₂ := by
      refine lt_of_le_of_ne (le_finitePart hQ hfin) fun h ↦ hz₂S ?_
      change Q z₂ = (V z₂ : WithTop ℝ)
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 hfin
      rw [h, hq, finitePart, ← hy, WithTop.untopD_coe]
    simp only [hv, sub_self, norm_zero]
    linarith
  have hvx : 0 < v x := hvz₂.trans_le (hmax (subset_closure hz₂Ω))
  have hxS : x ∉ droplet Q := fun h ↦ by
    have h1 : q x = V x := (finitePart_eq_of_mem x h).2
    have h2 : 0 ≤ c / 2 * ‖x - z₂‖ ^ 2 := by positivity
    simp only [hv, h1, sub_self] at hvx
    linarith
  have hxs : dist x z₂ = ρ := by
    refine le_antisymm (hclos hx) (not_lt.1 fun h ↦ ?_)
    have hxΩ : x ∈ Ω := ⟨h, hxS⟩
    have hmax' : IsLocalMax v x := by
      filter_upwards [hΩo.mem_nhds hxΩ] with y hy using hmax (subset_closure hy)
    have hxT := hthick x (hclos hx)
    have hq2 : ContDiffAt ℝ 2 q x :=
      (hcd.contDiffAt (isOpen_thickening.mem_nhds hxT)).of_le (by norm_num)
    have hVh := hQ.harmonicOnNhd_equilibriumPotential x hxS
    rw [← hV] at hVh
    have hn : ContDiffAt ℝ 2 (fun y ↦ c / 2 * ‖y - z₂‖ ^ 2) x :=
      contDiffAt_const.mul ((contDiff_norm_sq ℝ).comp
        (contDiff_id.sub contDiff_const)).contDiffAt
    have hqV : ContDiffAt ℝ 2 (fun y ↦ q y - V y) x := hq2.sub hVh.1
    have hdd : ddbar v x = lap Q x - c / 2 := by
      have h1 : ddbar (fun y ↦ c / 2 * ‖y - z₂‖ ^ 2) x = c / 2 := by
        rw [ddbar_comp_sub (fun y ↦ c / 2 * ‖y‖ ^ 2), ddbar_const_mul_norm_sq]
      rw [hv, ddbar_sub hqV hn, ddbar_sub hq2 hVh.1, hVh.ddbar_eq_zero, h1, sub_zero, hq, lap]
    have h2 : ContDiffAt ℝ 2 v x := hqV.sub hn
    have h3 := fderiv_fderiv_apply_le_of_isLocalMax h2 hmax' 1
    have h4 := fderiv_fderiv_apply_le_of_isLocalMax h2 hmax' Complex.I
    rw [ddbar_eq_fderiv_fderiv] at hdd
    linarith [(hb x hxT).2]
  refine ⟨x, hxs, ?_⟩
  rw [hv] at hvx
  simp only [← dist_eq_norm, hxs] at hvx
  linarith

/-- `Q - Q̂` is at most quadratic in the distance to a point of the droplet. -/
private lemma sub_le_mul_dist_sq (hQ : IsAdmissible Q) {r₀ M : ℝ} {L : NNReal} (hM : 0 ≤ M)
    (hr₀ : 0 < r₀) (hcd : ContDiffOn ℝ 3 (finitePart Q) (thickening (4 * r₀) (droplet Q)))
    (hb : ∀ z ∈ thickening (4 * r₀) (droplet Q), Q z ≠ ⊤)
    (hlip : ∀ y ∈ droplet Q, ∀ a ∈ closedBall y r₀,
      ‖fderiv ℝ (finitePart Q) a - fderiv ℝ (finitePart Q) y‖ ≤ M * ‖a - y‖)
    (hL : LipschitzWith L (fderiv ℝ (equilibriumPotential Q))) {x y : ℂ} (hyS : y ∈ droplet Q)
    (hxy : dist x y ≤ r₀) :
    finitePart Q x - equilibriumPotential Q x ≤ (M + L) * dist x y ^ 2 := by
  set V := equilibriumPotential Q
  set q := finitePart Q
  have hVd : Differentiable ℝ V := hQ.exists_lipschitzWith_fderiv.1
  have hmem : ∀ a ∈ closedBall y (dist x y), a ∈ thickening (4 * r₀) (droplet Q) := fun a ha ↦
    mem_thickening_of_dist_lt hyS (by
      rw [mem_closedBall] at ha
      linarith)
  have hqd : ∀ a ∈ closedBall y (dist x y), DifferentiableAt ℝ q a := fun a ha ↦
    (hcd.differentiableOn (by norm_num)).differentiableAt
      (isOpen_thickening.mem_nhds (hmem a ha))
  have hy0 : fderiv ℝ q y = fderiv ℝ V y := by
    have hmin : IsLocalMin (fun a ↦ q a - V a) y := by
      filter_upwards [isOpen_thickening.mem_nhds
        (self_subset_thickening (show (0 : ℝ) < 4 * r₀ by positivity) _ hyS)] with a ha
      have h0 : q y = V y := (finitePart_eq_of_mem y hyS).2
      rw [h0, sub_self]
      exact sub_nonneg.2 (le_finitePart hQ (hb a ha))
    have h1 := hmin.fderiv_eq_zero
    rwa [fderiv_fun_sub (hqd y (mem_closedBall_self dist_nonneg)) (hVd y), sub_eq_zero] at h1
  have h1 := (convex_closedBall y (dist x y)).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := fun a ↦ q a - V a) (φ := 0) (C := (M + L) * dist x y) (x := y) (y := x)
    (fun a ha ↦ (hqd a ha).sub (hVd a)) (fun a ha ↦ by
      rw [sub_zero, fderiv_fun_sub (hqd a ha) (hVd a)]
      have h2 := hlip y hyS a (closedBall_subset_closedBall hxy ha)
      have h3 := hL.norm_sub_le a y
      rw [mem_closedBall, dist_eq_norm] at ha
      calc ‖fderiv ℝ q a - fderiv ℝ V a‖
          = ‖(fderiv ℝ q a - fderiv ℝ q y) - (fderiv ℝ V a - fderiv ℝ V y)‖ := by
            rw [hy0, sub_sub_sub_cancel_right]
        _ ≤ M * ‖a - y‖ + L * ‖a - y‖ := (norm_sub_le _ _).trans (add_le_add h2 h3)
        _ ≤ (M + L) * dist x y := by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_left ha (add_nonneg hM L.coe_nonneg))
    (mem_closedBall_self dist_nonneg) (by rw [mem_closedBall])
  have h4 : q y = V y := (finitePart_eq_of_mem y hyS).2
  rw [h4, sub_self, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs, ← dist_eq_norm x y] at h1
  rw [sq, ← mul_assoc]
  exact (le_abs_self _).trans h1

/-- The boundary of the droplet has area zero. -/
theorem volume_droplet_diff_interior (hQ : IsAdmissible Q) :
    volume (droplet Q \ interior (droplet Q)) = 0 := by
  have hS : MeasurableSet (droplet Q) := hQ.isCompact_droplet.measurableSet
  have hdens := (ae_restrict_iff' hS).1
    (Besicovitch.ae_tendsto_measure_inter_div volume (droplet Q))
  refine measure_mono_null (t := {z | ¬(z ∈ droplet Q →
    Tendsto (fun r ↦ volume (droplet Q ∩ closedBall z r) / volume (closedBall z r))
      (𝓝[>] 0) (𝓝 1))}) (fun z hz hd ↦ ?_) (ae_iff.1 hdens)
  obtain ⟨hzS, hzi⟩ := hz
  set V := equilibriumPotential Q with hV
  set q := finitePart Q with hq
  obtain ⟨r₀, c, M, hr₀, hc, hM, hcd, hb, hlip⟩ := exists_near hQ
  obtain ⟨hVd, L, hL⟩ := hQ.exists_lipschitzWith_fderiv
  rw [← hV] at hVd hL
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  set ε := min (1 / 4) (c / (8 * (M + L + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεc : (M + L) * ε ^ 2 < c / 8 := by
    have h1 : ε * (8 * (M + L + 1)) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [add_nonneg hM hL0]
  obtain ⟨r, hr, hr0, hrr⟩ := ((eventually_inter_ball_nonempty (hd hzS) hε0
    (hε4.trans (by norm_num))).and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Iio_mem_nhds hr₀)))).exists
  replace hr0 : 0 < r := hr0
  replace hrr : r < r₀ := hrr
  obtain ⟨z₂, hz₂S, hz₂⟩ : ∃ z₂ ∉ droplet Q, dist z₂ z < r / 4 := by
    by_contra h
    push Not at h
    refine hzi (mem_interior.2 ⟨ball z (r / 4), fun w hw ↦ ?_, isOpen_ball,
      mem_ball_self (by positivity)⟩)
    by_contra hw'
    exact (h w hw').not_gt (mem_ball.1 hw)
  have hthick : ∀ x ∈ closedBall z₂ (r / 2), x ∈ thickening (4 * r₀) (droplet Q) := by
    intro x hx
    refine mem_thickening_of_dist_lt hzS ?_
    have := dist_triangle x z₂ z
    rw [mem_closedBall] at hx
    linarith
  obtain ⟨x, hxs, h1⟩ := exists_sphere_lt_sub hQ hc (by positivity : 0 < r / 2) hcd hb hthick hz₂S
  have hdist : dist x z ≤ 3 / 4 * r := by
    have := dist_triangle x z₂ z
    linarith
  have hsub : ball x (ε * r) ⊆ closedBall z r := fun y hy ↦ by
    rw [mem_ball] at hy
    rw [mem_closedBall]
    have := dist_triangle y x z
    have : ε * r ≤ 1 / 4 * r := mul_le_mul_of_nonneg_right hε4 hr0.le
    linarith
  obtain ⟨y, hyS, hy⟩ := hr x hsub
  rw [mem_ball, dist_comm] at hy
  have hεr : ε * r ≤ r₀ :=
    (mul_le_of_le_one_left hr0.le (hε4.trans (by norm_num))).trans hrr.le
  have hupper := sub_le_mul_dist_sq hQ hM hr₀ hcd (fun a ha ↦ (hb a ha).1) hlip hL hyS
    (show dist x y ≤ r₀ by linarith)
  rw [← hV, ← hq] at hupper
  replace h1 : c / 8 * r ^ 2 < q x - V x := by linarith
  have h2 : (M + L) * dist x y ^ 2 ≤ (M + L) * ε ^ 2 * r ^ 2 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy.le 2) (add_nonneg hM hL0)
  have h3 := mul_lt_mul_of_pos_right hεc (pow_pos hr0 2)
  linarith

end IsAdmissible

end WeightedFekete

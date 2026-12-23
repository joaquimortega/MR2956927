/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Local
import AnalysisToolkit.Complex.Wirtinger.Laplacian
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The Ginibre potential: droplet, correlation kernel and off-diagonal damping

`Q(z) = |z|²` (Sections 1.3, 8.2 and 8.4). The asymptotic formulas of Szegő and of Bleher and
Mallison, which the paper quotes for Proposition 8.7, are not needed: summation by parts is enough.

## Implementation notes

* The weights `e^{-t} t^k / k!` (Remark 8.4 and the part of the norm on the disc) are bounded from
  below through `k! ≤ e √k (k/e)^k`, which gives `exp(-(t-k)²/t) / (e √k)`. No compactness argument
  is needed for small `t`: one term of the sum is enough there.
* In Proposition 8.7 the bound `|𝐊ₜ| ≤ t` holds on the whole plane, and no separate argument for
  small `t` is needed.
* In `lemma8_10` the point `z w̄ = 1`, where the second term of the right side is `0` by the
  convention on division, is treated separately: there `|𝐊ₜ| ≤ t e^{-t|z-w|²/2}`.
-/

public section

open MeasureTheory Metric Set Filter AnalysisToolkit Module
open scoped ComplexConjugate Topology Nat

namespace WeightedFekete

/-- The finite part of the Ginibre potential is `|z|²`. -/
private lemma finitePart_ginibre : finitePart ginibre = fun z ↦ ‖z‖ ^ 2 := (rfl)

/-- The Ginibre potential as an element of `WithTop ℝ`. -/
private lemma ginibre_apply (z : ℂ) : ginibre z = ((‖z‖ ^ 2 : ℝ) : WithTop ℝ) := (rfl)

/-! ### The droplet -/

/-- A subharmonic minorant of the Ginibre potential is at most `|z|²`. -/
private lemma le_norm_sq_of_mem {u : ℂ → ℝ} (hu : u ∈ subharmonicMinorants ginibre) (z : ℂ) :
    u z ≤ ‖z‖ ^ 2 :=
  WithTop.coe_le_coe.1 (hu.2.2 z)

/-- The zero function is a subharmonic minorant of the Ginibre potential. -/
private lemma zero_mem_subharmonicMinorants_ginibre :
    (fun _ ↦ 0) ∈ subharmonicMinorants ginibre :=
  ⟨isSubharmonic_const 0, ⟨0, fun _ ↦ by simpa using Real.posLog_nonneg⟩,
    fun z ↦ WithTop.coe_le_coe.2 (sq_nonneg ‖z‖)⟩

/-- A point is in the droplet if and only if `Q̂(z) = |z|²`. -/
private lemma mem_droplet_ginibre_iff (z : ℂ) :
    z ∈ droplet ginibre ↔ equilibriumPotential ginibre z = ‖z‖ ^ 2 := by
  change ginibre z = _ ↔ _
  rw [ginibre_apply, WithTop.coe_eq_coe, eq_comm]

/-- `Q̂ ≤ |z|²`. -/
private lemma equilibriumPotential_ginibre_le (z : ℂ) :
    equilibriumPotential ginibre z ≤ ‖z‖ ^ 2 := by
  refine csSup_le (Set.Nonempty.image _ ⟨_, zero_mem_subharmonicMinorants_ginibre⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact le_norm_sq_of_mem hu z

/-- Every subharmonic minorant is at most `Q̂`. -/
private lemma le_equilibriumPotential_ginibre {u : ℂ → ℝ}
    (hu : u ∈ subharmonicMinorants ginibre) (z : ℂ) : u z ≤ equilibriumPotential ginibre z := by
  refine le_csSup ⟨‖z‖ ^ 2, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  exact le_norm_sq_of_mem hv z

/-- For `0 < |z₀| ≤ 1` some subharmonic minorant equals `|z|²` at `z₀`. -/
private lemma exists_minorant_touching {z₀ : ℂ} (h1 : ‖z₀‖ ≤ 1) (h0 : z₀ ≠ 0) :
    ∃ u ∈ subharmonicMinorants ginibre, u z₀ = ‖z₀‖ ^ 2 := by
  have ha : 0 < ‖z₀‖ ^ 2 := by positivity
  have ha1 : ‖z₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
  generalize hgen : ‖z₀‖ ^ 2 = a at ha ha1 ⊢
  set ε := a * Real.exp (-1) with hε_def
  have hε : 0 < ε := by positivity
  have hεa : ε ≤ a := mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.2 (by norm_num))
  have hlogε : Real.log ε = Real.log a - 1 := by
    rw [hε_def, Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine ⟨fun z ↦ a * Real.log (max (‖z‖ ^ 2) ε) + (a - a * Real.log a), ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using isSubharmonic_log_max Polynomial.X ha.le hε (a - a * Real.log a)
  · refine ⟨a - a * Real.log a, fun z ↦ ?_⟩
    have h2 : Real.log (max (‖z‖ ^ 2) ε) ≤ Real.posLog (‖z‖ ^ 2) := by
      rw [Real.posLog_eq_log_max_one (sq_nonneg _)]
      exact Real.log_le_log (lt_max_of_lt_right hε)
        (max_le (le_max_right _ _) (le_max_of_le_left (hεa.trans ha1)))
    have h3 : a * Real.log (max (‖z‖ ^ 2) ε) ≤ Real.posLog (‖z‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left h2 ha.le).trans
        (mul_le_of_le_one_left Real.posLog_nonneg ha1)
    change _ + _ ≤ _
    linarith
  · intro z
    refine WithTop.coe_le_coe.2 ?_
    change a * Real.log (max (‖z‖ ^ 2) ε) + (a - a * Real.log a) ≤ ‖z‖ ^ 2
    rcases le_total ε (‖z‖ ^ 2) with h | h
    · rw [max_eq_left h]
      have hx : 0 < ‖z‖ ^ 2 := hε.trans_le h
      have h4 := Real.log_le_sub_one_of_pos (div_pos hx ha)
      rw [Real.log_div hx.ne' ha.ne'] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 ha.le
      have h6 : a * (‖z‖ ^ 2 / a - 1) = ‖z‖ ^ 2 - a := by field_simp
      linarith
    · rw [max_eq_right h, hlogε]
      nlinarith [sq_nonneg ‖z‖]
  · change a * Real.log (max (‖z₀‖ ^ 2) ε) + (a - a * Real.log a) = a
    rw [hgen, max_eq_left hεa]
    ring
/-- The droplet of the Ginibre potential is the closed unit disc. -/
theorem droplet_ginibre : droplet ginibre = closedBall 0 1 := by
  ext z
  rw [mem_droplet_ginibre_iff, mem_closedBall_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (equilibriumPotential_ginibre_le z) ?_⟩
  · by_contra hz
    push Not at hz
    have ha : 1 < ‖z‖ ^ 2 := one_lt_pow₀ hz two_ne_zero
    have hle : equilibriumPotential ginibre z ≤ 1 + Real.log (‖z‖ ^ 2) := by
      refine csSup_le (Set.Nonempty.image _ ⟨_, zero_mem_subharmonicMinorants_ginibre⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      have := hu.1.le_add_log hu.2.1.choose_spec (a := 0) (r := 1) (M := 1) one_pos
        (fun w hw ↦ by
          have h1 := le_norm_sq_of_mem hu w
          rw [mem_sphere_zero_iff_norm] at hw
          simpa [hw] using h1) (z := z) (by simpa using hz.le)
      simpa using this
    have := Real.log_lt_sub_one_of_pos (zero_lt_one.trans ha) ha.ne'
    linarith
  · rcases eq_or_ne z 0 with rfl | h0
    · simpa using le_equilibriumPotential_ginibre zero_mem_subharmonicMinorants_ginibre 0
    · obtain ⟨u, hu, huz⟩ := exists_minorant_touching h h0
      exact huz ▸ le_equilibriumPotential_ginibre hu z

/-- `Δ|z|² = 1`. -/
theorem lap_ginibre (z : ℂ) : lap ginibre z = 1 := by
  rw [lap, finitePart_ginibre]
  simpa using ddbar_const_mul_norm_sq 1 z

/-- The Ginibre potential satisfies the standing assumptions. -/
theorem isAdmissible_ginibre : IsAdmissible ginibre := by
  refine ⟨?_, ⟨0, WithTop.coe_ne_top⟩, fun A ↦ ?_, univ, isOpen_univ, subset_univ _,
    fun z _ ↦ WithTop.coe_ne_top, ?_, fun z _ ↦ ?_⟩
  · exact (WithTop.continuous_coe.comp (continuous_norm.pow 2)).lowerSemicontinuous
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max 1 (2 * |A|))] with z hz
    refine WithTop.coe_le_coe.2 ?_
    have h1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have h2 : 2 * |A| ≤ ‖z‖ := (le_max_right _ _).trans hz
    have h3 : Real.log ‖z‖ ≤ ‖z‖ := Real.log_le_self (norm_nonneg z)
    have h4 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg h1
    rw [Real.log_pow, Nat.cast_ofNat]
    calc A * (2 * Real.log ‖z‖) ≤ |A| * (2 * Real.log ‖z‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
      _ = 2 * |A| * Real.log ‖z‖ := by ring
      _ ≤ ‖z‖ * ‖z‖ := mul_le_mul h2 h3 h4 (norm_nonneg z)
      _ = ‖z‖ ^ 2 := by ring
  · rw [finitePart_ginibre]
    exact (contDiff_norm_sq ℂ).contDiffOn
  · rw [lap_ginibre]
    exact one_pos

/-! ### Moments and weighted polynomials -/

/-- `∫₀^∞ e^{-tx} x^k dx = k! / t^{k+1}`. -/
private lemma integral_Ioi_exp_mul_pow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(t * x)) * x ^ k = k ! / t ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (by positivity) ht
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_add_one, Real.rpow_natCast, one_div_pow] at h
  simp only [mul_comm (Real.exp _)]
  rw [h]
  ring

/-- `∫₀¹ e^{-tx} x^k dx` as an incomplete Gamma integral on `(0, t)`. -/
private lemma integral_Ioo_exp_mul_pow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, Real.exp (-(t * x)) * x ^ k =
      (∫ x in (0 : ℝ)..t, Real.exp (-x) * x ^ k) / t ^ (k + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ Real.exp (-x) * x ^ k) (a := 0) (b := 1) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul, mul_pow, mul_left_comm (Real.exp _)] at h
  rw [intervalIntegral.integral_const_mul] at h
  rw [eq_div_iff (pow_ne_zero _ ht.ne'), pow_succ, ← mul_assoc, mul_comm _ (t ^ k), h]
  field_simp

/-- The Gaussian moments: the monomials are orthogonal on the plane. -/
private lemma integral_moment {t : ℝ} (ht : 0 < t) (a b : ℕ) :
    ∫ z : ℂ, (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ a * conj z ^ b =
      if a = b then ((Real.pi * (a ! / t ^ (a + 1)) : ℝ) : ℂ) else 0 := by
  rw [TauCeti.integral_fun_sq_norm_mul_pow_mul_conj_pow
    (fun x ↦ (Real.exp (-(t * x)) : ℂ)) a b]
  split_ifs
  · rw [← integral_Ioi_exp_mul_pow ht, Complex.ofReal_mul, ← integral_complex_ofReal]
    push_cast
    rfl
  · rfl

/-- The Gaussian moments on the unit disc: the monomials are orthogonal there too. -/
private lemma setIntegral_moment {t : ℝ} (ht : 0 < t) (a b : ℕ) :
    ∫ z in closedBall (0 : ℂ) 1, (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ a * conj z ^ b =
      if a = b then
        ((Real.pi * ((∫ x in (0 : ℝ)..t, Real.exp (-x) * x ^ a) / t ^ (a + 1)) : ℝ) : ℂ)
      else 0 := by
  have hae : closedBall (0 : ℂ) 1 =ᵐ[volume] ball (0 : ℂ) 1 := by
    refine (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
    rw [Measure.addHaar_closedBall_eq_addHaar_ball]
  rw [setIntegral_congr_set hae, TauCeti.setIntegral_ball_fun_sq_norm_mul_pow_mul_conj_pow
    (fun x ↦ (Real.exp (-(t * x)) : ℂ)) a b zero_le_one, one_pow]
  split_ifs
  · rw [← integral_Ioo_exp_mul_pow ht, Complex.ofReal_mul, ← integral_complex_ofReal]
    push_cast
    rfl
  · rfl

/-- `e^{-t|z|²} |z|^{2k}` is integrable. -/
private lemma integrable_exp_mul_norm_pow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable fun z : ℂ ↦ Real.exp (-(t * ‖z‖ ^ 2)) * ‖z‖ ^ (2 * k) := by
  have h : Integrable fun z : ℂ ↦ (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ k * conj z ^ k := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_moment ht, ite_eq_left rfl, Complex.ofReal_ne_zero]
    positivity
  refine h.norm.congr (.of_forall fun z ↦ ?_)
  beta_reduce
  rw [norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, two_mul, pow_add, mul_assoc]

/-- The integrands of the Gaussian moments are integrable. -/
private lemma integrable_moment {t : ℝ} (ht : 0 < t) (a b : ℕ) :
    Integrable fun z : ℂ ↦ (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ a * conj z ^ b := by
  refine ((integrable_exp_mul_norm_pow ht a).add (integrable_exp_mul_norm_pow ht b)).mono'
    (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, Pi.add_apply, ← mul_add,
    mul_comm 2 a, mul_comm 2 b, pow_mul, pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  nlinarith [sq_nonneg (‖z‖ ^ a - ‖z‖ ^ b), pow_nonneg (norm_nonneg z) a,
    pow_nonneg (norm_nonneg z) b]

/-- The map `p ↦ p e^{-t|z|²/2}`. -/
private noncomputable def weighting (t : ℝ) : Polynomial ℂ →ₗ[ℂ] ℂ → ℂ where
  toFun p z := p.eval z * (expWeight ginibre (t / 2) z : ℂ)
  map_add' p q := by ext z; simp [add_mul]
  map_smul' c p := by ext z; simp [mul_assoc]

/-- The space `H̃ₜ` of the Ginibre potential is the image of `weighting`. -/
private lemma weightedPoly_ginibre (t : ℝ) :
    weightedPoly ginibre t = (Polynomial.degreeLT ℂ ⌈t⌉₊).map (weighting t) := (rfl)

/-- `weighting t p` at a point, with the weight written as an exponential. -/
private lemma weighting_apply (t : ℝ) (p : Polynomial ℂ) (z : ℂ) :
    weighting t p z = p.eval z * (Real.exp (-(t / 2 * ‖z‖ ^ 2)) : ℂ) := by
  have h : expWeight ginibre (t / 2) z = Real.exp (-(t / 2 * ‖z‖ ^ 2)) :=
    ite_eq_right WithTop.coe_ne_top
  rw [← h]
  rfl

/-- The expansion of `|p(z)|² e^{-t|z|²}` in monomials. -/
private lemma norm_sq_weighting (t : ℝ) {p : Polynomial ℂ} {N : ℕ} (hp : p.natDegree < N) (z : ℂ) :
    ((‖weighting t p z‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      p.coeff j * conj (p.coeff k) *
        ((Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ j * conj z ^ k) := by
  have he : (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) =
      (Real.exp (-(t / 2 * ‖z‖ ^ 2)) : ℂ) * (Real.exp (-(t / 2 * ‖z‖ ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  rw [Complex.ofReal_pow, ← Complex.mul_conj', weighting_apply, map_mul, Complex.conj_ofReal,
    Polynomial.eval_eq_sum_range' hp, map_sum, mul_mul_mul_comm, Finset.sum_mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [he, map_mul, map_pow]
  ring

/-- The norm of a weighted polynomial on a set on which the monomials are orthogonal. -/
private lemma setIntegral_norm_sq_weighting {t : ℝ} (ht : 0 < t) {D : Set ℂ} {m : ℕ → ℝ}
    (hm : ∀ a b, ∫ z in D, (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ a * conj z ^ b =
      if a = b then ((Real.pi * m a : ℝ) : ℂ) else 0)
    {p : Polynomial ℂ} {N : ℕ} (hp : p.natDegree < N) :
    ∫ z in D, ‖weighting t p z‖ ^ 2 ∂areaMeasure =
      ∑ k ∈ Finset.range N, ‖p.coeff k‖ ^ 2 * m k := by
  have hint (j k : ℕ) : Integrable (fun z : ℂ ↦ p.coeff j * conj (p.coeff k) *
      ((Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ j * conj z ^ k)) (volume.restrict D) :=
    ((integrable_moment ht j k).const_mul _).restrict
  have h : ((∫ z in D, ‖weighting t p z‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi * ∑ k ∈ Finset.range N, ‖p.coeff k‖ ^ 2 * m k : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [norm_sq_weighting t hp]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k,
      Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint j k]
    simp only [integral_const_mul, hm, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hj, Complex.mul_conj']
    push_cast
    ring
  rw [areaMeasure, Measure.restrict_smul, integral_smul_measure, Complex.ofReal_inj.1 h,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- A polynomial of `degreeLT N`, `N > 0`, has `natDegree < N`. -/
private lemma natDegree_lt_of_mem_degreeLT {N : ℕ} (hN : 0 < N) {p : Polynomial ℂ}
    (hp : p ∈ Polynomial.degreeLT ℂ N) : p.natDegree < N := by
  rcases eq_or_ne p 0 with rfl | h0
  · simpa using hN
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 (Polynomial.mem_degreeLT.1 hp)

/-- The map `weighting t` is injective. -/
private lemma weighting_injective (t : ℝ) : Function.Injective (weighting t) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ Polynomial.funext fun z ↦ ?_
  have h := congrFun hp z
  rw [weighting_apply, Pi.zero_apply, mul_eq_zero] at h
  rw [Polynomial.eval_zero]
  exact h.resolve_right (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

/-- The weighted monomials form a basis of `H̃ₜ`. -/
private lemma exists_monomial_basis (t : ℝ) :
    ∃ b : Basis (Fin ⌈t⌉₊) ℂ (weightedPoly ginibre t),
      ∀ k, (b k : ℂ → ℂ) = weighting t (Polynomial.X ^ (k : ℕ)) := by
  set v : Fin ⌈t⌉₊ → Polynomial ℂ := fun k ↦ Polynomial.X ^ (k : ℕ) with hv
  have hli : LinearIndependent ℂ v := by
    have h := (Polynomial.basisMonomials ℂ).linearIndependent.comp
      (fun k : Fin ⌈t⌉₊ ↦ (k : ℕ)) Fin.val_injective
    simpa [Function.comp_def, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
      using h
  have hli' := hli.map' (weighting t) (LinearMap.ker_eq_bot.2 (weighting_injective t))
  have hspan : Submodule.span ℂ (range (weighting t ∘ v)) = weightedPoly ginibre t := by
    rw [weightedPoly_ginibre, range_comp, ← Submodule.map_span, Polynomial.degreeLT_eq_span_X_pow]
    congr 2
    ext p
    simp [hv, Fin.exists_iff]
  refine ⟨(Basis.span hli').map (LinearEquiv.ofEq _ _ hspan), fun k ↦ ?_⟩
  rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  rfl

/-- The inner products of multiples of weighted monomials. -/
private lemma ip_weighting {t : ℝ} (ht : 0 < t) (c d : ℝ) (j k : ℕ) :
    ip areaMeasure ((c : ℂ) • weighting t (Polynomial.X ^ j))
      ((d : ℂ) • weighting t (Polynomial.X ^ k)) =
      if j = k then ((c * d * (j ! / t ^ (j + 1)) : ℝ) : ℂ) else 0 := by
  have h (z : ℂ) : ((c : ℂ) • weighting t (Polynomial.X ^ j)) z *
      conj (((d : ℂ) • weighting t (Polynomial.X ^ k)) z) =
      ((c * d : ℝ) : ℂ) * ((Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) * z ^ j * conj z ^ k) := by
    have he : (Real.exp (-(t * ‖z‖ ^ 2)) : ℂ) =
        (Real.exp (-(t / 2 * ‖z‖ ^ 2)) : ℂ) * (Real.exp (-(t / 2 * ‖z‖ ^ 2)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf
    simp only [Pi.smul_apply, smul_eq_mul, weighting_apply, Polynomial.eval_pow,
      Polynomial.eval_X, map_mul, map_pow, Complex.conj_ofReal]
    rw [he, Complex.ofReal_mul]
    ring
  simp only [ip, h]
  rw [integral_const_mul, areaMeasure, integral_smul_measure, integral_moment ht,
    ENNReal.toReal_ofReal (by positivity)]
  split_ifs
  · rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      inv_mul_cancel_left₀ Real.pi_ne_zero]
  · simp

/-- `𝐊ₜ(z, w) = t s(t z w̄) e^{-t(|z|² + |w|²)/2}`, where `s` is the partial sum of the exponential
series with the powers `< t`. -/
theorem corrKernel_ginibre {t : ℝ} (ht : 0 < t) (z w : ℂ) : corrKernel ginibre t z w =
    t * (∑ k ∈ Finset.range ⌈t⌉₊, (t * (z * conj w)) ^ k / (k.factorial : ℂ)) *
      Complex.exp (-(t * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) := by
  obtain ⟨b₀, hb₀⟩ := exists_monomial_basis t
  set c : ℕ → ℝ := fun k ↦ √(t ^ (k + 1) / k !)
  have hcpos (k : ℕ) : 0 < c k := Real.sqrt_pos.2 (by positivity)
  have hcsq (k : ℕ) : c k * c k = t ^ (k + 1) / k ! := Real.mul_self_sqrt (by positivity)
  have hH := isAdmissible_ginibre.isL2Space_weightedPoly ht
  have hN : ⌈t⌉₊ = finrank ℂ (weightedPoly ginibre t) := by
    rw [finrank_eq_card_basis b₀, Fintype.card_fin]
  set b := (b₀.unitsSMul fun k ↦ Units.mk0 (c k : ℂ)
    (Complex.ofReal_ne_zero.2 (hcpos k).ne')).reindex (finCongr hN) with hb
  have hbval (i) : (b i : ℂ → ℂ) = (c ((finCongr hN).symm i) : ℂ) •
      weighting t (Polynomial.X ^ ((finCongr hN).symm i : ℕ)) := by
    rw [hb, Basis.reindex_apply, Basis.unitsSMul_apply, ← hb₀]
    rfl
  have honb : IsONB areaMeasure (weightedPoly ginibre t) b := by
    intro i j
    rw [hbval, hbval, ip_weighting ht]
    have hij : ((finCongr hN).symm i : ℕ) = ((finCongr hN).symm j : ℕ) ↔ i = j := by
      rw [Fin.val_inj, (finCongr hN).symm.injective.eq_iff]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, hcsq]
      norm_cast
      field_simp
    · rw [ite_eq_right (mt hij.1 h), ite_eq_right h]
  rw [corrKernel, hH.kernel_eq_sum honb, ← Equiv.sum_comp (finCongr hN),
    Finset.mul_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have he : Complex.exp (-(t * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) =
      (Real.exp (-(t / 2 * ‖z‖ ^ 2)) : ℂ) * (Real.exp (-(t / 2 * ‖w‖ ^ 2)) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have hc2 : (c k : ℂ) * (c k : ℂ) = (t : ℂ) ^ (k + 1 : ℕ) / (k ! : ℕ) := by
    rw [← Complex.ofReal_mul, hcsq]
    push_cast
    rfl
  simp only [hbval, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, weighting_apply,
    Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, Complex.conj_ofReal]
  rw [he, mul_pow, mul_pow]
  linear_combination (z ^ (k : ℕ) * conj w ^ (k : ℕ) *
    (Real.exp (-(t / 2 * ‖z‖ ^ 2)) : ℂ) * (Real.exp (-(t / 2 * ‖w‖ ^ 2)) : ℂ)) * hc2

/-! ### The Poisson weights -/

/-- The derivative of `e^{-z} ∑_{k ≤ m} z^k / k!` is `-e^{-z} z^m / m!`. -/
theorem hasDerivAt_exp_neg_mul_sum_range (m : ℕ) (x : ℂ) :
    HasDerivAt (fun x : ℂ ↦ Complex.exp (-x) * ∑ k ∈ Finset.range (m + 1), x ^ k / (k ! : ℂ))
      (-(Complex.exp (-x) * (x ^ m / (m ! : ℂ)))) x := by
  have he : HasDerivAt (fun x : ℂ ↦ Complex.exp (-x)) (-Complex.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).cexp
  induction m with
  | zero => simpa using he
  | succ m ih =>
    have h1 : HasDerivAt (fun x : ℂ ↦ x ^ (m + 1) / ((m + 1)! : ℂ)) (x ^ m / (m ! : ℂ)) x := by
      refine ((hasDerivAt_pow (m + 1) x).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel,
        mul_div_mul_left _ _ (by positivity)]
    have h2 := ih.add (he.mul h1)
    refine (h2.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_deriv (by ring)
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_range_succ _ (m + 1), mul_add]

/-- The real form of `hasDerivAt_exp_neg_mul_sum_range`. -/
private lemma hasDerivAt_expTail (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * ∑ j ∈ Finset.range (n + 1), x ^ j / j !)
      (-(Real.exp (-x) * (x ^ n / n !))) x := by
  have h := (hasDerivAt_exp_neg_mul_sum_range n (x : ℂ)).real_of_complex
  have e (y : ℝ) : Complex.exp (-(y : ℂ)) * ∑ k ∈ Finset.range (n + 1), (y : ℂ) ^ k / (k ! : ℂ) =
      ((Real.exp (-y) * ∑ k ∈ Finset.range (n + 1), y ^ k / k ! : ℝ) : ℂ) := by
    push_cast
    rfl
  have e' : -(Complex.exp (-(x : ℂ)) * ((x : ℂ) ^ n / (n ! : ℂ))) =
      ((-(Real.exp (-x) * (x ^ n / n !)) : ℝ) : ℂ) := by
    push_cast
    rfl
  simpa only [e, e', Complex.ofReal_re] using h

/-- `e^{-x} ∑_{j ≤ n} x^j/j!` is antitone on `[0, ∞)`. -/
private lemma antitoneOn_expTail (n : ℕ) :
    Antitone fun x : Ici (0 : ℝ) ↦
      Real.exp (-x) * ∑ j ∈ Finset.range (n + 1), (x : ℝ) ^ j / j ! := by
  have h : AntitoneOn (fun x : ℝ ↦ Real.exp (-x) * ∑ j ∈ Finset.range (n + 1), x ^ j / j !)
      (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x _ ↦ (hasDerivAt_expTail n x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_expTail n x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    have : 0 ≤ Real.exp (-x) * (x ^ n / n !) := by positivity
    linarith
  exact fun a b hab ↦ h a.property b.property hab

/-- The incomplete Gamma integral as `n!` times the tail of the exponential series. -/
private lemma integral_exp_mul_pow_eq (n : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, Real.exp (-x) * x ^ n =
      n ! * (1 - Real.exp (-t) * ∑ j ∈ Finset.range (n + 1), t ^ j / j !) := by
  have h : ∫ x in (0 : ℝ)..t, -(Real.exp (-x) * (x ^ n / n !)) =
      Real.exp (-t) * (∑ j ∈ Finset.range (n + 1), t ^ j / j !) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_expTail n x)
      ((by fun_prop : Continuous fun x : ℝ ↦ -(Real.exp (-x) * (x ^ n / n !))).intervalIntegrable
        _ _)]
    simp [Finset.sum_range_succ', zero_pow]
  rw [intervalIntegral.integral_neg] at h
  simp only [← mul_div_assoc, intervalIntegral.integral_div] at h
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  field_simp at h ⊢
  linear_combination -h

/-- A lower bound for the weight `e^{-x} x^k / k!` near its mean, by Stirling's formula. -/
private lemma exp_div_le_poisson {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : k ≠ 0) :
    Real.exp (-((x - k) ^ 2 / x)) / (Real.exp 1 * √k) ≤ Real.exp (-x) * (x ^ k / k !) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  set k := n + 1
  have hk0 : (0 : ℝ) < k := by positivity
  have hfac : (k ! : ℝ) ≤ Real.exp 1 * √k * (k / Real.exp 1) ^ k := by
    have h : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 :=
      Stirling.stirlingSeq'_antitone (Nat.zero_le n)
    rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq,
      div_le_iff₀ (by positivity)] at h
    refine h.trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hlog : k - k ^ 2 / x ≤ k * Real.log (x / k) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hk0)
    rw [inv_div] at h
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h hk0.le)
    ring
  have hexp : Real.exp (-((x - k) ^ 2 / x)) ≤ Real.exp (-x) * (x / k) ^ k * Real.exp 1 ^ k := by
    rw [← Real.exp_log (div_pos hx hk0), ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, mul_one]
    have : -((x - k) ^ 2 / x) = -x + (k - k ^ 2 / x) + k := by field_simp; ring
    linarith
  rw [div_le_iff₀ (by positivity)]
  refine hexp.trans ?_
  have h1 : (x / k) ^ k * Real.exp 1 ^ k = x ^ k / (k / Real.exp 1) ^ k := by
    rw [div_pow, div_pow]
    field_simp
  rw [mul_assoc, h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

/-- A lower bound of a sum of Poisson weights from a lower bound on a block of `m + 1` indices. -/
private lemma le_sum_poisson {x c : ℝ} (hc : 0 ≤ c) {a m : ℕ} {s : Finset ℕ}
    (hs : Finset.Ico a (a + (m + 1)) ⊆ s) (hx : 0 ≤ x) {y : ℝ} (hy : y ≤ m + 1)
    (h : ∀ k ∈ Finset.Ico a (a + (m + 1)), c ≤ Real.exp (-x) * (x ^ k / k !)) :
    y * c ≤ Real.exp (-x) * ∑ k ∈ s, x ^ k / k ! := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ ↦ by positivity)
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ c h)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_add_one]
  exact mul_le_mul_of_nonneg_right hy hc

/-- The weight of the `O(√t)` values just above the mean. -/
private lemma le_expTail_gap {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-5) / √3 ≤ 1 - Real.exp (-t) * ∑ j ∈ Finset.range ⌈t⌉₊, t ^ j / j ! := by
  have ht0 : 0 < t := by linarith
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  set N := ⌈t⌉₊
  set m := ⌊√t⌋₊
  have hNt : t ≤ N := Nat.le_ceil t
  have hNt' : (N : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0.le
  have hmt : (m : ℝ) ≤ √t := Nat.floor_le (Real.sqrt_nonneg t)
  have hmt' : √t < m + 1 := Nat.lt_floor_add_one _
  have htail : Real.exp (-t) * ∑ j ∈ Finset.Ico N (N + (m + 1)), t ^ j / j ! ≤
      1 - Real.exp (-t) * ∑ j ∈ Finset.range N, t ^ j / j ! := by
    have h := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ht0.le (N + (m + 1)))
      (Real.exp_pos (-t)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right N (m + 1)), mul_add] at h
    linarith
  refine le_trans ?_ htail
  have h := le_sum_poisson (x := t) (c := Real.exp (-5) / (√3 * √t)) (a := N) (m := m)
    (y := √t) (by positivity) (Finset.Subset.refl _) ht0.le hmt'.le fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hk1 : t ≤ k := hNt.trans (Nat.cast_le.2 hk.1)
      have hk2 : (k : ℝ) ≤ N + m := by exact_mod_cast (by omega : k ≤ N + m)
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [Nat.cast_zero] at hk1
        linarith
      refine le_trans ?_ (exp_div_le_poisson ht0 hk0)
      have h3 : √k ≤ √3 * √t := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have h4 : (t - k) ^ 2 / t ≤ 4 := by
        rw [div_le_iff₀ ht0]
        nlinarith
      have h5 : Real.exp (-5) = Real.exp (-4) / Real.exp 1 := by
        rw [← Real.exp_sub]
        norm_num
      rw [h5, div_div]
      gcongr
  refine le_of_eq_of_le ?_ h
  field_simp

/-- Uniformly for `t ≥ t₀` and `k < ⌈t⌉`, the part of the law of parameter `t` above `k` is bounded
below. -/
private lemma exists_le_expTail_gap {t₀ : ℝ} (ht₀ : 0 < t₀) : ∃ c > (0 : ℝ), ∀ t ≥ t₀,
    ∀ k < ⌈t⌉₊, c ≤ 1 - Real.exp (-t) * ∑ j ∈ Finset.range (k + 1), t ^ j / j ! := by
  refine ⟨min (Real.exp (-5) / √3) (Real.exp (-1) * t₀), lt_min (by positivity) (by positivity),
    fun t ht k hk ↦ ?_⟩
  have ht0 : 0 < t := ht₀.trans_le ht
  have hmono : ∑ j ∈ Finset.range (k + 1), t ^ j / j ! ≤ ∑ j ∈ Finset.range ⌈t⌉₊, t ^ j / j ! :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ by positivity
  refine le_trans ?_ (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-t)).le) 1)
  rcases le_total 1 t with h1 | h1
  · exact (min_le_left _ _).trans (le_expTail_gap h1)
  · refine (min_le_right _ _).trans ?_
    have hN : ⌈t⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff one_ne_zero]
      simpa using ⟨ht0, h1⟩
    have h2 := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ht0.le 2)
      (Real.exp_pos (-t)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h2
    have h3 : Real.exp (-1) * t₀ ≤ Real.exp (-t) * t :=
      mul_le_mul (Real.exp_le_exp.2 (by linarith)) ht ht₀.le (Real.exp_pos _).le
    rw [hN, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith

/-- The partial sum of the Poisson law at `t + a √t` is bounded below for `t ≥ 9`. -/
private lemma exists_le_expTail (a : ℝ) (ha : 0 ≤ a) : ∃ c > (0 : ℝ), ∀ t : ℝ, 9 ≤ t →
    c ≤ Real.exp (-(t + a * √t)) * ∑ k ∈ Finset.range ⌈t⌉₊, (t + a * √t) ^ k / k ! := by
  refine ⟨Real.exp (-(a + 2) ^ 2) / Real.exp 1, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs3 : 3 ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
  set x := t + a * √t
  have htx : t ≤ x := le_add_of_nonneg_right (mul_nonneg ha (Real.sqrt_nonneg _))
  have hx0 : 0 < x := ht0.trans_le htx
  set N := ⌈t⌉₊
  set m := ⌊√t⌋₊
  have hNt : t ≤ N := Nat.le_ceil t
  have hNt' : (N : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0.le
  have hmt : (m : ℝ) ≤ √t := Nat.floor_le (Real.sqrt_nonneg t)
  have hmt' : √t < m + 1 := Nat.lt_floor_add_one _
  have hm3 : 3 ≤ m := Nat.le_floor (by exact_mod_cast hs3)
  have h2m : 2 * m < N := by
    have : (2 * m : ℝ) < N := by nlinarith
    exact_mod_cast this
  have h := le_sum_poisson (x := x) (c := Real.exp (-(a + 2) ^ 2) / (Real.exp 1 * √t))
    (a := N - 2 * m) (m := m) (y := √t) (s := Finset.range N) (by positivity)
    (fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega) hx0.le hmt'.le fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hk1 : (N : ℝ) ≤ k + 2 * m := by exact_mod_cast (by omega : N ≤ k + 2 * m)
      have hk2 : (k : ℝ) + m ≤ N := by exact_mod_cast (by omega : k + m ≤ N)
      have hkt : (k : ℝ) ≤ t := by linarith
      have hk0 : k ≠ 0 := by omega
      refine le_trans ?_ (exp_div_le_poisson hx0 hk0)
      have h3 : √k ≤ √t := Real.sqrt_le_sqrt hkt
      have h4 : (x - k) ^ 2 / x ≤ (a + 2) ^ 2 := by
        rw [div_le_iff₀ hx0]
        have h5 : x - k ≤ (a + 2) * √t := by nlinarith
        have h6 : 0 ≤ x - k := by linarith
        refine (pow_le_pow_left₀ h6 h5 2).trans ?_
        rw [mul_pow, hsq]
        exact mul_le_mul_of_nonneg_left htx (sq_nonneg _)
      gcongr
  refine le_of_eq_of_le ?_ h
  field_simp

/-- The modulus of the Ginibre kernel. -/
private lemma norm_corrKernel_ginibre {t : ℝ} (ht : 0 < t) (z w : ℂ) :
    ‖corrKernel ginibre t z w‖ =
      t * ‖∑ k ∈ Finset.range ⌈t⌉₊, (t * (z * conj w)) ^ k / (k.factorial : ℂ)‖ *
        Real.exp (-(t * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) := by
  rw [corrKernel_ginibre ht, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Complex.norm_exp]
  congr 2
  norm_cast

/-- **Remark 8.4**. -/
theorem exists_le_norm_corrKernel_ginibre_self (s : ℝ) : ∃ c > (0 : ℝ), ∀ t : ℝ, 1 ≤ t →
    ∀ z ∈ closedBall (0 : ℂ) (1 + s / √t), c * t ≤ ‖corrKernel ginibre t z z‖ := by
  set a := 2 * |s| + s ^ 2 with ha_def
  have ha : 0 ≤ a := by positivity
  obtain ⟨c, hc, h⟩ := exists_le_expTail a ha
  refine ⟨min c (Real.exp (-(9 + a * 3))), lt_min hc (Real.exp_pos _), fun t ht z hz ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have hN : ⌈t⌉₊ = (⌈t⌉₊ - 1) + 1 := by
    have : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 ht0
    omega
  set x := t * ‖z‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hxX : x ≤ t + a * √t := by
    have h1 : ‖z‖ ≤ 1 + |s| / √t := by
      refine (mem_closedBall_zero_iff.1 hz).trans ?_
      gcongr
      exact le_abs_self s
    have h2 : √t * ‖z‖ ≤ √t + |s| := by
      refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg t)).trans_eq ?_
      field_simp
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, hsq] at h3
    have h4 : s ^ 2 ≤ s ^ 2 * √t := le_mul_of_one_le_right (sq_nonneg s) hs1
    rw [ha_def]
    nlinarith [sq_abs s]
  have hK : ‖corrKernel ginibre t z z‖ =
      t * (Real.exp (-x) * ∑ k ∈ Finset.range ⌈t⌉₊, x ^ k / k !) := by
    have hzz : (t : ℂ) * (z * conj z) = (x : ℂ) := by
      rw [Complex.mul_conj', hx]
      push_cast
      rfl
    have hsum : ∑ k ∈ Finset.range ⌈t⌉₊, (x : ℂ) ^ k / (k ! : ℂ) =
        ((∑ k ∈ Finset.range ⌈t⌉₊, x ^ k / k ! : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_corrKernel_ginibre ht0, hzz, hsum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
      show -(t * (‖z‖ ^ 2 + ‖z‖ ^ 2) / 2) = -x by rw [hx]; ring]
    ring
  rw [hK, mul_comm _ t]
  refine mul_le_mul_of_nonneg_left ?_ ht0.le
  have hanti : Real.exp (-(t + a * √t)) *
      ∑ k ∈ Finset.range ⌈t⌉₊, (t + a * √t) ^ k / k ! ≤
      Real.exp (-x) * ∑ k ∈ Finset.range ⌈t⌉₊, x ^ k / k ! := by
    rw [hN]
    exact antitoneOn_expTail (⌈t⌉₊ - 1) (a := ⟨x, hx0⟩) (b := ⟨_, hx0.trans hxX⟩) hxX
  rcases le_total 9 t with h9 | h9
  · exact (min_le_left _ _).trans ((h t h9).trans hanti)
  · refine (min_le_right _ _).trans (le_trans ?_ hanti)
    have h3 : √t ≤ 3 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range ⌈t⌉₊, (t + a * √t) ^ k / k ! := by
      refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ ?_)
        (Finset.mem_range.2 (Nat.ceil_pos.2 ht0)))
      · simp
      · positivity
    refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le h1)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact add_le_add h9 (mul_le_mul_of_nonneg_left h3 ha)

/-- A fixed part of the norm of a weighted polynomial is on the disc: the monomials are orthogonal
on discs. This is the hypothesis `hmass` of Lemma 4.1. -/
theorem exists_integral_le_setIntegral_ginibre {t₀ : ℝ} (ht₀ : 0 < t₀) : ∃ C : ℝ, ∀ t ≥ t₀,
    ∀ f ∈ weightedPoly ginibre t, ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤
      C * ∫ z in closedBall 0 1, ‖f z‖ ^ 2 ∂areaMeasure := by
  obtain ⟨c, hc, h⟩ := exists_le_expTail_gap ht₀
  refine ⟨c⁻¹, fun t ht f hf ↦ ?_⟩
  have ht0 : 0 < t := ht₀.trans_le ht
  rw [weightedPoly_ginibre] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  have hdeg := natDegree_lt_of_mem_degreeLT (Nat.ceil_pos.2 ht0) hp
  have h1 := setIntegral_norm_sq_weighting ht0 (D := univ)
    (m := fun k ↦ k ! / t ^ (k + 1)) (fun a b ↦ by
      rw [Measure.restrict_univ]
      exact integral_moment ht0 a b) hdeg
  rw [Measure.restrict_univ] at h1
  rw [h1, setIntegral_norm_sq_weighting ht0 (setIntegral_moment ht0) hdeg,
    le_inv_mul_iff₀ hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [mul_left_comm, integral_exp_mul_pow_eq, mul_comm c, ← mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h t ht k (Finset.mem_range.1 hk)) (by positivity))
    (by positivity)) (sq_nonneg _)

/-- **Lemma 8.8**, with better constants. -/
theorem lemma8_8 {a : ℝ} (ha : 0 ≤ a) {z w : ℂ} (hz : ‖z‖ ≤ 1 + a) (hw : ‖w‖ ≤ 1 + a) :
    ‖z - w‖ ≤ ‖z * conj w - 1‖ + 2 * a := by
  have key : ∀ x y : ℂ, 0 ≤ (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) → ‖x - y‖ ≤ ‖x * conj y - 1‖ := by
    intro x y h
    have hid : ‖x * conj y - 1‖ ^ 2 - ‖x - y‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  -- Replace the point outside the disc by its radial projection to the circle.
  have proj : ∀ x y : ℂ, 1 < ‖x‖ → ‖x‖ ≤ 1 + a → ‖y‖ ≤ 1 →
      ‖x - y‖ ≤ ‖x * conj y - 1‖ + 2 * a := by
    intro x y hx hxa hy
    set x' : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) * x with hx'
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
    have hx'1 : ‖x'‖ = 1 := by
      rw [hx', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hx0.ne']
    have hdist : ‖x - x'‖ ≤ a := by
      have : x - x' = ((1 - ‖x‖⁻¹ : ℝ) : ℂ) * x := by
        rw [hx']
        push_cast
        ring
      rw [this, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hx.le)), sub_mul,
        inv_mul_cancel₀ hx0.ne', one_mul]
      linarith
    have h1 := key x' y (by rw [hx'1]; simp)
    have h2 : ‖x' * conj y - 1‖ ≤ ‖x * conj y - 1‖ + a := by
      have : x' * conj y - 1 = (x * conj y - 1) - (x - x') * conj y := by ring
      rw [this]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hdist
    have h3 := norm_sub_le_norm_sub_add_norm_sub x x' y
    linarith
  rcases le_or_gt ‖z‖ 1 with h1 | h1 <;> rcases le_or_gt ‖w‖ 1 with h2 | h2
  · have := key z w (mul_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h1))
      (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h2)))
    linarith
  · have h := proj w z h2 hw h1
    have e : ‖w * conj z - 1‖ = ‖z * conj w - 1‖ := by
      rw [← RCLike.norm_conj (w * conj z - 1), map_sub, map_mul, Complex.conj_conj, map_one,
        mul_comm]
    rwa [norm_sub_rev, e] at h
  · exact proj z w h1 hz h2
  · have := key z w (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (one_le_pow₀ h1.le)) (sub_nonpos.2 (one_le_pow₀ h2.le)))
    linarith

/-! ### Summation by parts -/

/-- Summation by parts: `|(1 - x) ∑ a_k x^k| ≤ 2 a₀` for antitone `a ≥ 0` and `|x| ≤ 1`. -/
private lemma norm_one_sub_mul_sum_le {a : ℕ → ℝ} (ha : Antitone a) (h0 : ∀ k, 0 ≤ a k)
    {x : ℂ} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(1 - x) * ∑ k ∈ Finset.range n, (a k : ℂ) * x ^ k‖ ≤ 2 * a 0 := by
  cases n with
  | zero => simpa using h0 0
  | succ n =>
    have hid : ∀ n, (1 - x) * ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * x ^ k =
        a 0 - (∑ k ∈ Finset.range n, ((a k - a (k + 1) : ℝ) : ℂ) * x ^ (k + 1)) -
          a n * x ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp; ring
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ _ n, Complex.ofReal_sub]
        ring
    have hpow (k : ℕ) (r : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ) * x ^ k‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_pow]
      exact mul_le_of_le_one_right hr (pow_le_one₀ (norm_nonneg _) hx)
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl
      (norm_sum_le_of_le _ fun k _ ↦ hpow (k + 1) _ (sub_nonneg.2 (ha k.le_succ)))))
      (hpow (n + 1) _ (h0 n))).trans_eq ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 0), Finset.sum_range_sub']
    ring

/-- Summation by parts for the tail of the exponential series, inside the unit disc. -/
private lemma norm_one_sub_mul_tail_le {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : t ≤ N) {x : ℂ}
    (hx : ‖x‖ ≤ 1) :
    ‖(1 - x) * (Complex.exp (t * x) - ∑ k ∈ Finset.range N, (t * x) ^ k / (k ! : ℂ))‖ ≤
      2 * (t ^ N / N !) * ‖x‖ ^ N := by
  set a : ℕ → ℝ := fun k ↦ t ^ (N + k) / (N + k)! with ha_def
  have ha : Antitone a := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have : t ≤ (N + k : ℕ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [ha_def, ← add_assoc, pow_succ, Nat.factorial_succ]
    rw [Nat.cast_mul, mul_comm (((N + k + 1 : ℕ)) : ℝ), ← div_mul_div_comm]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ?_)
    exact_mod_cast this
  have hsum : HasSum (fun k : ℕ ↦ (t * x) ^ k / (k ! : ℂ)) (Complex.exp (t * x)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have htail := (hasSum_nat_add_iff' N).2 hsum
  refine le_of_tendsto ((htail.tendsto_sum_nat.const_mul (1 - x)).norm)
    (.of_forall fun n ↦ ?_)
  have h : ∑ k ∈ Finset.range n, (t * x) ^ (k + N) / ((k + N)! : ℂ) =
      x ^ N * ∑ k ∈ Finset.range n, (a k : ℂ) * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ha_def, add_comm k N]
    push_cast
    rw [mul_pow, pow_add x]
    ring
  rw [h, mul_left_comm, norm_mul, norm_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact norm_one_sub_mul_sum_le ha (fun k ↦ by positivity) hx n

/-- Summation by parts for the partial sum of the exponential series, outside the unit disc. -/
private lemma norm_one_sub_mul_partial_le {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : (n : ℝ) ≤ t)
    {x : ℂ} (hx : 1 ≤ ‖x‖) :
    ‖(1 - x) * ∑ k ∈ Finset.range (n + 1), (t * x) ^ k / (k ! : ℂ)‖ ≤
      2 * (t ^ n / n !) * ‖x‖ ^ (n + 1) := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hx)
  set c : ℕ → ℝ := fun k ↦ t ^ k / k ! with hc
  have hc0 (k) : 0 ≤ c k := by positivity
  have hstep (k) (hk : k < n) : c k ≤ c (k + 1) := by
    have : ((k + 1 : ℕ) : ℝ) ≤ t := le_trans (by exact_mod_cast hk) hn
    simp only [hc, pow_succ, Nat.factorial_succ]
    rw [Nat.cast_mul, mul_comm (((k + 1 : ℕ)) : ℝ), ← div_mul_div_comm]
    exact le_mul_of_one_le_right (hc0 k) ((one_le_div (by positivity)).2 this)
  set a : ℕ → ℝ := fun j ↦ if j ≤ n then c (n - j) else 0 with ha_def
  have ha0 (k) : 0 ≤ a k := by
    simp only [ha_def]
    split_ifs
    exacts [hc0 _, le_rfl]
  have ha : Antitone a := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    by_cases h : j + 1 ≤ n
    · simp only [ha_def, ite_eq_left h, ite_eq_left (Nat.le_of_succ_le h)]
      have := hstep (n - (j + 1)) (by omega)
      rwa [show n - (j + 1) + 1 = n - j by omega] at this
    · simp only [ha_def, ite_eq_right h]
      exact ha0 j
  have h : ∑ k ∈ Finset.range (n + 1), (t * x) ^ k / (k ! : ℂ) =
      x ^ n * ∑ j ∈ Finset.range (n + 1), (a j : ℂ) * x⁻¹ ^ j := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    simp only [ha_def, ite_eq_left hj', hc, Nat.add_sub_cancel]
    rw [mul_pow, pow_sub₀ x hx0 hj', inv_pow]
    push_cast
    ring
  have hfac : (1 - x) * (x ^ n * ∑ j ∈ Finset.range (n + 1), (a j : ℂ) * x⁻¹ ^ j) =
      -(x ^ (n + 1) * ((1 - x⁻¹) * ∑ j ∈ Finset.range (n + 1), (a j : ℂ) * x⁻¹ ^ j)) := by
    have : x * (1 - x⁻¹) = x - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hx0]
    rw [pow_succ, ← mul_assoc (x ^ n * x), mul_assoc (x ^ n) x, this]
    ring
  rw [h, hfac, norm_neg, norm_mul, norm_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := norm_one_sub_mul_sum_le ha ha0 (x := x⁻¹)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx) (n + 1)
  simpa [ha_def] using this

/-- `(tr)^N e^{-tr} / N! ≤ t^{-1/2}` if `t ≤ N`. -/
private lemma pow_mul_exp_le {t r : ℝ} (ht : 0 < t) {N : ℕ} (hN : t ≤ N) (hr : 0 ≤ r) :
    t ^ N / N ! * r ^ N * Real.exp (-(t * r)) ≤ (√t)⁻¹ := by
  have hN0 : (0 : ℝ) < N := ht.trans_le hN
  have hmax : (t * r) ^ N * Real.exp (-(t * r)) ≤ (N / Real.exp 1) ^ N := by
    have h := Real.add_one_le_exp (t * r / N - 1)
    rw [sub_add_cancel] at h
    have h' := pow_le_pow_left₀ (by positivity) h N
    rw [div_pow, ← Real.exp_natCast_mul, mul_sub, mul_one, mul_div_cancel₀ _ hN0.ne',
      div_le_iff₀ (by positivity), Real.exp_sub] at h'
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_pow,
      ← Real.exp_natCast_mul, mul_one]
    refine h'.trans_eq ?_
    ring
  have hst : √t ≤ √(2 * Real.pi * N) :=
    Real.sqrt_le_sqrt (hN.trans (le_mul_of_one_le_left hN0.le
      (by linarith [Real.pi_gt_three])))
  rw [div_mul_eq_mul_div, ← mul_pow, div_mul_eq_mul_div, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  refine le_trans ?_ (Stirling.le_factorial_stirling N)
  exact mul_le_mul hst hmax (by positivity) (Real.sqrt_nonneg _)

/-- The partial sum of `e^{t x}` is at most `e^{t|x|}`. -/
private lemma norm_sum_exp_le {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (x : ℂ) :
    ‖∑ k ∈ Finset.range N, (t * x) ^ k / (k ! : ℂ)‖ ≤ Real.exp (t * ‖x‖) := by
  refine (norm_sum_le_of_le _ fun k _ ↦ le_of_eq ?_).trans
    (Real.sum_le_exp_of_nonneg (by positivity) N)
  rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
    RCLike.norm_natCast]

/-- `|z w̄| ≤ (|z|² + |w|²) / 2`. -/
private lemma norm_mul_conj_le (z w : ℂ) : ‖z * conj w‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- The bound `|𝐊ₜ| ≤ t` for the Ginibre potential, on the whole plane. -/
theorem norm_corrKernel_ginibre_le {t : ℝ} (ht : 0 < t) (z w : ℂ) :
    ‖corrKernel ginibre t z w‖ ≤ t := by
  rw [norm_corrKernel_ginibre ht, mul_assoc]
  refine mul_le_of_le_one_right ht.le ?_
  refine (mul_le_mul_of_nonneg_right (norm_sum_exp_le ht.le _ _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [mul_le_mul_of_nonneg_left (norm_mul_conj_le z w) ht.le]

/-- `|e^{t z w̄}| e^{-t(|z|² + |w|²)/2} = e^{-t|z - w|²/2}`. -/
private lemma norm_exp_mul_exp (t : ℝ) (z w : ℂ) :
    ‖Complex.exp (t * (z * conj w))‖ * Real.exp (-(t * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) =
      Real.exp (-(t * ‖z - w‖ ^ 2 / 2)) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The two cases of `lemma8_10`. -/
private lemma norm_sum_mul_exp_le {t : ℝ} (ht : 1 ≤ t) (z w : ℂ) (h1 : z * conj w ≠ 1) :
    ‖∑ k ∈ Finset.range ⌈t⌉₊, (t * (z * conj w)) ^ k / (k ! : ℂ)‖ *
        Real.exp (-(t * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) ≤
      Real.exp (-(t * ‖z - w‖ ^ 2 / 2)) + 4 * (√t)⁻¹ / ‖z * conj w - 1‖ := by
  have ht0 : 0 < t := by linarith
  set N := ⌈t⌉₊
  set x := z * conj w
  set E := Real.exp (-(t * (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2)) with hE
  have hNt : t ≤ N := Nat.le_ceil t
  have hNt' : (N : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0.le
  have hd : 0 < ‖x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hEx : E ≤ Real.exp (-(t * ‖x‖)) := by
    rw [hE, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (norm_mul_conj_le z w) ht0.le]
  have hmain := pow_mul_exp_le ht0 hNt (norm_nonneg x)
  -- the bound of the boundary term of the summation by parts
  have hbd : ∀ S : ℂ, ‖(1 - x) * S‖ ≤ 4 * (t ^ N / N !) * ‖x‖ ^ N →
      ‖S‖ * E ≤ 4 * (√t)⁻¹ / ‖x - 1‖ := by
    intro S hS
    rw [le_div_iff₀ hd, mul_right_comm, mul_comm ‖S‖, norm_sub_rev, ← norm_mul]
    refine (mul_le_mul hS hEx (Real.exp_pos _).le (by positivity)).trans ?_
    rw [mul_assoc 4, mul_assoc 4]
    exact mul_le_mul_of_nonneg_left hmain (by norm_num)
  rcases le_total ‖x‖ 1 with hx1 | hx1
  · have htail := norm_one_sub_mul_tail_le ht0.le hNt hx1
    have h := hbd _ (htail.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (by positivity)) (by positivity)))
    have hsplit := norm_sub_le (Complex.exp (t * x))
      (Complex.exp (t * x) - ∑ k ∈ Finset.range N, (t * x) ^ k / (k ! : ℂ))
    rw [sub_sub_cancel] at hsplit
    refine (mul_le_mul_of_nonneg_right hsplit (Real.exp_pos _).le).trans ?_
    rw [add_mul, norm_exp_mul_exp]
    exact add_le_add le_rfl h
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (hbd _ ?_)
    obtain ⟨n, hn⟩ : ∃ n, N = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 ht0).ne'
    have hnt : (n : ℝ) ≤ t := by
      rw [hn] at hNt'
      push_cast at hNt'
      linarith
    rw [hn]
    refine (norm_one_sub_mul_partial_le ht0.le hnt hx1).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hc : t ^ n / (n ! : ℝ) = t ^ (n + 1) / (n + 1)! * ((n + 1 : ℕ) / t) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      field_simp
    have h2 : ((n + 1 : ℕ) : ℝ) / t ≤ 2 := by
      rw [div_le_iff₀ ht0, ← hn]
      linarith
    rw [hc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
      (by norm_num)).trans_eq ?_
    ring

/-- **Lemmas 8.10 and 8.11** in one estimate. -/
theorem lemma8_10 : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ z w : ℂ,
    ‖corrKernel ginibre t z w‖ ≤
      t * Real.exp (-(t * ‖z - w‖ ^ 2 / 2)) + C * √t / ‖z * conj w - 1‖ := by
  refine ⟨4, fun t ht z w ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  rw [norm_corrKernel_ginibre ht0, mul_assoc]
  have hC : 4 * √t / ‖z * conj w - 1‖ = t * (4 * (√t)⁻¹ / ‖z * conj w - 1‖) := by
    rw [← mul_div_assoc, mul_left_comm, ← div_eq_mul_inv, Real.div_sqrt]
  rw [hC, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ht0.le
  by_cases h1 : z * conj w = 1
  · rw [h1, sub_self, norm_zero, div_zero, add_zero, ← norm_exp_mul_exp, h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (norm_sum_exp_le ht0.le _ _).trans_eq ?_
    rw [Complex.norm_exp]
    simp
  · exact norm_sum_mul_exp_le ht z w h1

/-- **Proposition 8.7**. -/
theorem proposition8_7 (s : ℝ) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    ∀ z ∈ closedBall (0 : ℂ) (1 + s / √t), ∀ w ∈ closedBall (0 : ℂ) (1 + s / √t),
      ‖corrKernel ginibre t z w‖ ≤ C * t / (1 + √t * ‖z - w‖) := by
  obtain ⟨C, hC⟩ := lemma8_10
  refine ⟨max (9 + 8 * |s|) (2 + 2 * |C| * 2), fun t ht z hz w hw ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
  set X := √t * ‖z - w‖ with hX
  have hX0 : 0 ≤ X := by positivity
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt X (8 * |s| + 8) with h | h
  · refine (mul_le_mul (norm_corrKernel_ginibre_le ht0 z w) (by linarith : 1 + X ≤ 9 + 8 * |s|)
      (by positivity) ht0.le).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le
  have hX8 : 8 ≤ X := by linarith [abs_nonneg s]
  have hd : 0 < ‖z - w‖ := pos_of_mul_pos_right (by linarith : 0 < X) hs0.le
  have hball : ∀ v ∈ closedBall (0 : ℂ) (1 + s / √t), ‖v‖ ≤ 1 + |s| / √t := by
    intro v hv
    refine (mem_closedBall_zero_iff.1 hv).trans ?_
    gcongr
    exact le_abs_self s
  have h88 := lemma8_8 (by positivity : 0 ≤ |s| / √t) (hball z hz) (hball w hw)
  have hsmall : 2 * (|s| / √t) ≤ ‖z - w‖ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hs0]
    linarith [abs_nonneg s]
  have hden : ‖z - w‖ / 2 ≤ ‖z * conj w - 1‖ := by linarith
  have h1 : C * √t / ‖z * conj w - 1‖ ≤ |C| * 2 * t / X := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.sqrt_nonneg t)) (norm_nonneg _)).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_
    rw [hX]
    field_simp
    rw [Real.sq_sqrt ht0.le]
  have h2 : Real.exp (-(t * ‖z - w‖ ^ 2 / 2)) * (1 + X) ≤ 1 := by
    have e : t * ‖z - w‖ ^ 2 = X ^ 2 := by rw [hX, mul_pow, sq (√t), hsq]
    rw [e, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    have h4 : 4 * X ≤ X ^ 2 / 2 := by nlinarith
    linarith [Real.add_one_le_exp (X ^ 2 / 2)]
  have h3 : |C| * 2 * t / X * (1 + X) ≤ 2 * |C| * 2 * t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < X)]
    have : 0 ≤ |C| * 2 * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + X ≤ 2 * X) this]
  have hK := (hC t ht z w).trans (add_le_add le_rfl h1)
  refine (mul_le_mul_of_nonneg_right hK (by positivity)).trans ?_
  rw [add_mul, mul_assoc t]
  refine (add_le_add (mul_le_of_le_one_right ht0.le h2) h3).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le)
  nlinarith [abs_nonneg C]

end WeightedFekete

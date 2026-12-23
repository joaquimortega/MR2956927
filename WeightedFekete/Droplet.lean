/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Space
public import WeightedFekete.Subharmonic

/-!
# The droplet, weighted polynomials and Fekete sets

Lemma 2.8 (the maximum principle for weighted polynomials), the existence of Fekete sets, Theorem
1.1 (1), and the estimate (6.3) of the Lagrange functions of a Fekete set.

The suprema defining `Q̂` are bounded by the Bernstein–Walsh inequality, starting from a disc
centred at a minimum point of `Q`, which lies in the droplet.

## Implementation notes

* The touching argument maximizes `e^{u} e^{-Q}`, which is defined everywhere, instead of `u - Q`.
* To show that the upper semicontinuous regularization `w` of `Q̂` is subharmonic, the inequality
  `Q̂(x) ≤ avg_{x,r} w` is taken at every point `x` (no auxiliary members of `SH_Q` are chosen along
  the sequence `x_k`), and then the upper semicontinuity of the circle averages of `w` is used.
* In Lemma 2.8 the bound is proved for every `M' > M`.
* NOTEBOOK: in the proof of Lemma 2.8 the paper says that the truncated logarithm is a minorant of
  `Q`, but the hypothesis is only on the droplet; the touching argument closes this.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Bornology
open scoped ComplexConjugate Topology

namespace WeightedFekete

/-- The factor `e^{-t(Q - Q̂)}`, equal to `0` where `Q = +∞`. -/
noncomputable def gapWeight (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) : ℝ :=
  if Q z = ⊤ then 0 else Real.exp (-(t * (finitePart Q z - equilibriumPotential Q z)))

variable {Q : ℂ → WithTop ℝ}

/-- The factor `e^{-t(Q - Q̂)}` is nonnegative. -/
lemma gapWeight_nonneg (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) : 0 ≤ gapWeight Q t z := by
  unfold gapWeight
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

/-- A finite value of the weight is the coercion of its finite part. -/
lemma coe_finitePart {z : ℂ} (h : Q z ≠ ⊤) : (finitePart Q z : WithTop ℝ) = Q z := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h
  simp [finitePart, ← ha]

/-- Below a finite value of the weight, comparisons are those of the finite part. -/
private lemma coe_le_iff_le_finitePart {z : ℂ} (h : Q z ≠ ⊤) {a : ℝ} :
    (a : WithTop ℝ) ≤ Q z ↔ a ≤ finitePart Q z := by
  rw [← coe_finitePart h, WithTop.coe_le_coe]

/-- Where the weight is finite, `e^{-tQ}` is the exponential of the finite part. -/
lemma expWeight_of_ne_top {z : ℂ} (h : Q z ≠ ⊤) (t : ℝ) :
    expWeight Q t z = Real.exp (-(t * finitePart Q z)) := ite_eq_right h

/-- `e^{-tQ}` vanishes where `Q = +∞`. -/
private lemma expWeight_of_eq_top {z : ℂ} (h : Q z = ⊤) (t : ℝ) : expWeight Q t z = 0 :=
    ite_eq_left h

/-- The factor `e^{-tQ}` is nonnegative. -/
lemma expWeight_nonneg (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) : 0 ≤ expWeight Q t z := by
  unfold expWeight
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

/-- The factor `e^{-tQ}` is positive where the weight is finite. -/
private lemma expWeight_pos {z : ℂ} (h : Q z ≠ ⊤) (t : ℝ) : 0 < expWeight Q t z := by
  rw [expWeight_of_ne_top h]
  exact Real.exp_pos _

/-- `e^{-tQ}` is upper semicontinuous if `Q` is lower semicontinuous and `t > 0`. -/
private lemma upperSemicontinuous_expWeight (hQ : LowerSemicontinuous Q) {t : ℝ} (ht : 0 < t) :
    UpperSemicontinuous (expWeight Q t) := by
  intro x y (hy : expWeight Q t x < y)
  have hy0 : 0 < y := (expWeight_nonneg Q t x).trans_lt hy
  have hx : ((-Real.log y / t : ℝ) : WithTop ℝ) < Q x := by
    by_cases h : Q x = ⊤
    · rw [h]
      exact WithTop.coe_lt_top _
    rw [expWeight_of_ne_top h, ← Real.lt_log_iff_exp_lt hy0] at hy
    rw [← coe_finitePart h, WithTop.coe_lt_coe, div_lt_iff₀ ht]
    linarith
  filter_upwards [hQ x _ hx] with x' (hx' : ((-Real.log y / t : ℝ) : WithTop ℝ) < Q x')
  change expWeight Q t x' < y
  by_cases h : Q x' = ⊤
  · rwa [expWeight_of_eq_top h]
  rw [← coe_finitePart h, WithTop.coe_lt_coe, div_lt_iff₀ ht] at hx'
  rw [expWeight_of_ne_top h, ← Real.lt_log_iff_exp_lt hy0]
  linarith

/-- A product of nonnegative upper semicontinuous functions is upper semicontinuous. -/
private lemma upperSemicontinuous_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : UpperSemicontinuous f) (hg : UpperSemicontinuous g) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) : UpperSemicontinuous fun x ↦ f x * g x := by
  intro x y hy
  have hc : ContinuousAt (fun δ : ℝ ↦ (f x + δ) * (g x + δ)) 0 := by fun_prop
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (f x + δ) * (g x + δ) < y :=
    nhdsWithin_le_nhds (hc.eventually_lt_const (by simpa using hy))
  obtain ⟨δ, hδ, hδ0 : (0 : ℝ) < δ⟩ := (h1.and self_mem_nhdsWithin).exists
  filter_upwards [hf x (f x + δ) (by linarith), hg x (g x + δ) (by linarith)] with x' h2 h3
  exact (mul_le_mul h2.le h3.le (hg0 x') (by linarith [hf0 x])).trans_lt hδ

/-- A finite product of nonnegative upper semicontinuous functions is upper semicontinuous. -/
private lemma upperSemicontinuous_prod {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i, UpperSemicontinuous (f i)) (hf0 : ∀ i x, 0 ≤ f i x) :
    UpperSemicontinuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using upperSemicontinuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact upperSemicontinuous_mul (hf a) ih (hf0 a) fun x ↦ Finset.prod_nonneg fun i _ ↦ hf0 i x

/-- An upper semicontinuous function which is eventually not larger than one of its values attains
its maximum. -/
private lemma exists_forall_le_of_upperSemicontinuous {X : Type*} [TopologicalSpace X]
    {F : X → ℝ} (hF : UpperSemicontinuous F) (x₀ : X) (h : ∀ᶠ x in cocompact X, F x ≤ F x₀) :
    ∃ x₁, ∀ x, F x ≤ F x₁ := by
  obtain ⟨K, hK, hKF⟩ := mem_cocompact.1 h
  obtain ⟨x₁, -, hmax⟩ := (hF.upperSemicontinuousOn (insert x₀ K)).exists_isMaxOn
    (insert_nonempty x₀ K) (hK.insert x₀)
  refine ⟨x₁, fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact hmax (mem_insert_of_mem _ hx)
  · exact (show F x ≤ F x₀ from hKF hx).trans (hmax (mem_insert x₀ K))

/-- `log |z|²` tends to infinity with `z`. -/
private lemma tendsto_log_norm_sq :
    Tendsto (fun z : ℂ ↦ Real.log (‖z‖ ^ 2)) (cobounded ℂ) atTop :=
  Real.tendsto_log_atTop.comp
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)

/-- An admissible weight attains its minimum, which is finite. -/
private lemma exists_forall_le_Q (hQ : IsAdmissible Q) :
    ∃ z₁, Q z₁ ≠ ⊤ ∧ ∀ z, Q z₁ ≤ Q z := by
  obtain ⟨z₀, hz₀⟩ := hQ.exists_ne_top
  have h : ∀ᶠ z in cocompact ℂ, Q z₀ ≤ Q z := by
    rw [← Metric.cobounded_eq_cocompact]
    filter_upwards [hQ.growth 1, tendsto_log_norm_sq.eventually_ge_atTop (finitePart Q z₀)]
      with z h1 h2
    rw [← coe_finitePart hz₀]
    exact le_trans (WithTop.coe_le_coe.2 (by simpa using h2)) h1
  obtain ⟨K, hK, hKQ⟩ := mem_cocompact.1 h
  obtain ⟨z₁, -, hmin⟩ :=
      (hQ.lowerSemicontinuous.lowerSemicontinuousOn (insert z₀ K)).exists_isMinOn
    (insert_nonempty z₀ K) (hK.insert z₀)
  have h0 : Q z₁ ≤ Q z₀ := hmin (mem_insert z₀ K)
  refine ⟨z₁, (h0.trans_lt (lt_top_iff_ne_top.2 hz₀)).ne, fun z ↦ ?_⟩
  by_cases hz : z ∈ K
  · exact hmin (mem_insert_of_mem _ hz)
  · exact h0.trans (hKQ hz)

/-- An admissible weight is bounded from below. -/
private lemma exists_coe_le_Q (hQ : IsAdmissible Q) : ∃ m : ℝ, ∀ z, (m : WithTop ℝ) ≤ Q z := by
  obtain ⟨z₁, h1, h2⟩ := exists_forall_le_Q hQ
  exact ⟨finitePart Q z₁, fun z ↦ (coe_finitePart h1).le.trans (h2 z)⟩

/-- A constant which is a lower bound of `Q` belongs to `SH_Q`. -/
private lemma const_mem_subharmonicMinorants {m : ℝ} (hm : ∀ z, (m : WithTop ℝ) ≤ Q z) :
    (fun _ ↦ m) ∈ subharmonicMinorants Q :=
  ⟨isSubharmonic_const m, ⟨m, fun _ ↦ le_add_of_nonneg_left Real.posLog_nonneg⟩, hm⟩

/-- The uniform bound of `SH_Q`, from a point where the constant `min Q` is a member. -/
private lemma exists_bound_minorants (hQ : IsAdmissible Q) :
    ∃ C : ℝ, ∀ u ∈ subharmonicMinorants Q, ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C := by
  obtain ⟨z₁, hz₁, hmin⟩ := exists_forall_le_Q hQ
  have hm : ∀ z, (finitePart Q z₁ : WithTop ℝ) ≤ Q z :=
    fun z ↦ (coe_finitePart hz₁).le.trans (hmin z)
  have hS : z₁ ∈ droplet Q := by
    have hg : IsGreatest ((fun u : ℂ → ℝ ↦ u z₁) '' subharmonicMinorants Q) (finitePart Q z₁) := by
      refine ⟨⟨_, const_mem_subharmonicMinorants hm, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (coe_le_iff_le_finitePart hz₁).1 (hu.2.2 z₁)
    change Q z₁ = (equilibriumPotential Q z₁ : WithTop ℝ)
    rw [equilibriumPotential, hg.csSup_eq, coe_finitePart hz₁]
  obtain ⟨Λ, hΛo, hSΛ, hfin, hcd, -⟩ := hQ.smooth
  obtain ⟨r, hr, hrΛ⟩ := nhds_basis_closedBall.mem_iff.1 (hΛo.mem_nhds (hSΛ hS))
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₁ r).bddAbove_image (hcd.continuousOn.mono hrΛ)
  have hin : ∀ u ∈ subharmonicMinorants Q, ∀ z ∈ closedBall z₁ r, u z ≤ M := fun u hu z hz ↦
    ((coe_le_iff_le_finitePart (hfin z (hrΛ hz))).1 (hu.2.2 z)).trans (hM ⟨z, hz, rfl⟩)
  refine ⟨max M (M + 2 * (Real.log 2 + Real.posLog ‖z₁‖) - 2 * Real.log r), fun u hu z ↦ ?_⟩
  have h0 : 0 ≤ Real.posLog (‖z‖ ^ 2) := Real.posLog_nonneg
  by_cases hz : z ∈ closedBall z₁ r
  · linarith [hin u hu z hz, le_max_left M (M + 2 * (Real.log 2 + Real.posLog ‖z₁‖)
      - 2 * Real.log r)]
  have hrz : r ≤ ‖z - z₁‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (not_le.1 hz).le
  obtain ⟨C, hC⟩ := hu.2.1
  have h1 := hu.1.le_add_log hC hr
    (fun x hx ↦ hin u hu x (sphere_subset_closedBall hx)) hrz
  have hpos : 0 < ‖z - z₁‖ := hr.trans_le hrz
  have h2 : Real.log ‖z - z₁‖ ≤ Real.log 2 + Real.posLog ‖z‖ + Real.posLog ‖z₁‖ := by
    refine le_trans (le_max_right 0 _) ?_
    change Real.posLog ‖z - z₁‖ ≤ _
    refine (Real.posLog_le_posLog (by linarith [norm_nonneg (z - z₁)]) (norm_sub_le z z₁)).trans ?_
    exact Real.posLog_add
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  rw [Real.posLog_pow]
  push_cast at h1 ⊢
  linarith [le_max_right M (M + 2 * (Real.log 2 + Real.posLog ‖z₁‖) - 2 * Real.log r)]

/-- The values at a point of the members of `SH_Q` are bounded. -/
private lemma bddAbove_minorants (hQ : IsAdmissible Q) (z : ℂ) :
    BddAbove ((fun u : ℂ → ℝ ↦ u z) '' subharmonicMinorants Q) := by
  obtain ⟨C, hC⟩ := exists_bound_minorants hQ
  refine ⟨Real.posLog (‖z‖ ^ 2) + C, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hC u hu z

/-! ### Weighted polynomials -/

/-- The elements of the space of weighted polynomials are the functions `p e^{-tQ/2}` with
`deg p < ⌈t⌉`. -/
lemma mem_weightedPoly_iff {t : ℝ} {f : ℂ → ℂ} :
    f ∈ weightedPoly Q t ↔ ∃ p : Polynomial ℂ, p.degree < (⌈t⌉₊ : ℕ) ∧
      ∀ z, p.eval z * (expWeight Q (t / 2) z : ℂ) = f z := by
  simp only [weightedPoly, Submodule.mem_map, Polynomial.mem_degreeLT, funext_iff,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- A nonzero polynomial of degree less than `⌈t⌉` has degree less than `t`. -/
private lemma natDegree_lt_of_degree_lt_ceil {p : Polynomial ℂ} (hp : p ≠ 0) {t : ℝ}
    (h : p.degree < (⌈t⌉₊ : ℕ)) : (p.natDegree : ℝ) < t :=
  Nat.lt_ceil.1 ((Polynomial.natDegree_lt_iff_degree_lt hp).2 h)

/-- A polynomial `p` is bounded by a multiple of `(1 + |z|) ^ deg p`. -/
private lemma exists_norm_eval_le (p : Polynomial ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖p.eval z‖ ≤ K * (1 + ‖z‖) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_left zero_le_one) i).trans ?_
  exact pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Finset.mem_range_succ_iff.1 hi)

/-- The weight decays faster than every power. -/
private lemma exists_pow_mul_expWeight_le (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, (1 + ‖z‖) ^ d * expWeight Q t z ≤ C := by
  have hout : ∀ᶠ z in cocompact ℂ, (1 + ‖z‖) ^ d * expWeight Q t z ≤ 2 ^ d := by
    rw [← Metric.cobounded_eq_cocompact]
    filter_upwards [hQ.growth (d / (2 * t)), tendsto_norm_cobounded_atTop.eventually_ge_atTop 1]
      with z h1 h2
    by_cases h : Q z = ⊤
    · simp [expWeight_of_eq_top h]
    have h3 : (d : ℝ) * Real.log ‖z‖ ≤ t * finitePart Q z := by
      rw [coe_le_iff_le_finitePart h, Real.log_pow] at h1
      have := mul_le_mul_of_nonneg_left h1 ht.le
      refine le_of_eq_of_le ?_ this
      push_cast
      field_simp
    have h4 : expWeight Q t z ≤ (‖z‖ ^ d)⁻¹ := by
      rw [expWeight_of_ne_top h, ← Real.exp_log (show 0 < ‖z‖ ^ d by positivity),
        ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
      linarith
    calc (1 + ‖z‖) ^ d * expWeight Q t z
        ≤ (2 * ‖z‖) ^ d * (‖z‖ ^ d)⁻¹ :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) d) h4
            (expWeight_nonneg _ _ _) (by positivity)
      _ = 2 ^ d := by
          rw [mul_pow, mul_inv_cancel_right₀ (pow_ne_zero _ (by linarith : ‖z‖ ≠ 0))]
  obtain ⟨K, hK, hKQ⟩ := mem_cocompact.1 hout
  have husc : UpperSemicontinuous fun z ↦ (1 + ‖z‖) ^ d * expWeight Q t z :=
    upperSemicontinuous_mul
      (Continuous.upperSemicontinuous (by fun_prop))
      (upperSemicontinuous_expWeight hQ.lowerSemicontinuous ht) (fun z ↦ by positivity)
      (expWeight_nonneg Q t)
  obtain ⟨B, hB⟩ := (husc.upperSemicontinuousOn K).bddAbove_of_isCompact hK
  refine ⟨max B (2 ^ d), le_max_of_le_right (by positivity), fun z ↦ ?_⟩
  by_cases hz : z ∈ K
  · exact le_max_of_le_left (hB ⟨z, hz, rfl⟩)
  · exact le_max_of_le_right (hKQ hz)

/-- A nonnegative function which decays like `(1 + |z|) ^ (-4)` is integrable. -/
private lemma integrable_areaMeasure_of_le {g : ℂ → ℝ} (hg : AEStronglyMeasurable g volume)
    (hg0 : ∀ z, 0 ≤ g z) {C : ℝ} (h : ∀ z, g z ≤ C * (1 + ‖z‖) ^ (-4 : ℝ)) :
    Integrable g areaMeasure := by
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  have hi : Integrable (fun z : ℂ ↦ (1 + ‖z‖) ^ (-4 : ℝ)) :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  refine (hi.const_mul C).mono' hg (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (hg0 z)]
  exact h z

/-- `x⁴ a ≤ B` gives `a ≤ B x ^ (-4)` for `x > 0`. -/
private lemma le_mul_rpow_neg_four {a B x : ℝ} (hx : 0 < x) (h : x ^ 4 * a ≤ B) :
    a ≤ B * x ^ (-4 : ℝ) := by
  rw [Real.rpow_neg hx.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx 4), mul_comm]
  exact h

/-- The truncated logarithm of a polynomial of degree `≤ t` is subharmonic of logarithmic
growth. -/
private lemma isSubharmonic_log_max_and_growth {p : Polynomial ℂ} {t ε : ℝ} (ht : 0 < t)
    (hp : (p.natDegree : ℝ) ≤ t) (hε : 0 < ε) (c : ℝ) :
    IsSubharmonic (fun z ↦ t⁻¹ * Real.log (max (‖p.eval z‖ ^ 2) ε) + c) ∧
      ∃ C : ℝ, ∀ z, t⁻¹ * Real.log (max (‖p.eval z‖ ^ 2) ε) + c ≤
        Real.posLog (‖z‖ ^ 2) + C := by
  refine ⟨isSubharmonic_log_max p (inv_nonneg.2 ht.le) hε c, ?_⟩
  obtain ⟨K, -, hKp⟩ := exists_norm_eval_le p
  set N := p.natDegree
  set B := max (K ^ 2) (max ε 1)
  have hB1 : 1 ≤ B := le_max_of_le_right (le_max_right _ _)
  refine ⟨t⁻¹ * Real.log B + 2 * Real.log 2 + c, fun z ↦ ?_⟩
  have h1 : max (‖p.eval z‖ ^ 2) ε ≤ B * (1 + ‖z‖) ^ (2 * N) := by
    have hx : 1 ≤ (1 + ‖z‖) ^ (2 * N) := one_le_pow₀ (by linarith [norm_nonneg z])
    refine max_le ?_ ?_
    · rw [mul_comm 2 N, pow_mul]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hKp z) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (le_max_of_le_right (le_max_left _ _)).trans
        (le_mul_of_one_le_right (by linarith) hx)
  have h2 : Real.log (1 + ‖z‖) ≤ Real.log 2 + Real.posLog ‖z‖ := by
    refine le_trans (le_max_right 0 _) ?_
    change Real.posLog (1 + ‖z‖) ≤ _
    simpa using Real.posLog_add (x := 1) (y := ‖z‖)
  have h3 : Real.log (max (‖p.eval z‖ ^ 2) ε) ≤
      Real.log B + t * (2 * (Real.log 2 + Real.posLog ‖z‖)) := by
    refine (Real.log_le_log (lt_max_of_lt_right hε) h1).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h4 : 0 ≤ Real.log 2 + Real.posLog ‖z‖ :=
      add_nonneg (Real.log_nonneg one_le_two) Real.posLog_nonneg
    have h5 : ((2 * N : ℕ) : ℝ) * Real.log (1 + ‖z‖) ≤
        t * (2 * (Real.log 2 + Real.posLog ‖z‖)) := by
      refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc t]
      refine mul_le_mul_of_nonneg_right ?_ h4
      push_cast
      linarith
    linarith
  have h6 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 ht.le)
  rw [mul_add, inv_mul_cancel_left₀ ht.ne'] at h6
  rw [Real.posLog_pow]
  push_cast
  linarith

/-! ### Upper semicontinuity of circle integrals -/

/-- A measurable function which is bounded on a circle is integrable on it. -/
private lemma circleIntegrable_of_measurable {f : ℂ → ℝ} (hf : Measurable f) {c : ℂ} {r C : ℝ}
    (h : ∀ x ∈ sphere c |r|, ‖f x‖ ≤ C) : CircleIntegrable f c r := by
  rw [CircleIntegrable, intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
    (hf.comp (continuous_circleMap c r).measurable).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ h _ (circleMap_mem_sphere' c r θ))

/-- The circle averages of an upper semicontinuous function which is bounded from below are upper
semicontinuous in the centre. -/
private lemma eventually_circleAverage_le {w : ℂ → ℝ} (hw : UpperSemicontinuous w) {m B r : ℝ}
    (hr : 0 < r) (hm : ∀ x, m ≤ w x) {z : ℂ} (hB : ∀ x ∈ closedBall z (r + 1), w x ≤ B)
    {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 z)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, Real.circleAverage w (x k) r ≤ Real.circleAverage w z r + η := by
  set μ := volume.restrict (Ioc 0 (2 * Real.pi)) with hμ
  set F : ℂ → ℝ → ℝ := fun c θ ↦ w (circleMap c r θ) - m with hF
  have hFm : ∀ c, Measurable (F c) := fun c ↦
    (hw.measurable.comp (continuous_circleMap c r).measurable).sub_const m
  have hF0 : ∀ c θ, 0 ≤ F c θ := fun c θ ↦ sub_nonneg.2 (hm _)
  have hFB : ∀ c, dist c z ≤ 1 → ∀ θ, F c θ ≤ B - m := fun c hc θ ↦ by
    refine sub_le_sub_right (hB _ ?_) m
    have h1 : dist (circleMap c r θ) c = r := by
      have := circleMap_mem_sphere' c r θ
      rwa [abs_of_pos hr, mem_sphere] at this
    exact mem_closedBall.2 ((dist_triangle _ c z).trans (by linarith))
  have hFi : ∀ c, dist c z ≤ 1 → Integrable (F c) μ := fun c hc ↦
    Integrable.of_bound (hFm c).aestronglyMeasurable (B - m)
      (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg (hF0 c θ)]; exact hFB c hc θ)
  have havg : ∀ c, dist c z ≤ 1 → Real.circleAverage w c r =
      (2 * Real.pi)⁻¹ * (∫ θ, F c θ ∂μ) + m := fun c hc ↦ by
    have h1 : (fun θ ↦ w (circleMap c r θ)) = fun θ ↦ F c θ + m := by ext θ; simp [hF]
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, ← hμ, h1,
      integral_add (hFi c hc) (integrable_const m), integral_const, smul_eq_mul, smul_eq_mul,
      mul_add, hμ, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le
      Real.two_pi_pos.le, sub_zero, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  have hxz : ∀ᶠ k in atTop, dist (x k) z ≤ 1 :=
    (tendsto_iff_dist_tendsto_zero.1 hx).eventually_le_const one_pos
  have hlim : ∀ θ, limsup (fun k ↦ ENNReal.ofReal (F (x k) θ)) atTop ≤ ENNReal.ofReal (F z θ) := by
    intro θ
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ limsup_le_of_le (h := ?_)
    have hc : Tendsto (fun k ↦ circleMap (x k) r θ) atTop (𝓝 (circleMap z r θ)) := by
      simp only [circleMap]
      exact hx.add_const _
    filter_upwards [hc.eventually (hw (circleMap z r θ) (w (circleMap z r θ) + δ)
      (lt_add_of_pos_right _ (NNReal.coe_pos.2 hδ)))] with k hk
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (hF0 z θ) δ.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hF]
    linarith
  have hfin : ∫⁻ _, ENNReal.ofReal (B - m) ∂μ ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hbd : ∀ᶠ k in atTop,
      (fun θ ↦ ENNReal.ofReal (F (x k) θ)) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal (B - m) := by
    filter_upwards [hxz] with k hk
    exact ae_of_all _ fun θ ↦ ENNReal.ofReal_le_ofReal (hFB _ hk θ)
  have h1 : limsup (fun k ↦ ∫⁻ θ, ENNReal.ofReal (F (x k) θ) ∂μ) atTop ≤
      ∫⁻ θ, ENNReal.ofReal (F z θ) ∂μ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hbd
    rw [← limsup_nat_add _ N]
    refine (limsup_lintegral_le (fun _ ↦ ENNReal.ofReal (B - m))
      (fun k ↦ (hFm (x (k + N))).ennreal_ofReal) (fun k ↦ hN _ (Nat.le_add_left N k))
      hfin).trans (lintegral_mono fun θ ↦ ?_)
    exact (limsup_nat_add (fun k ↦ ENNReal.ofReal (F (x k) θ)) N).trans_le (hlim θ)
  have hz1 : dist z z ≤ 1 := by simp
  have hconv : ∀ c, dist c z ≤ 1 →
      ∫⁻ θ, ENNReal.ofReal (F c θ) ∂μ = ENNReal.ofReal (∫ θ, F c θ ∂μ) := fun c hc ↦
    (ofReal_integral_eq_lintegral_ofReal (hFi c hc) (ae_of_all _ (hF0 c))).symm
  have h2 : ∀ᶠ k in atTop, ∫⁻ θ, ENNReal.ofReal (F (x k) θ) ∂μ <
      ENNReal.ofReal ((∫ θ, F z θ ∂μ) + 2 * Real.pi * η) := by
    refine eventually_lt_of_limsup_lt (h1.trans_lt ?_)
    rw [hconv z hz1, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg (hF0 z))]
    exact lt_add_of_pos_right _ (mul_pos Real.two_pi_pos hη)
  filter_upwards [h2, hxz] with k hk hk1
  rw [hconv _ hk1, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg (hF0 _))] at hk
  rw [havg _ hk1, havg z hz1]
  have h3 := mul_le_mul_of_nonneg_left hk.le (inv_nonneg.2 Real.two_pi_pos.le)
  rw [mul_add, inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at h3
  linarith

/-! ### The Vandermonde determinant -/

/-- The weighted Vandermonde determinant is upper semicontinuous. -/
private lemma upperSemicontinuous_vandermonde (hQ : LowerSemicontinuous Q) {n : ℕ} (hn : 0 < n) :
    UpperSemicontinuous (vandermonde Q n) := by
  refine upperSemicontinuous_mul (Continuous.upperSemicontinuous (by fun_prop))
    (upperSemicontinuous_prod _ (fun i ↦ ?_) fun i z ↦ expWeight_nonneg _ _ _)
    (fun z ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    fun z ↦ Finset.prod_nonneg fun _ _ ↦ expWeight_nonneg _ _ _
  intro x y hy
  exact (continuous_apply i).continuousAt.eventually
    (upperSemicontinuous_expWeight hQ (Nat.cast_pos.2 hn) (x i) y hy)

/-- If the droplet is nonempty, the weighted Vandermonde determinant takes positive values. -/
private lemma exists_vandermonde_pos (hQ : IsAdmissible Q) (hS : (droplet Q).Nonempty) (n : ℕ) :
    ∃ z : Fin n → ℂ, 0 < vandermonde Q n z := by
  obtain ⟨Λ, hΛo, hSΛ, hfin, -, -⟩ := hQ.smooth
  obtain ⟨a, ha⟩ := hS
  obtain ⟨r, hr, hrΛ⟩ := Metric.isOpen_iff.1 hΛo a (hSΛ ha)
  set z : Fin n → ℂ := fun i ↦ a + ((r * (i / (n + 1)) : ℝ) : ℂ) with hz
  have hzΛ : ∀ i, z i ∈ Λ := fun i ↦ hrΛ <| by
    have h1 : (i : ℝ) / (n + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast i.isLt.trans (Nat.lt_succ_self n)
    rw [mem_ball, dist_eq_norm, hz]
    simp only [add_sub_cancel_left, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_right hr h1
  have hinj : Function.Injective z := fun i j h ↦ by
    have h1 := Complex.ofReal_injective (add_left_cancel h)
    have h2 := mul_left_cancel₀ hr.ne' h1
    rw [div_left_inj₀ (by positivity)] at h2
    exact Fin.ext (by exact_mod_cast h2)
  refine ⟨z, mul_pos (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_)
    (Finset.prod_pos fun i _ ↦ expWeight_pos (hfin _ (hzΛ i)) _)⟩
  exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2
    (hinj.ne (Finset.mem_Ioi.1 hj).ne))) 2

/-- The Vandermonde determinant is bounded by a product of functions of one variable. -/
private lemma vandermonde_le (n : ℕ) (w : Fin n → ℂ) :
    vandermonde Q n w ≤ ∏ i, ((1 + ‖w i‖) ^ (4 * n) * expWeight Q n (w i)) := by
  set a : Fin n → ℝ := fun i ↦ 1 + ‖w i‖ with ha
  have ha1 : ∀ i, 1 ≤ a i := fun i ↦ le_add_of_nonneg_right (norm_nonneg _)
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun _ _ ↦ expWeight_nonneg _ _ _)
  have hcard : ∀ i : Fin n, ∀ x : ℝ, 1 ≤ x → ∏ _j ∈ Finset.Ioi i, x ≤ x ^ n := fun i x hx ↦ by
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hx ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  calc ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2
      ≤ ∏ i, ∏ j ∈ Finset.Ioi i, (a i ^ 2 * a j ^ 2) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
        rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        simp only [ha]
        nlinarith [norm_nonneg (w i), norm_nonneg (w j),
          mul_nonneg (norm_nonneg (w i)) (norm_nonneg (w j))]
    _ = (∏ i, ∏ _j ∈ Finset.Ioi i, a i ^ 2) * ∏ i, ∏ j ∈ Finset.Ioi i, a j ^ 2 := by
        simp_rw [Finset.prod_mul_distrib]
    _ ≤ (∏ i, (a i ^ 2) ^ n) * ∏ _i : Fin n, ∏ j, a j ^ 2 := by
        refine mul_le_mul
          (Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
            fun i _ ↦ hcard i _ (one_le_pow₀ (ha1 i)))
          (Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
            fun i _ ↦ ?_)
          (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg (sq_nonneg _) _)
        exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun _ _ ↦ sq_nonneg _) fun j _ _ ↦ one_le_pow₀ (ha1 j)
    _ = ∏ i, a i ^ (4 * n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_mul, ← pow_add]
        congr 1
        ring

/-- The factors of a symmetric product over the pairs `i < j` which contain the index `k`. -/
private lemma prod_Ioi_eq_prod_erase_mul {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) (k : Fin n) :
    ∏ i, ∏ j ∈ Finset.Ioi i, f i j = (∏ j ∈ Finset.univ.erase k, f k j) *
      ∏ i, ∏ j ∈ Finset.Ioi i, if i = k ∨ j = k then 1 else f i j := by
  have h1 : ∏ i, ∏ j ∈ Finset.Ioi i, (if i = k ∨ j = k then f i j else 1) =
      ∏ j ∈ Finset.univ.erase k, f k j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have h2 : ∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.Ioi i,
        (if i = k ∨ j = k then f i j else 1) = ∏ i ∈ Finset.Iio k, f k i := by
      have h3 : ∀ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.Ioi i,
          (if i = k ∨ j = k then f i j else 1) = if i < k then f k i else 1 := by
        intro i hi
        simp only [(Finset.mem_erase.1 hi).1, false_or, Finset.prod_ite_eq', Finset.mem_Ioi,
          hf i k]
      rw [Finset.prod_congr rfl h3, Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1
      ext i
      simp +contextual [ne_of_lt]
    rw [h2]
    simp only [true_or, ite_true]
    rw [← Finset.prod_union]
    · congr 1
      ext i
      simp [lt_or_lt_iff_ne, ne_comm]
    · exact Finset.disjoint_left.2 fun i hi hi' ↦
        lt_asymm (Finset.mem_Ioi.1 hi) (Finset.mem_Iio.1 hi')
  rw [← h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- The effect on `Vₙ` of moving one point. -/
private lemma vandermonde_update_mul {n : ℕ} (z : Fin n → ℂ) (k : Fin n) (x : ℂ) :
    vandermonde Q n (Function.update z k x) *
        ((∏ j ∈ Finset.univ.erase k, ‖z k - z j‖ ^ 2) * expWeight Q n (z k)) =
      vandermonde Q n z *
        ((∏ j ∈ Finset.univ.erase k, ‖x - z j‖ ^ 2) * expWeight Q n x) := by
  set w := Function.update z k x
  have hsym : ∀ v : Fin n → ℂ, ∀ i j, ‖v i - v j‖ ^ 2 = ‖v j - v i‖ ^ 2 := fun v i j ↦ by
    rw [norm_sub_rev]
  have hwk : w k = x := Function.update_self ..
  have hwj : ∀ j, j ≠ k → w j = z j := fun j hj ↦ Function.update_of_ne hj ..
  have hA : ∏ j ∈ Finset.univ.erase k, ‖w k - w j‖ ^ 2 =
      ∏ j ∈ Finset.univ.erase k, ‖x - z j‖ ^ 2 :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hwk, hwj j (Finset.mem_erase.1 hj).1]
  have hR : (∏ i, ∏ j ∈ Finset.Ioi i, if i = k ∨ j = k then 1 else ‖w i - w j‖ ^ 2) =
      ∏ i, ∏ j ∈ Finset.Ioi i, if i = k ∨ j = k then 1 else ‖z i - z j‖ ^ 2 := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [not_or] at h
      rw [hwj i h.1, hwj j h.2]
  have hE : ∏ i, expWeight Q n (w i) =
      expWeight Q n x * ∏ i ∈ Finset.univ.erase k, expWeight Q n (z i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hwk]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [hwj j (Finset.mem_erase.1 hj).1]
  have hE' := Finset.mul_prod_erase Finset.univ (fun i ↦ expWeight Q n (z i)) (Finset.mem_univ k)
  unfold vandermonde
  rw [prod_Ioi_eq_prod_erase_mul _ (hsym w) k, prod_Ioi_eq_prod_erase_mul _ (hsym z) k, hA, hR,
    hE, ← hE']
  ring

/-- A maximizer of `Vₙ` has distinct points, at which `Q` is finite. -/
private lemma fekete_points (hQ : IsAdmissible Q) (hS : (droplet Q).Nonempty) {n : ℕ}
    {z : Fin n → ℂ} (hz : ∀ w, vandermonde Q n w ≤ vandermonde Q n z) :
    0 < vandermonde Q n z ∧ Function.Injective z ∧ ∀ i, Q (z i) ≠ ⊤ := by
  obtain ⟨x, hx⟩ := exists_vandermonde_pos hQ hS n
  have hpos := hx.trans_le (hz x)
  refine ⟨hpos, fun i j h ↦ ?_, fun i hi ↦ ?_⟩
  · by_contra hij
    refine hpos.ne' (mul_eq_zero_of_left ?_ _)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.2 hlt) (by simp [h]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.2 hlt) (by simp [h]))
  · exact hpos.ne' (mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ i) (expWeight_of_eq_top hi _)))

/-- `e^{-sQ} e^{-tQ} = e^{-(s+t)Q}`. -/
theorem expWeight_mul (Q : ℂ → WithTop ℝ) (s t : ℝ) (z : ℂ) :
    expWeight Q s z * expWeight Q t z = expWeight Q (s + t) z := by
  unfold expWeight
  split_ifs
  · rw [mul_zero]
  · rw [← Real.exp_add]
    ring_nf

/-- Products of weighted polynomials: the degrees and the weights add. -/
theorem mul_mem_weightedPoly {s t : ℝ} {f g : ℂ → ℂ} (hf : f ∈ weightedPoly Q s)
    (hg : g ∈ weightedPoly Q t) :
    f * g ∈ weightedPoly Q (s + t) := by
  obtain ⟨p, hp, hpf⟩ := mem_weightedPoly_iff.1 hf
  obtain ⟨q, hq, hqg⟩ := mem_weightedPoly_iff.1 hg
  refine mem_weightedPoly_iff.2 ⟨p * q, ?_, fun z ↦ ?_⟩
  · by_cases h0 : p * q = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    have hp0 := left_ne_zero_of_mul h0
    have hq0 := right_ne_zero_of_mul h0
    rw [← Polynomial.natDegree_lt_iff_degree_lt h0, Nat.lt_ceil,
      Polynomial.natDegree_mul hp0 hq0, Nat.cast_add]
    exact add_lt_add (natDegree_lt_of_degree_lt_ceil hp0 hp) (natDegree_lt_of_degree_lt_ceil hq0 hq)
  · rw [Pi.mul_apply, ← hpf, ← hqg, Polynomial.eval_mul, add_div, ← expWeight_mul]
    push_cast
    ring

namespace IsAdmissible

/-- `SH_Q` is not empty. -/
theorem subharmonicMinorants_nonempty (hQ : IsAdmissible Q) :
    (subharmonicMinorants Q).Nonempty := by
  obtain ⟨m, hm⟩ := exists_coe_le_Q hQ
  exact ⟨_, const_mem_subharmonicMinorants hm⟩

/-- The members of `SH_Q` are below `Q̂`. -/
theorem le_equilibriumPotential (hQ : IsAdmissible Q) {u : ℂ → ℝ}
    (hu : u ∈ subharmonicMinorants Q) (z : ℂ) : u z ≤ equilibriumPotential Q z := by
  exact le_csSup (bddAbove_minorants hQ z) ⟨u, hu, rfl⟩

/-- `Q̂ ≤ Q`. -/
theorem equilibriumPotential_le (hQ : IsAdmissible Q) (z : ℂ) :
    (equilibriumPotential Q z : WithTop ℝ) ≤ Q z := by
  by_cases h : Q z = ⊤
  · rw [h]
    exact le_top
  rw [coe_le_iff_le_finitePart h]
  refine csSup_le (hQ.subharmonicMinorants_nonempty.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (coe_le_iff_le_finitePart h).1 (hu.2.2 z)

/-- A point where a member of `SH_Q` touches `Q` belongs to the droplet. -/
theorem mem_droplet_of_eq (hQ : IsAdmissible Q) {u : ℂ → ℝ} (hu : u ∈ subharmonicMinorants Q)
    {z : ℂ} (hz : Q z = (u z : WithTop ℝ)) : z ∈ droplet Q := by
  refine le_antisymm (hz.le.trans ?_) (hQ.equilibriumPotential_le z)
  exact WithTop.coe_le_coe.2 (hQ.le_equilibriumPotential hu z)

/-- The droplet is not empty. -/
theorem droplet_nonempty (hQ : IsAdmissible Q) : (droplet Q).Nonempty := by
  obtain ⟨z₁, hz₁, hmin⟩ := exists_forall_le_Q hQ
  have hm : ∀ z, (finitePart Q z₁ : WithTop ℝ) ≤ Q z :=
    fun z ↦ (coe_finitePart hz₁).le.trans (hmin z)
  exact ⟨z₁, hQ.mem_droplet_of_eq (const_mem_subharmonicMinorants hm) (coe_finitePart hz₁).symm⟩

/-- `Q̂(z) ≤ log⁺ |z|² + C`. -/
theorem exists_equilibriumPotential_le (hQ : IsAdmissible Q) :
    ∃ C : ℝ, ∀ z, equilibriumPotential Q z ≤ Real.posLog (‖z‖ ^ 2) + C := by
  obtain ⟨C, hC⟩ := exists_bound_minorants hQ
  refine ⟨C, fun z ↦ csSup_le (hQ.subharmonicMinorants_nonempty.image _) ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hC u hu z

/-- **Touching argument.** If `u` is subharmonic and of logarithmic growth, then `u - Q` attains its
maximum at a point of the droplet. -/
theorem exists_mem_droplet_forall_sub_le (hQ : IsAdmissible Q) {u : ℂ → ℝ} (hu : IsSubharmonic u)
    (hg : ∃ C : ℝ, ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) : ∃ z₁ ∈ droplet Q, ∀ z,
      (u z : WithTop ℝ) ≤ Q z + ((u z₁ - finitePart Q z₁ : ℝ) : WithTop ℝ) := by
  set F : ℂ → ℝ := fun z ↦ Real.exp (u z) * expWeight Q 1 z with hF
  have husc : UpperSemicontinuous F :=
    upperSemicontinuous_mul
      (Real.continuous_exp.comp_upperSemicontinuous hu.upperSemicontinuous Real.exp_monotone)
      (upperSemicontinuous_expWeight hQ.lowerSemicontinuous one_pos)
      (fun _ ↦ (Real.exp_pos _).le) (expWeight_nonneg Q 1)
  have hFQ : ∀ z, Q z ≠ ⊤ → F z = Real.exp (u z - finitePart Q z) := fun z hz ↦ by
    simp only [hF, expWeight_of_ne_top hz, one_mul, ← Real.exp_add, ← sub_eq_add_neg]
  obtain ⟨z₀, hz₀⟩ := hQ.exists_ne_top
  have hF0 : 0 < F z₀ := mul_pos (Real.exp_pos _) (expWeight_pos hz₀ _)
  have hdecay : ∀ᶠ z in cocompact ℂ, F z ≤ F z₀ := by
    obtain ⟨C, hC⟩ := hg
    rw [← Metric.cobounded_eq_cocompact]
    filter_upwards [hQ.growth 2, tendsto_norm_cobounded_atTop.eventually_ge_atTop 1,
      tendsto_log_norm_sq.eventually_ge_atTop (C - Real.log (F z₀))] with z h1 h2 h3
    by_cases hz : Q z = ⊤
    · simpa [hF, expWeight_of_eq_top hz] using hF0.le
    rw [coe_le_iff_le_finitePart hz] at h1
    have h4 := hC z
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact one_le_pow₀ h2)] at h4
    rw [hFQ z hz, ← Real.exp_log hF0, Real.exp_le_exp]
    linarith
  obtain ⟨z₁, hmax⟩ := exists_forall_le_of_upperSemicontinuous husc z₀ hdecay
  have hz₁ : Q z₁ ≠ ⊤ := fun h ↦ by
    have := hF0.trans_le (hmax z₀)
    simp [hF, expWeight_of_eq_top h] at this
  set m := u z₁ - finitePart Q z₁ with hm
  have hle : ∀ z, (u z : WithTop ℝ) ≤ Q z + (m : WithTop ℝ) := fun z ↦ by
    by_cases hz : Q z = ⊤
    · rw [hz, WithTop.top_add]
      exact le_top
    have h1 := hmax z
    rw [hFQ z hz, hFQ z₁ hz₁, Real.exp_le_exp] at h1
    rw [← coe_finitePart hz, ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith
  have hmem : (fun z ↦ u z - m) ∈ subharmonicMinorants Q := by
    refine ⟨?_, ?_, fun z ↦ ?_⟩
    · simpa [sub_eq_add_neg] using hu.combination hu zero_le_one le_rfl (-m)
    · obtain ⟨C, hC⟩ := hg
      exact ⟨C - m, fun z ↦ by linarith [hC z]⟩
    · by_cases hz : Q z = ⊤
      · rw [hz]
        exact le_top
      have h1 := hle z
      rw [← coe_finitePart hz, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      rw [coe_le_iff_le_finitePart hz]
      linarith
  refine ⟨z₁, hQ.mem_droplet_of_eq hmem ?_, hle⟩
  rw [← coe_finitePart hz₁, hm, sub_sub_cancel]

/-- A subharmonic function of logarithmic growth which is `≤ Q + c` on the droplet is `≤ Q̂ + c` on
the plane. -/
theorem le_equilibriumPotential_of_le_on_droplet (hQ : IsAdmissible Q) {u : ℂ → ℝ}
    (hu : IsSubharmonic u) (hg : ∃ C : ℝ, ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) {c : ℝ}
    (h : ∀ z ∈ droplet Q, u z ≤ finitePart Q z + c) (z : ℂ) :
    u z ≤ equilibriumPotential Q z + c := by
  obtain ⟨z₁, hz₁, hle⟩ := hQ.exists_mem_droplet_forall_sub_le hu hg
  have hm : u z₁ - finitePart Q z₁ ≤ c := by linarith [h z₁ hz₁]
  have hmem : (fun z ↦ u z - c) ∈ subharmonicMinorants Q := by
    refine ⟨?_, ?_, fun x ↦ ?_⟩
    · simpa [sub_eq_add_neg] using hu.combination hu zero_le_one le_rfl (-c)
    · obtain ⟨C, hC⟩ := hg
      exact ⟨C - c, fun x ↦ by linarith [hC x]⟩
    · by_cases hx : Q x = ⊤
      · rw [hx]
        exact le_top
      have h1 := hle x
      rw [← coe_finitePart hx, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      rw [coe_le_iff_le_finitePart hx]
      linarith
  have := hQ.le_equilibriumPotential hmem z
  linarith

/-- The droplet is bounded. -/
theorem isBounded_droplet (hQ : IsAdmissible Q) : IsBounded (droplet Q) := by
  obtain ⟨C, hC⟩ := hQ.exists_equilibriumPotential_le
  rw [isBounded_def]
  filter_upwards [hQ.growth 2, tendsto_norm_cobounded_atTop.eventually_ge_atTop 1,
    tendsto_log_norm_sq.eventually_gt_atTop C] with z h1 h2 h3 hz
  rw [show Q z = _ from hz, WithTop.coe_le_coe] at h1
  have h4 := hC z
  rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact one_le_pow₀ h2)] at h4
  linarith

/-- `Q̂` is lower semicontinuous, as a supremum of continuous functions. -/
theorem lowerSemicontinuous_equilibriumPotential (hQ : IsAdmissible Q) :
    LowerSemicontinuous (equilibriumPotential Q) := by
  intro z y hy
  obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ :=
    exists_lt_of_lt_csSup (hQ.subharmonicMinorants_nonempty.image _) hy
  obtain ⟨v, hv, hvc, huv⟩ := exists_continuous_minorant hQ.lowerSemicontinuous hQ.growth hu
    (half_pos (sub_pos.2 hyu))
  have hyv : y < v z := by
    have := huv z
    simp only at hyu this
    linarith
  filter_upwards [hvc.continuousAt.eventually_const_lt hyv] with x hx
  exact hx.trans_le (hQ.le_equilibriumPotential hv x)

/-- `Q̂` belongs to `SH_Q`. -/
theorem equilibriumPotential_mem (hQ : IsAdmissible Q) :
    equilibriumPotential Q ∈ subharmonicMinorants Q := by
  set V := equilibriumPotential Q
  obtain ⟨m, hm⟩ := exists_coe_le_Q hQ
  have hmV : ∀ x, m ≤ V x :=
    fun x ↦ hQ.le_equilibriumPotential (const_mem_subharmonicMinorants hm) x
  obtain ⟨C, hC⟩ := hQ.exists_equilibriumPotential_le
  set G : ℂ → ℝ := fun z ↦ Real.log (max 1 (‖z‖ ^ 2)) + C with hG
  have hVG : ∀ x, V x ≤ G x := fun x ↦ by
    simpa only [hG, ← Real.posLog_eq_log_max_one (sq_nonneg ‖x‖)] using hC x
  have hGc : Continuous G :=
    ((continuous_const.max (by fun_prop)).log fun x ↦
      (zero_lt_one.trans_le (le_max_left _ _)).ne').add continuous_const
  have hbdd : ∀ z, IsBoundedUnder (· ≤ ·) (𝓝 z) V := fun z ↦
    (hGc.tendsto z).isBoundedUnder_le.mono_le (Eventually.of_forall hVG)
  have hcob : ∀ z, IsCoboundedUnder (· ≤ ·) (𝓝 z) V := fun z ↦
    (isBoundedUnder_of ⟨m, hmV⟩ : IsBoundedUnder (· ≥ ·) (𝓝 z) V).isCoboundedUnder_le
  set w : ℂ → ℝ := fun z ↦ limsup V (𝓝 z)
  have hVw : ∀ z, V z ≤ w z := fun z ↦
    le_limsup_of_frequently_le
      ((show ∃ᶠ x in pure z, V z ≤ V x by simp).filter_mono (pure_le_nhds z)) (hbdd z)
  have husc : UpperSemicontinuous w := by
    intro z y hy
    obtain ⟨y', h1, h2⟩ := exists_between hy
    have h3 := eventually_lt_of_limsup_lt h1 (hbdd z)
    filter_upwards [eventually_eventually_nhds.2 h3] with x hx
    exact (limsup_le_of_le (hcob x) (hx.mono fun _ ↦ le_of_lt)).trans_lt h2
  have hwG : ∀ z, w z ≤ G z := fun z ↦ by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ limsup_le_of_le (hcob z) ?_
    filter_upwards [hGc.continuousAt.eventually_lt_const hb] with x hx
    exact (hVG x).trans hx.le
  have hmw : ∀ x, m ≤ w x := fun x ↦ (hmV x).trans (hVw x)
  have hci : ∀ f : ℂ → ℝ, Measurable f → (∀ x, m ≤ f x) → (∀ x, f x ≤ G x) →
      ∀ c r, CircleIntegrable f c r := fun f hf h1 h2 c r ↦ by
    obtain ⟨B, hB⟩ := (isCompact_sphere c |r|).bddAbove_image hGc.continuousOn
    refine circleIntegrable_of_measurable hf (C := |m| + |B|) fun x hx ↦ ?_
    have h3 : f x ≤ B := (h2 x).trans (hB ⟨x, hx, rfl⟩)
    exact abs_le.2 ⟨by linarith [neg_abs_le m, abs_nonneg B, h1 x],
      by linarith [le_abs_self B, abs_nonneg m]⟩
  have hVavg : ∀ x r, 0 < r → V x ≤ Real.circleAverage w x r := fun x r hr ↦ by
    refine csSup_le (hQ.subharmonicMinorants_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine (hu.1.le_circleAverage x r hr).trans ?_
    refine Real.circleAverage_mono (hu.1.circleIntegrable x r hr)
      (hci w husc.measurable hmw hwG x r) fun y _ ↦ ?_
    exact (hQ.le_equilibriumPotential hu y).trans (hVw y)
  have hsub : IsSubharmonic w := by
    refine ⟨husc, fun z r _ ↦ hci w husc.measurable hmw hwG z r, fun z r hr ↦ ?_⟩
    have hseq : ∀ k : ℕ, ∃ x, dist x z < 1 / (k + 1) ∧ w z - 1 / (k + 1) < V x := fun k ↦ by
      have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
      have h1 := frequently_lt_of_lt_limsup (hcob z) (show w z - 1 / (k + 1) < limsup V (𝓝 z) from
        sub_lt_self _ hk)
      obtain ⟨x, h2, h3⟩ := (h1.and_eventually (ball_mem_nhds z hk)).exists
      exact ⟨x, h3, h2⟩
    choose x hxd hxV using hseq
    have hx : Tendsto x atTop (𝓝 z) := tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hxd k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨B, hB⟩ := (isCompact_closedBall z (r + 1)).bddAbove_image hGc.continuousOn
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have h1 := eventually_circleAverage_le husc hr hmw
      (fun y hy ↦ (hwG y).trans (hB ⟨y, hy, rfl⟩)) hx hη
    have h2 : Tendsto (fun k : ℕ ↦ w z - 1 / ((k : ℝ) + 1)) atTop (𝓝 (w z)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (w z)
    refine le_of_tendsto h2 ?_
    filter_upwards [h1] with k hk
    exact ((hxV k).le.trans (hVavg (x k) r hr)).trans hk
  have hgrowth : ∃ C : ℝ, ∀ z, w z ≤ Real.posLog (‖z‖ ^ 2) + C :=
    ⟨C, fun z ↦ by simpa only [hG, ← Real.posLog_eq_log_max_one (sq_nonneg ‖z‖)] using hwG z⟩
  have hwQ : ∀ z, (w z : WithTop ℝ) ≤ Q z := by
    obtain ⟨z₁, hz₁, hle⟩ := hQ.exists_mem_droplet_forall_sub_le hsub hgrowth
    obtain ⟨Λ, hΛo, hSΛ, hfin, hcd, -⟩ := hQ.smooth
    have hΛ : Λ ∈ 𝓝 z₁ := hΛo.mem_nhds (hSΛ hz₁)
    have h1 : w z₁ ≤ finitePart Q z₁ := by
      have hc := hcd.continuousOn.continuousAt hΛ
      refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ limsup_le_of_le (hcob z₁) ?_
      filter_upwards [hc.eventually_lt_const hb, hΛ] with x hx hxΛ
      exact ((coe_le_iff_le_finitePart (hfin x hxΛ)).1 (hQ.equilibriumPotential_le x)).trans hx.le
    intro z
    refine (hle z).trans ?_
    exact (add_le_add le_rfl (WithTop.coe_le_coe.2 (sub_nonpos.2 h1))).trans_eq (add_zero _)
  have hwmem : w ∈ subharmonicMinorants Q := ⟨hsub, hgrowth, hwQ⟩
  have hVw' : V = w := funext fun z ↦ le_antisymm (hVw z) (hQ.le_equilibriumPotential hwmem z)
  rw [hVw']
  exact hwmem

/-- `Q̂` is continuous. -/
theorem continuous_equilibriumPotential (hQ : IsAdmissible Q) :
    Continuous (equilibriumPotential Q) := by
  exact continuous_iff_lower_upperSemicontinuous.2
    ⟨hQ.lowerSemicontinuous_equilibriumPotential,
      hQ.equilibriumPotential_mem.1.upperSemicontinuous⟩

/-- The droplet is compact. -/
theorem isCompact_droplet (hQ : IsAdmissible Q) : IsCompact (droplet Q) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ hQ.isBounded_droplet
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have h1 : (equilibriumPotential Q z : WithTop ℝ) < Q z :=
    lt_of_le_of_ne (hQ.equilibriumPotential_le z) (Ne.symm hz)
  obtain ⟨c, h2, h3⟩ : ∃ c : ℝ, equilibriumPotential Q z < c ∧ (c : WithTop ℝ) < Q z := by
    by_cases h : Q z = ⊤
    · exact ⟨_, lt_add_one _, h ▸ WithTop.coe_lt_top _⟩
    rw [← coe_finitePart h, WithTop.coe_lt_coe] at h1
    obtain ⟨c, h2, h3⟩ := exists_between h1
    exact ⟨c, h2, by rwa [← coe_finitePart h, WithTop.coe_lt_coe]⟩
  filter_upwards [hQ.lowerSemicontinuous z _ h3,
    hQ.continuous_equilibriumPotential.continuousAt.eventually_lt_const h2] with x
    (hx : (c : WithTop ℝ) < Q x) hx' hxS
  rw [show Q x = _ from hxS, WithTop.coe_lt_coe] at hx
  exact lt_asymm hx hx'

/-- The weighted polynomials form a space of square integrable functions. -/
theorem isL2Space_weightedPoly (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) :
    IsL2Space areaMeasure (weightedPoly Q t) := by
  have hsq : ∀ z, expWeight Q (t / 2) z ^ 2 = expWeight Q t z := fun z ↦ by
    rw [sq, expWeight_mul, add_halves]
  refine ⟨?_, fun f hf ↦ ?_, fun f hf h0 ↦ ?_⟩
  · have : FiniteDimensional ℂ (Polynomial.degreeLT ℂ ⌈t⌉₊) :=
      (Polynomial.degreeLTEquiv ℂ ⌈t⌉₊).symm.finiteDimensional
    exact Module.Finite.map _ _
  · obtain ⟨p, -, hpf⟩ := mem_weightedPoly_iff.1 hf
    have hfm : Measurable f := by
      rw [← funext hpf]
      exact p.continuous.measurable.mul (Complex.measurable_ofReal.comp
        (upperSemicontinuous_expWeight hQ.lowerSemicontinuous (half_pos ht)).measurable)
    have hfa : AEStronglyMeasurable f areaMeasure := hfm.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hfa]
    obtain ⟨K, -, hKp⟩ := exists_norm_eval_le p
    obtain ⟨B, -, hB⟩ := exists_pow_mul_expWeight_le hQ ht (2 * p.natDegree + 4)
    refine integrable_areaMeasure_of_le (hfm.norm.pow_const 2).aestronglyMeasurable
      (fun z ↦ sq_nonneg _) (C := K ^ 2 * B) fun z ↦ ?_
    have hx : (0 : ℝ) < 1 + ‖z‖ := by positivity
    refine le_mul_rpow_neg_four hx ?_
    rw [← hpf z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (expWeight_nonneg _ _ _),
      mul_pow, hsq]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hKp z) 2
    calc (1 + ‖z‖) ^ 4 * (‖p.eval z‖ ^ 2 * expWeight Q t z)
        ≤ (1 + ‖z‖) ^ 4 * ((K * (1 + ‖z‖) ^ p.natDegree) ^ 2 * expWeight Q t z) := by
          have := expWeight_nonneg Q t z
          gcongr
      _ = K ^ 2 * ((1 + ‖z‖) ^ (2 * p.natDegree + 4) * expWeight Q t z) := by ring
      _ ≤ K ^ 2 * B := mul_le_mul_of_nonneg_left (hB z) (sq_nonneg _)
  · obtain ⟨p, -, hpf⟩ := mem_weightedPoly_iff.1 hf
    suffices hp : p = 0 by
      ext z
      rw [← hpf z, hp]
      simp
    by_contra hp
    obtain ⟨Λ, hΛo, hSΛ, hfin, -, -⟩ := hQ.smooth
    have h1 : volume {z | f z ≠ 0} = 0 := by
      rw [areaMeasure, Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq
        (ENNReal.ofReal_pos.2 (inv_pos.2 Real.pi_pos)).ne'] at h0
      exact ae_iff.1 h0
    have h2 : volume {z | p.IsRoot z} = 0 :=
      (Polynomial.finite_setOfPred_isRoot hp).measure_zero _
    refine (hΛo.measure_pos volume (hQ.droplet_nonempty.mono hSΛ)).ne'
      (measure_mono_null (fun z hz ↦ ?_) (measure_union_null h1 h2))
    by_cases hr : p.IsRoot z
    · exact Or.inr hr
    refine Or.inl fun hfz ↦ ?_
    rw [← hpf z, mul_eq_zero, Complex.ofReal_eq_zero] at hfz
    exact hfz.elim hr (expWeight_pos (hfin z hz) _).ne'

/-- **Lemma 2.8**, the maximum principle: a weighted polynomial which is bounded by `M` on the
droplet is bounded by `M e^{-t(Q - Q̂)/2}` on the plane. -/
theorem lemma2_8 (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ}
    (hf : f ∈ weightedPoly Q t) {M : ℝ} (hM : ∀ z ∈ droplet Q, ‖f z‖ ≤ M) (z : ℂ) :
    ‖f z‖ ≤ M * gapWeight Q (t / 2) z := by
  obtain ⟨p, hpd, hpf⟩ := mem_weightedPoly_iff.1 hf
  have hg0 : 0 ≤ gapWeight Q (t / 2) z := gapWeight_nonneg Q (t / 2) z
  obtain ⟨a, ha⟩ := hQ.droplet_nonempty
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ha)
  have key : ∀ M', M < M' → ‖f z‖ ≤ M' * gapWeight Q (t / 2) z := by
    intro M' hM'
    have hM'0 : 0 < M' := hM0.trans_lt hM'
    by_cases hz : Q z = ⊤
    · simp [← hpf z, expWeight_of_eq_top hz, gapWeight, hz]
    by_cases hpz : p.eval z = 0
    · rw [← hpf z, hpz, zero_mul, norm_zero]
      exact mul_nonneg hM'0.le hg0
    have hp0 : p ≠ 0 := fun h ↦ hpz (by simp [h])
    obtain ⟨m, hm⟩ := exists_coe_le_Q hQ
    set ε := M' ^ 2 * Real.exp (t * m)
    have hε0 : 0 < ε := mul_pos (pow_pos hM'0 2) (Real.exp_pos _)
    have hu := isSubharmonic_log_max_and_growth ht (natDegree_lt_of_degree_lt_ceil hp0 hpd).le hε0
      (-(t⁻¹ * Real.log (M' ^ 2)))
    have hnorm : ∀ x, Q x ≠ ⊤ → ‖f x‖ ^ 2 = ‖p.eval x‖ ^ 2 * Real.exp (-(t * finitePart Q x)) := by
      intro x hx
      rw [← hpf x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (expWeight_nonneg _ _ _),
        mul_pow, sq (expWeight _ _ _), expWeight_mul, add_halves, expWeight_of_ne_top hx]
    have hS : ∀ x ∈ droplet Q, t⁻¹ * Real.log (max (‖p.eval x‖ ^ 2) ε) +
        -(t⁻¹ * Real.log (M' ^ 2)) ≤ finitePart Q x + 0 := by
      intro x hx
      have hxfin : Q x ≠ ⊤ := by
        rw [show Q x = _ from hx]
        exact WithTop.coe_ne_top
      have h1 : ‖p.eval x‖ ^ 2 ≤ M' ^ 2 * Real.exp (t * finitePart Q x) := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans hM'.le) 2
        rwa [hnorm x hxfin, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)] at h2
      have h3 : ε ≤ M' ^ 2 * Real.exp (t * finitePart Q x) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left ((coe_le_iff_le_finitePart hxfin).1 (hm x)) ht.le
      have h4 := Real.log_le_log (lt_max_of_lt_right hε0) (max_le h1 h3)
      rw [Real.log_mul (pow_ne_zero _ hM'0.ne') (Real.exp_ne_zero _), Real.log_exp] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 ht.le)
      rw [mul_add, inv_mul_cancel_left₀ ht.ne'] at h5
      linarith
    have h1 := hQ.le_equilibriumPotential_of_le_on_droplet hu.1 hu.2 hS z
    have h2 : ‖p.eval z‖ ^ 2 ≤ M' ^ 2 * Real.exp (t * equilibriumPotential Q z) := by
      have hpos : 0 < ‖p.eval z‖ ^ 2 := pow_pos (norm_pos_iff.2 hpz) 2
      have h3 := Real.log_le_log hpos (le_max_left _ ε)
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 ht.le)
      have h5 : t⁻¹ * Real.log (‖p.eval z‖ ^ 2) ≤
          t⁻¹ * (Real.log (M' ^ 2) + t * equilibriumPotential Q z) := by
        rw [mul_add, inv_mul_cancel_left₀ ht.ne']
        linarith
      have h6 := le_of_mul_le_mul_left h5 (inv_pos.2 ht)
      rwa [← Real.log_le_log_iff hpos (by positivity),
        Real.log_mul (pow_ne_zero _ hM'0.ne') (Real.exp_ne_zero _), Real.log_exp]
    have h7 : ‖f z‖ ^ 2 ≤ (M' * gapWeight Q (t / 2) z) ^ 2 := by
      have h8 : gapWeight Q (t / 2) z ^ 2 =
          Real.exp (t * equilibriumPotential Q z) * Real.exp (-(t * finitePart Q z)) := by
        rw [gapWeight, ite_eq_right hz, sq, ← Real.exp_add, ← Real.exp_add]
        ring_nf
      rw [hnorm z hz, mul_pow, h8, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM'0.le hg0)).1 h7
  have hlim : Tendsto (fun M' ↦ M' * gapWeight Q (t / 2) z) (𝓝[>] M)
      (𝓝 (M * gapWeight Q (t / 2) z)) :=
    ((continuous_mul_const _).tendsto M).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

/-- `∫ e^{-t(Q - Q̂)} dA` is bounded for `t ≥ 1`. -/
theorem exists_integral_gapWeight_le (hQ : IsAdmissible Q) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    Integrable (gapWeight Q t) areaMeasure ∧ ∫ z, gapWeight Q t z ∂areaMeasure ≤ C := by
  have hg : ∀ t z, gapWeight Q t z =
      expWeight Q t z * Real.exp (t * equilibriumPotential Q z) := fun t z ↦ by
    unfold gapWeight expWeight
    split_ifs
    · rw [zero_mul]
    · rw [← Real.exp_add]
      ring_nf
  have hg0 : ∀ t z, 0 ≤ gapWeight Q t z := gapWeight_nonneg Q
  have hgm : ∀ t, 0 < t → AEStronglyMeasurable (gapWeight Q t) volume := fun t ht ↦ by
    rw [funext (hg t)]
    exact ((upperSemicontinuous_expWeight hQ.lowerSemicontinuous ht).measurable.mul
      (Real.continuous_exp.comp
        (hQ.continuous_equilibriumPotential.const_mul t)).measurable).aestronglyMeasurable
  have hmono : ∀ t, 1 ≤ t → ∀ z, gapWeight Q t z ≤ gapWeight Q 1 z := fun t ht z ↦ by
    unfold gapWeight
    split_ifs with h
    · exact le_rfl
    have h1 := (coe_le_iff_le_finitePart h).1 (hQ.equilibriumPotential_le z)
    exact Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right ht (sub_nonneg.2 h1)))
  obtain ⟨C, hC⟩ := hQ.exists_equilibriumPotential_le
  obtain ⟨B, -, hB⟩ := exists_pow_mul_expWeight_le hQ one_pos 6
  have hi : Integrable (gapWeight Q 1) areaMeasure := by
    refine integrable_areaMeasure_of_le (hgm 1 one_pos) (hg0 1) (C := Real.exp C * B) fun z ↦ ?_
    have hx : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have h1 : Real.exp (equilibriumPotential Q z) ≤ Real.exp C * (1 + ‖z‖) ^ 2 := by
      have h2 : Real.posLog (‖z‖ ^ 2) ≤ Real.log ((1 + ‖z‖) ^ 2) := by
        rw [Real.posLog_eq_log_max_one (sq_nonneg _)]
        refine Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
          (max_le (one_le_pow₀ (by linarith [norm_nonneg z])) ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      refine (Real.exp_le_exp.2 ((hC z).trans (add_le_add h2 le_rfl))).trans_eq ?_
      rw [Real.exp_add, Real.exp_log (pow_pos hx 2), mul_comm]
    refine le_mul_rpow_neg_four hx ?_
    rw [hg, one_mul]
    have := expWeight_nonneg Q 1 z
    calc (1 + ‖z‖) ^ 4 * (expWeight Q 1 z * Real.exp (equilibriumPotential Q z))
        ≤ (1 + ‖z‖) ^ 4 * (expWeight Q 1 z * (Real.exp C * (1 + ‖z‖) ^ 2)) := by gcongr
      _ = Real.exp C * ((1 + ‖z‖) ^ 6 * expWeight Q 1 z) := by ring
      _ ≤ Real.exp C * B := mul_le_mul_of_nonneg_left (hB z) (Real.exp_pos _).le
  refine ⟨∫ z, gapWeight Q 1 z ∂areaMeasure, fun t ht ↦ ?_⟩
  have hit : Integrable (gapWeight Q t) areaMeasure := by
    refine hi.mono' ((hgm t (one_pos.trans_le ht)).smul_measure _)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg0 t z)]
    exact hmono t ht z
  exact ⟨hit, integral_mono hit hi (hmono t ht)⟩

/-- Fekete sets exist. -/
theorem exists_isFekete (hQ : IsAdmissible Q) (n : ℕ) : ∃ F, IsFekete Q n F := by
  suffices h : ∃ z : Fin n → ℂ, ∀ w, vandermonde Q n w ≤ vandermonde Q n z by
    obtain ⟨z, hz⟩ := h
    exact ⟨Finset.univ.image z, z, by simp, hz⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun w ↦ (congrArg _ (Subsingleton.elim w 0)).le⟩
  obtain ⟨x, hx⟩ := exists_vandermonde_pos hQ hQ.droplet_nonempty n
  refine exists_forall_le_of_upperSemicontinuous
    (upperSemicontinuous_vandermonde hQ.lowerSemicontinuous hn) x ?_
  obtain ⟨C, hC0, hC⟩ := exists_pow_mul_expWeight_le hQ (Nat.cast_pos.2 hn) (4 * n + 1)
  have hbound : ∀ w : Fin n → ℂ, vandermonde Q n w ≤ C ^ n / (1 + ‖w‖) := fun w ↦ by
    have h1 : ∀ i, (1 + ‖w i‖) ^ (4 * n) * expWeight Q n (w i) ≤ C / (1 + ‖w i‖) := fun i ↦ by
      rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_succ]
      exact hC (w i)
    refine (vandermonde_le n w).trans ((Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (by positivity) (expWeight_nonneg _ _ _)) fun i _ ↦ h1 i).trans ?_)
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine div_le_div_of_nonneg_left (pow_nonneg hC0 n) (by positivity) ?_
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖w i‖) Finset.univ_nonempty
    have h2 : ‖w‖ ≤ ‖w i‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ hi j (Finset.mem_univ j)
    refine (add_le_add le_rfl h2).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun j _ ↦
      le_add_of_nonneg_right (norm_nonneg _))
  have hlim : Tendsto (fun w : Fin n → ℂ ↦ C ^ n / (1 + ‖w‖)) (cocompact _) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ 1 tendsto_norm_cobounded_atTop)
  filter_upwards [hlim.eventually_le_const hx] with w hw
  exact (hbound w).trans hw

/-- An `n`-Fekete set has `n` points. -/
theorem card_fekete (hQ : IsAdmissible Q) {n : ℕ} {F : Finset ℂ} (hF : IsFekete Q n F) :
    F.card = n := by
  obtain ⟨z, hFz, hz⟩ := hF
  have hinj := (fekete_points hQ hQ.droplet_nonempty hz).2.1
  have hF' : F = Finset.univ.image z := Finset.coe_injective (by simpa using hFz)
  rw [hF', Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The weighted Lagrange functions `ℓⱼ` of a Fekete set, formula (6.2), with the estimate (6.3)
and Lagrange's interpolation formula. -/
theorem exists_lagrange (hQ : IsAdmissible Q) {n : ℕ} {F : Finset ℂ} (hF : IsFekete Q n F) :
    ∃ l : ℂ → ℂ → ℂ, (∀ a ∈ F, l a ∈ weightedPoly Q n) ∧
      (∀ a ∈ F, ∀ b ∈ F, l a b = if a = b then 1 else 0) ∧
      (∀ a ∈ F, ∀ z, ‖l a z‖ ≤ gapWeight Q ((n : ℝ) / 2) z) ∧
      ∀ f ∈ weightedPoly Q n, ∀ z, f z = ∑ a ∈ F, f a * l a z := by
  have hcard := hQ.card_fekete hF
  obtain ⟨z, hFz, hz⟩ := hF
  obtain ⟨hpos, hinj, hfin⟩ := fekete_points hQ hQ.droplet_nonempty hz
  have hF' : F = Finset.univ.image z := Finset.coe_injective (by simpa using hFz)
  have hmemF : ∀ a ∈ F, ∃ k, z k = a := fun a ha ↦ by
    rw [← Finset.mem_coe, hFz] at ha
    exact ha
  have hafin : ∀ a ∈ F, Q a ≠ ⊤ := fun a ha ↦ by
    obtain ⟨k, rfl⟩ := hmemF a ha
    exact hfin k
  set e : ℂ → ℝ := expWeight Q ((n : ℝ) / 2) with he
  have he0 : ∀ a ∈ F, (e a : ℂ) ≠ 0 := fun a ha ↦
    Complex.ofReal_ne_zero.2 (expWeight_pos (hafin a ha) _).ne'
  set l : ℂ → ℂ → ℂ := fun a x ↦ (Lagrange.basis F id a).eval x * e x / e a with hl
  have hmem : ∀ a ∈ F, l a ∈ weightedPoly Q n := fun a ha ↦ by
    refine mem_weightedPoly_iff.2 ⟨Polynomial.C (e a : ℂ)⁻¹ * Lagrange.basis F id a, ?_, fun x ↦ ?_⟩
    · rw [Nat.ceil_natCast, Polynomial.degree_C_mul (inv_ne_zero (he0 a ha)),
        Lagrange.degree_basis Function.injective_id.injOn ha, hcard]
      exact_mod_cast Nat.sub_lt (hcard ▸ Finset.card_pos.2 ⟨a, ha⟩) one_pos
    · simp only [hl, Polynomial.eval_mul, Polynomial.eval_C, ← he]
      ring
  have hdelta : ∀ a ∈ F, ∀ b ∈ F, l a b = if a = b then 1 else 0 := fun a ha b hb ↦ by
    simp only [hl]
    split_ifs with h
    · subst h
      have h1 := Lagrange.eval_basis_self (s := F) (v := id) Function.injective_id.injOn ha
      rw [id_eq] at h1
      rw [h1, one_mul, div_self (he0 a ha)]
    · have h1 := Lagrange.eval_basis_of_ne (s := F) (v := id) h hb
      rw [id_eq] at h1
      rw [h1, zero_mul, zero_div]
  have hle : ∀ a ∈ F, ∀ x, ‖l a x‖ ≤ 1 := fun a ha x ↦ by
    obtain ⟨k, hk⟩ := hmemF a ha
    set A := ∏ j ∈ Finset.univ.erase k, ‖z k - z j‖ ^ 2 with hA
    set B := ∏ j ∈ Finset.univ.erase k, ‖x - z j‖ ^ 2 with hB
    have hA0 : 0 < A := Finset.prod_pos fun j hj ↦
      pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hinj.ne (Finset.mem_erase.1 hj).1.symm))) 2
    have hbasis : ‖(Lagrange.basis F id a).eval x‖ ^ 2 = B / A := by
      have h1 : F.erase a = (Finset.univ.erase k).image z := by
        rw [Finset.image_erase hinj, ← hF', hk]
      rw [Lagrange.basis, Polynomial.eval_prod, h1, Finset.prod_image hinj.injOn, norm_prod,
        ← Finset.prod_pow, hA, hB, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Lagrange.basisDivisor, id_eq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, norm_mul, norm_inv, ← hk]
      rw [mul_pow, inv_pow, inv_mul_eq_div]
    have hsq : ∀ y, e y ^ 2 = expWeight Q n y := fun y ↦ by
      rw [sq, he, expWeight_mul, add_halves]
    have hna : 0 < expWeight Q n a := expWeight_pos (hafin a ha) _
    have h2 : ‖l a x‖ ^ 2 = B * expWeight Q n x / (A * expWeight Q n a) := by
      simp only [hl]
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (expWeight_nonneg _ _ _ : 0 ≤ e x),
        Real.norm_of_nonneg (expWeight_nonneg _ _ _ : 0 ≤ e a), div_pow, mul_pow, hbasis,
        hsq, hsq, div_mul_eq_mul_div, div_div]
    have h3 := vandermonde_update_mul (Q := Q) z k x
    rw [← hA, ← hB, hk] at h3
    have h4 : B * expWeight Q n x ≤ A * expWeight Q n a := by
      refine le_of_mul_le_mul_left ?_ hpos
      rw [← h3]
      exact mul_le_mul_of_nonneg_right (hz _) (mul_pos hA0 hna).le
    have h5 : ‖l a x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [h2, one_pow, div_le_one (mul_pos hA0 hna)]
      exact h4
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h5
  refine ⟨l, hmem, hdelta, fun a ha x ↦ ?_, fun f hf x ↦ ?_⟩
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 (hcard ▸ Finset.card_pos.2 ⟨a, ha⟩)
    simpa using hQ.lemma2_8 hn (hmem a ha) (M := 1) (fun y _ ↦ hle a ha y) x
  · obtain ⟨p, hpd, hpf⟩ := mem_weightedPoly_iff.1 hf
    rw [Nat.ceil_natCast, ← hcard] at hpd
    have hp := Lagrange.eq_interpolate (s := F) (v := id) Function.injective_id.injOn hpd
    have hpx : p.eval x = ∑ a ∈ F, p.eval a * (Lagrange.basis F id a).eval x := by
      conv_lhs => rw [hp]
      simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, id_eq]
    rw [← hpf x, ← he, hpx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have h1 := he0 a ha
    simp only [hl, ← hpf a, ← he]
    field_simp

/-- **Theorem 1.1 (1)**: Fekete sets are contained in the droplet. -/
theorem theorem1_1_subset (hQ : IsAdmissible Q) {n : ℕ} {F : Finset ℂ} (hF : IsFekete Q n F) :
    (F : Set ℂ) ⊆ droplet Q := by
  intro a ha
  have hcard := hQ.card_fekete hF
  obtain ⟨l, hmem, hdelta, hbound, -⟩ := hQ.exists_lagrange hF
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (hcard ▸ Finset.card_pos.2 ⟨a, ha⟩)
  obtain ⟨p, hpd, hpf⟩ := mem_weightedPoly_iff.1 (hmem a ha)
  have h1 : l a a = 1 := by rw [hdelta a ha a ha, ite_eq_left rfl]
  have hafin : Q a ≠ ⊤ := fun h ↦ by
    simp [← hpf a, expWeight_of_eq_top h] at h1
  have hp0 : p ≠ 0 := fun h ↦ by simp [← hpf a, h] at h1
  have hsq : ∀ x, Q x ≠ ⊤ → ‖l a x‖ ^ 2 = ‖p.eval x‖ ^ 2 * Real.exp (-((n : ℝ) * finitePart Q x)) :=
    fun x hx ↦ by
      rw [← hpf x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (expWeight_nonneg _ _ _),
        mul_pow, sq (expWeight _ _ _), expWeight_mul, add_halves, expWeight_of_ne_top hx]
  have hpa : ‖p.eval a‖ ^ 2 = Real.exp (n * finitePart Q a) := by
    have h2 := hsq a hafin
    rw [h1, norm_one, one_pow, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_ne_zero _),
      one_mul] at h2
    exact h2.symm
  have hle1 : ∀ x, Q x ≠ ⊤ → ‖p.eval x‖ ^ 2 ≤ Real.exp (n * finitePart Q x) := fun x hx ↦ by
    have h2 : ‖l a x‖ ≤ 1 := by
      have h3 := hQ.lemma2_8 hn (hmem a ha) (M := 1) (fun y _ ↦ ?_) x
      · rw [one_mul] at h3
        refine h3.trans ?_
        rw [gapWeight, ite_eq_right hx]
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (sub_nonneg.2 ?_)))
        exact (coe_le_iff_le_finitePart hx).1 (hQ.equilibriumPotential_le x)
      · refine (hbound a ha y).trans ?_
        unfold gapWeight
        split_ifs with hy
        · exact zero_le_one
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (sub_nonneg.2 ?_)))
        exact (coe_le_iff_le_finitePart hy).1 (hQ.equilibriumPotential_le y)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [hsq x hx, one_pow, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h4
  obtain ⟨m, hm⟩ := exists_coe_le_Q hQ
  set ε := Real.exp (n * m) with hε
  have hu := isSubharmonic_log_max_and_growth hn (natDegree_lt_of_degree_lt_ceil hp0 hpd).le
    (Real.exp_pos (n * m)) 0
  simp only [add_zero, ← hε] at hu
  have hεle : ∀ x, Q x ≠ ⊤ → ε ≤ Real.exp (n * finitePart Q x) := fun x hx ↦
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((coe_le_iff_le_finitePart hx).1 (hm x)) hn.le)
  have humem : (fun x ↦ (n : ℝ)⁻¹ * Real.log (max (‖p.eval x‖ ^ 2) ε)) ∈
      subharmonicMinorants Q := by
    refine ⟨hu.1, hu.2, fun x ↦ ?_⟩
    by_cases hx : Q x = ⊤
    · rw [hx]
      exact le_top
    rw [coe_le_iff_le_finitePart hx, inv_mul_le_iff₀ hn, ← Real.log_exp (n * finitePart Q x)]
    exact Real.log_le_log (lt_max_of_lt_right (Real.exp_pos _)) (max_le (hle1 x hx) (hεle x hx))
  refine hQ.mem_droplet_of_eq humem ?_
  rw [max_eq_left (hpa ▸ hεle a hafin), hpa, Real.log_exp, inv_mul_cancel_left₀ hn.ne',
    coe_finitePart hafin]

/-- On the droplet `Q` is finite and equal to `Q̂`. -/
theorem finitePart_eq_of_mem_droplet {z : ℂ} (hz : z ∈ droplet Q) :
    Q z ≠ ⊤ ∧ finitePart Q z = equilibriumPotential Q z := by
  have h : Q z = (equilibriumPotential Q z : WithTop ℝ) := hz
  exact ⟨h ▸ WithTop.coe_ne_top, by rw [finitePart, h, WithTop.untopD_coe]⟩

end IsAdmissible

/-- The weight `gapWeight` is at most `1`, since `Q̂ ≤ Q`. -/
theorem gapWeight_le_one {Q : ℂ → WithTop ℝ} (hQ : IsAdmissible Q) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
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

end WeightedFekete

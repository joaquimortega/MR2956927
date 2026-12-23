/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Damping
public import WeightedFekete.Trace

/-!
# The spectrum of the concentration operator and families of points

Section 4: Lemmas 4.1, 4.2, 4.3 and 4.4, and the number of points in a shell.

In Section 4.3 of the paper the constant in `‖f‖² ≤ C n⁻¹ ∑ |f(zⱼ)|²` depends on `R`, which is not
enough for Section 5.2. Here interpolation is done by a linear operator with a bound that does not
depend on `R` (see `NOTEBOOK.md`).

The proof of Lemma 4.1 in the paper uses that the disc `Aₙ(z)` is contained in `S⁺`, which is false
near the boundary of the droplet. The hypothesis `hmass` of `lemma4_1` replaces it; it holds for the
Ginibre potential, the only case in which the lemma is applied.

The proof of `lemma4_4` is adapted from the repository `joaquimortega/MR3459956`, commit `1e79e71`,
file `FeketeManifolds/Abstract/Landau.lean` (`card_le_eigenvalueCount`).

## Implementation notes

* In Lemma 4.3 the sum over the eigenfunctions of `∫_{Sₙᶜ} |φⱼ|²` runs over all the eigenvalues
  `≥ γ`; their number is bounded by the dimension `≤ nρ + 1`, and Lemma 4.2 is used with `K = 2`.
  No bound of `N⁺` is needed.
* In Lemma 4.2 the Cauchy–Schwarz inequalities are replaced by `2ab ≤ a² + b²`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace WeightedFekete

/-- The normalized area of a disc. -/
private theorem areaMeasure_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    areaMeasure (ball z r) = ENNReal.ofReal (r ^ 2) := by
  have hp : ((NNReal.pi : NNReal) : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [areaMeasure, smul_apply, Complex.volume_ball, smul_eq_mul, hp,
    ← ENNReal.ofReal_pow hr, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, mul_one]

/-- The inequality of Cauchy–Schwarz for nonnegative functions. -/
private theorem sq_integral_mul_le {μ : Measure ℂ} {u v : ℂ → ℝ} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall hu0) (.of_forall hv0) (by simpa using hu) (by simpa using hv)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine (pow_le_pow_left₀ (integral_nonneg fun x ↦ mul_nonneg (hu0 x) (hv0 x)) h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- The integral of `|∑ cᵢ bᵢ|²` for a family which is orthogonal for `ν`. -/
private theorem integral_norm_sq_combination {μ ν : Measure ℂ} {H : Submodule ℂ (ℂ → ℂ)}
    (hH : IsL2Space μ H) (hν : ν ≤ μ) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → H)
    (l : ι → ℝ) (hb : ∀ i j, ip ν (b i) (b j) = if i = j then (l i : ℂ) else 0) (c : ι → ℂ) :
    ∫ x, ‖∑ i, c i * (b i : ℂ → ℂ) x‖ ^ 2 ∂ν = ∑ i, l i * ‖c i‖ ^ 2 := by
  have hm (i) : MemLp (b i : ℂ → ℂ) 2 ν := (hH.memLp _ (b i).property).mono_measure hν
  have hint (i j) : Integrable
      (fun x ↦ c i * conj (c j) * ((b i : ℂ → ℂ) x * conj ((b j : ℂ → ℂ) x))) ν :=
    ((hm i).integrable_mul (hm j).star).const_mul _
  have hpt (x : ℂ) : ((‖∑ i, c i * (b i : ℂ → ℂ) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, c i * conj (c j) * ((b i : ℂ → ℂ) x * conj ((b j : ℂ → ℂ) x)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  have hip (j) : ∫ x, c i * conj (c j) * ((b i : ℂ → ℂ) x * conj ((b j : ℂ → ℂ) x)) ∂ν =
      c i * conj (c j) * ip ν (b i) (b j) := by
    rw [integral_const_mul, ip]
  simp only [hip, hb, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Complex.mul_conj']
  push_cast
  ring

/-- The elements of an orthonormal basis have norm `1`. -/
private theorem integral_norm_sq_onb {μ : Measure ℂ} {H : Submodule ℂ (ℂ → ℂ)}
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB μ H b) (i : Fin (finrank ℂ H)) :
    ∫ y, ‖(b i : ℂ → ℂ) y‖ ^ 2 ∂μ = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_one]
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) ((hb i i).trans (ite_eq_left rfl))
  simp [Complex.mul_conj']

/-- A combination of the eigenfunctions with eigenvalue `≥ γ` that vanishes on a set with fewer
points than there are such eigenvalues. -/
private theorem exists_vanishing_combination {ι X : Type*} [Fintype ι] (l : ι → ℝ)
    (b : ι → X → ℂ) {γ : ℝ} (P : Finset X) (h : P.card < Nat.card {i // γ ≤ l i}) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ (∀ i, l i < γ → c i = 0) ∧ ∀ w ∈ P, ∑ i, c i * b i w = 0 := by
  classical
  let T : ({i // γ ≤ l i} → ℂ) →ₗ[ℂ] (P → ℂ) :=
    LinearMap.pi fun w ↦ ∑ i : {i // γ ≤ l i}, b i w • LinearMap.proj i
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt <| by
    rwa [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_coe,
      ← Nat.card_eq_fintype_card]
  obtain ⟨u, huT, hu0⟩ := (Submodule.ne_bot_iff _).mp hker
  set c : ι → ℂ := Function.extend Subtype.val u 0 with hc
  have hcu (i : {i // γ ≤ l i}) : c i = u i := Subtype.val_injective.extend_apply _ _ _
  have hc0 (i) (hi : ¬γ ≤ l i) : c i = 0 := by
    rw [hc, Function.extend_apply']
    · rfl
    · rintro ⟨a, rfl⟩
      exact hi a.property
  refine ⟨c, fun h0 ↦ hu0 (funext fun i ↦ by rw [← hcu, h0]; rfl),
    fun i hi ↦ hc0 i (not_le.2 hi), fun w hw ↦ ?_⟩
  have h1 := congrFun (LinearMap.mem_ker.1 huT) ⟨w, hw⟩
  simp only [T, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at h1
  rw [← h1]
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun i hi ↦ ?_)
    fun i ↦ ?_).symm
  · rw [hc0 i (fun h2 ↦ hi ⟨⟨i, h2⟩, rfl⟩), zero_mul]
  · rw [hcu, mul_comm]

/-- The number of eigenvalues `≥ γ` of the concentration operator `𝐊ₜ^Ω`. -/
noncomputable def eigenCount (Q : ℂ → WithTop ℝ) (t : ℝ) (Ω : Set ℂ) (γ : ℝ) : ℕ :=
  Nat.card {i // γ ≤ concentrationEigenvalue areaMeasure (weightedPoly Q t) Ω i}

/-- The number of points of a separated family in a shell of width `s/√n` is `O(R)`. -/
theorem IsUniformlySeparated.exists_ncard_shell_le {Z : ℕ → Finset ℂ}
    (hZ : IsUniformlySeparated Z) (s : ℝ) : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ n : ℕ, 1 ≤ n → ∀ z,
      (((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard : ℝ) ≤
        ((Z n : Set ℂ) ∩ ball z (R / √n)).ncard + C * R := by
  classical
  obtain ⟨σ, hσ, hsep⟩ := hZ
  set a : ℝ := max s 0 + σ / 2 with ha
  set e : ℝ := σ / 2 with he
  have ha0 : 0 < a := by positivity
  have he0 : 0 < e := by positivity
  set D : ℝ := 2 * a + 2 * e + a ^ 2 + (a + e) ^ 2 with hD
  refine ⟨D / e ^ 2, fun R hR n hn z ↦ ?_⟩
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set P := (Z n).filter fun w ↦ w ∈ ball z ((R + s) / √n) ∧ w ∉ ball z (R / √n)
  have hcount : (((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard : ℝ) ≤
      ((Z n : Set ℂ) ∩ ball z (R / √n)).ncard + P.card := by
    have hsub : (Z n : Set ℂ) ∩ ball z ((R + s) / √n) ⊆
        ((Z n : Set ℂ) ∩ ball z (R / √n)) ∪ P := by
      intro w hw
      by_cases h : w ∈ ball z (R / √n)
      · exact Or.inl ⟨hw.1, h⟩
      · exact Or.inr (Finset.mem_filter.2 ⟨hw.1, hw.2, h⟩)
    have h1 := (ncard_le_ncard hsub
      (((Z n).finite_toSet.inter_of_left _).union P.finite_toSet)).trans (ncard_union_le _ _)
    rw [ncard_coe_finset] at h1
    exact_mod_cast h1
  refine hcount.trans (add_le_add le_rfl ?_)
  set big : ℝ := (R + a) / √n with hbig
  set small : ℝ := max (R - e) 0 / √n with hsmall
  have hsb : small ≤ big := div_le_div_of_nonneg_right (max_le (by linarith) (by positivity)) hsq.le
  have hdisj : (P : Set ℂ).PairwiseDisjoint fun w ↦ ball w (e / √n) := by
    intro v hv w hw hvw
    refine ball_disjoint_ball ?_
    have h1 := hsep n hn v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1 hvw
    have h2 : e / √n + e / √n = σ / √n := by rw [he]; ring
    exact h2.le.trans h1.le
  have hsub : (⋃ w ∈ P, ball w (e / √n)) ⊆ ball z big \ ball z small := by
    refine iUnion₂_subset fun w hw y hy ↦ ?_
    obtain ⟨-, hw1, hw2⟩ := Finset.mem_filter.1 hw
    rw [mem_ball] at hy hw1 hw2
    rw [not_lt] at hw2
    refine ⟨?_, fun h ↦ ?_⟩
    · have h1 : (R + s) / √n + e / √n ≤ big := by
        rw [hbig, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hsq.le
        linarith [le_max_left s 0]
      exact (dist_triangle y w z).trans_lt (by linarith)
    · rw [mem_ball, hsmall] at h
      rcases le_total (R - e) 0 with h0 | h0
      · rw [max_eq_right h0, zero_div] at h
        exact absurd h (not_lt.2 dist_nonneg)
      · rw [max_eq_left h0, sub_div] at h
        linarith [dist_triangle w y z, dist_comm w y]
  have hvol (w : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball w r) = r ^ 2 * Real.pi := by
    simp [measureReal_def, Complex.volume_ball, hr]
  have hsum := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne), measureReal_sdiff (ball_subset_ball hsb)
    measurableSet_ball measure_ball_lt_top.ne, hvol z (by positivity),
    hvol z (by positivity)] at hsum
  simp only [hvol _ (by positivity : 0 ≤ e / √n), Finset.sum_const, nsmul_eq_mul] at hsum
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (P.card : ℝ) * e ^ 2 ≤ (R + a) ^ 2 - max (R - e) 0 ^ 2 := by
    rw [hbig, hsmall] at hsum
    simp only [div_pow, Real.sq_sqrt hn0.le] at hsum
    have h2 : (P.card : ℝ) * e ^ 2 * (Real.pi / n) ≤
        ((R + a) ^ 2 - max (R - e) 0 ^ 2) * (Real.pi / n) := by
      calc _ = (P.card : ℝ) * (e ^ 2 / n * Real.pi) := by ring
        _ ≤ _ := hsum
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (div_pos Real.pi_pos hn0)
  have h3 : (R + a) ^ 2 - max (R - e) 0 ^ 2 ≤ D * R := by
    have hR0 : 0 ≤ R - 1 := by linarith
    rcases le_total (R - e) 0 with h0 | h0
    · rw [max_eq_right h0]
      have h4 : (R + a) ^ 2 ≤ (a + e) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h5 : (a + e) ^ 2 ≤ D := by rw [hD]; nlinarith
      nlinarith [mul_nonneg ((sq_nonneg (a + e)).trans h5) hR0]
    · rw [max_eq_left h0, hD]
      nlinarith [mul_nonneg (sq_nonneg a) hR0, mul_nonneg (sq_nonneg (a + e))
        (zero_le_one.trans hR), sq_nonneg e]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h1.trans h3

namespace IsAdmissible

variable {Q : ℂ → WithTop ℝ} {ρ : ℝ} {Z : ℕ → Finset ℂ}

/-- The sets `{z ∈ S : a ≤ f(dist(z, ℂ ∖ S))}` are measurable. -/
private theorem measurableSet_droplet_infDist (hQ : IsAdmissible Q) (a κ : ℝ) :
    MeasurableSet {z ∈ droplet Q | a ≤ κ * infDist z (droplet Q)ᶜ} :=
  (hQ.isCompact_droplet.isClosed.inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_infDist_pt _)))).measurableSet

/-- The choice of `γ` in Lemma 4.3. -/
private theorem exists_threshold {A : ℝ} (hA : 0 ≤ A) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ A * (1 - γ) ≤ 1 / 4 := by
  have h1 : 0 < 1 / (4 * (A + 1)) := by positivity
  have h2 : 1 / (4 * (A + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨1 - 1 / (4 * (A + 1)), by linarith, by linarith, ?_⟩
  rw [sub_sub_cancel, mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- The radius `s` of the discs in (2.2): small with respect to the separation and to `ρ`. -/
private theorem exists_radius {r₀ σ : ℝ} (hr₀ : 0 < r₀) (hσ : 0 < σ) (hρ : 0 < ρ) :
    ∃ s > (0 : ℝ), 2 * s ≤ σ ∧ ∀ n : ℕ, 1 ≤ n → s / √n ≤ r₀ ∧ n * ρ * (s / √n) ^ 2 ≤ 1 := by
  set s := min r₀ (min (σ / 2) (√ρ)⁻¹)
  have hs0 : 0 < s := lt_min hr₀ (lt_min (by positivity) (by positivity))
  have h1 : s ≤ σ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : s ≤ (√ρ)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s, hs0, by linarith, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨(div_le_self hs0.le hn1).trans (min_le_left _ _), ?_⟩
  have h3 : s ^ 2 ≤ ρ⁻¹ := by
    refine (pow_le_pow_left₀ hs0.le h2 2).trans_eq ?_
    rw [inv_pow, Real.sq_sqrt hρ.le]
  calc n * ρ * (s / √n) ^ 2 = ρ * s ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn0.le]
        field_simp
    _ ≤ ρ * ρ⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hρ.ne'

/-- Formula (2.2) for the points of the family outside the bigger disc. -/
private theorem exists_sum_far_le (hQ : IsAdmissible Q) (hρ : 0 < ρ)
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (hs : IsUniformlySeparated Z) :
    ∃ s > (0 : ℝ), ∃ B > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ z R, ∀ f ∈ weightedPoly Q (n * ρ),
      (∀ w ∈ Z n, w ∈ ball z ((R + s) / √n) → f w = 0) →
        ∑ w ∈ Z n, ‖f w‖ ^ 2 ≤
          B * n * ∫ w in (ball z (R / √n))ᶜ, ‖f w‖ ^ 2 ∂areaMeasure := by
  classical
  obtain ⟨σ, hσ, hsep⟩ := hs
  obtain ⟨r₀, C, hr₀, hC, h⟩ := hQ.exists_sum_norm_sq_le
  obtain ⟨s, hs0, hsσ, hsn⟩ := exists_radius hr₀ hσ hρ
  refine ⟨s, hs0, C / s ^ 2, by positivity, fun n hn z R f hf h0 ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set P := (Z n).filter fun w ↦ w ∉ ball z ((R + s) / √n)
  have hsum : ∑ w ∈ Z n, ‖f w‖ ^ 2 = ∑ w ∈ P, ‖f w‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hwP ↦ ?_).symm
    have : w ∈ ball z ((R + s) / √n) := by
      by_contra hc
      exact hwP (Finset.mem_filter.2 ⟨hw, hc⟩)
    simp [h0 w hw this]
  have h1 := h (n * ρ) (by positivity) f hf (s / √n) (by positivity) (hsn n hn).1 (hsn n hn).2 P
    (fun w hw ↦ hZS n (Finset.mem_filter.1 hw).1) (fun v hv w hw hvw ↦ by
      have h2 := hsep n hn v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1 hvw
      have h3 : 2 * (s / √n) ≤ σ / √n := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hsσ hsq.le
      exact h3.trans h2.le) (ball z (R / √n))ᶜ (fun w hw y hy hc ↦ by
      have h2 := (Finset.mem_filter.1 hw).2
      rw [mem_ball, not_lt, add_div] at h2
      rw [mem_ball] at hy hc
      linarith [dist_triangle w y z, dist_comm w y])
  rw [hsum]
  refine h1.trans_eq ?_
  rw [div_pow, Real.sq_sqrt hn0.le]
  field_simp

/-- The common step of the Lemmas 4.1 and 4.3: if there are more eigenvalues `≥ γ` than points in
the bigger disc, some `f ≠ 0` spanned by the eigenfunctions vanishes at these points. -/
private theorem exists_witness (hQ : IsAdmissible Q) (hρ : 0 < ρ)
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (hs : IsUniformlySeparated Z) :
    ∃ s > (0 : ℝ), ∃ B > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ z R γ,
      ((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard <
        eigenCount Q (n * ρ) (ball z (R / √n)) γ →
      ∃ b, IsONB areaMeasure (weightedPoly Q (n * ρ)) b ∧
        (∀ i j, ip (areaMeasure.restrict (ball z (R / √n))) (b i) (b j) = if i = j then
          (concentrationEigenvalue areaMeasure (weightedPoly Q (n * ρ)) (ball z (R / √n)) i : ℂ)
            else 0) ∧
        ∃ c : Fin (finrank ℂ (weightedPoly Q (n * ρ))) → ℂ, ∃ f ∈ weightedPoly Q (n * ρ),
          (∀ w, f w = ∑ i, c i * (b i : ℂ → ℂ) w) ∧
          (∀ i, concentrationEigenvalue areaMeasure (weightedPoly Q (n * ρ)) (ball z (R / √n)) i
            < γ → c i = 0) ∧
          0 < ∑ i, ‖c i‖ ^ 2 ∧ ∫ w, ‖f w‖ ^ 2 ∂areaMeasure = ∑ i, ‖c i‖ ^ 2 ∧
          ∑ w ∈ Z n, ‖f w‖ ^ 2 ≤ B * n * ((1 - γ) * ∑ i, ‖c i‖ ^ 2) := by
  classical
  obtain ⟨s, hs0, B, hB, hfar⟩ := exists_sum_far_le hQ hρ hZS hs
  refine ⟨s, hs0, B, hB, fun n hn z R γ hlt ↦ ?_⟩
  have : (0 : ℝ) < n := by exact_mod_cast hn
  set H := weightedPoly Q (n * ρ)
  set Ω := ball z (R / √n) with hΩ
  have hH : IsL2Space areaMeasure H := hQ.isL2Space_weightedPoly (by positivity)
  obtain ⟨-, -, b, hb, hd⟩ := hH.exists_eigenbasis Ω
  refine ⟨b, hb, hd, ?_⟩
  set P := (Z n).filter fun w ↦ w ∈ ball z ((R + s) / √n) with hP
  have hPset : (Z n : Set ℂ) ∩ ball z ((R + s) / √n) = P := by
    rw [hP, Finset.coe_filter]
    rfl
  rw [hPset, ncard_coe_finset] at hlt
  obtain ⟨c, hc0, hcγ, hcP⟩ := exists_vanishing_combination
    (concentrationEigenvalue areaMeasure H Ω) (fun i ↦ (b i : ℂ → ℂ)) P hlt
  set f : ℂ → ℂ := fun w ↦ ∑ i, c i * (b i : ℂ → ℂ) w with hf
  have hfH : f ∈ H := by
    have : f = ∑ i, c i • (b i : ℂ → ℂ) := by
      funext w
      simp [hf]
    rw [this]
    exact H.sum_mem fun i _ ↦ H.smul_mem _ (b i).property
  have hnorm : ∫ w, ‖f w‖ ^ 2 ∂areaMeasure = ∑ i, ‖c i‖ ^ 2 := by
    simpa using integral_norm_sq_combination hH le_rfl b (fun _ ↦ 1)
      (by simpa [IsONB] using hb) c
  have hΩf : γ * ∑ i, ‖c i‖ ^ 2 ≤ ∫ w in Ω, ‖f w‖ ^ 2 ∂areaMeasure := by
    rw [integral_norm_sq_combination hH Measure.restrict_le_self b _ hd c, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases lt_or_ge (concentrationEigenvalue areaMeasure H Ω i) γ with hi | hi
    · simp [hcγ i hi]
    · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  have hpos : 0 < ∑ i, ‖c i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩
  refine ⟨c, f, hfH, fun _ ↦ rfl, hcγ, hpos, hnorm, ?_⟩
  refine (hfar n hn z R f hfH fun w hw h ↦ hcP w (Finset.mem_filter.2 ⟨hw, h⟩)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : Integrable (fun w ↦ ‖f w‖ ^ 2) areaMeasure :=
    (hH.memLp f hfH).integrable_norm_pow two_ne_zero
  have := integral_add_compl (measurableSet_ball (x := z) (ε := R / √n)) hint
  rw [← hΩ, hnorm] at this
  linarith

/-- **Lemma 4.1**: for a family of class `M_{S,ρ}`, `λ_{N⁺+1} < γ`, if the weighted polynomials have
a fixed part of their norm on the droplet. -/
theorem lemma4_1 (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZ : IsMFamily Q ρ Z) {C₀ : ℝ}
    (hmass : ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤ C₀ * ∫ z in droplet Q, ‖f z‖ ^ 2 ∂areaMeasure) :
    ∃ s > (0 : ℝ), ∃ γ < (1 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q, ∀ R > (0 : ℝ),
      eigenCount Q (n * ρ) (ball z (R / √n)) γ ≤
        ((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard := by
  obtain ⟨hZS, σ, hσ, hsep, C, hC⟩ := hZ
  have hus : IsUniformlySeparated Z := ⟨2 * σ, by positivity, hsep⟩
  obtain ⟨s, hs0, B, hB, hw⟩ := exists_witness hQ hρ hZS hus
  set A : ℝ := max C₀ 0 * max C 0 * B / ρ with hA
  have hA0 : 0 ≤ A := by positivity
  set γ : ℝ := 1 - 1 / (2 * (A + 1)) with hγ
  have hγ1 : γ < 1 := by
    have : 0 < 1 / (2 * (A + 1)) := by positivity
    linarith
  refine ⟨s, hs0, γ, hγ1, ?_⟩
  filter_upwards [hC, hmass, eventually_ge_atTop 1] with n hCn hm hn z _ R _
  by_contra! hlt
  obtain ⟨b, -, -, c, f, hfH, -, -, hpos, hnorm, hsum⟩ := hw n hn z R γ hlt
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hH : IsL2Space areaMeasure (weightedPoly Q (n * ρ)) :=
    hQ.isL2Space_weightedPoly (by positivity)
  have hint : Integrable (fun w ↦ ‖f w‖ ^ 2) areaMeasure :=
    (hH.memLp f hfH).integrable_norm_pow two_ne_zero
  have hS : ∫ w in droplet Q, ‖f w‖ ^ 2 ∂areaMeasure ≤
      max C 0 * (1 / (n * ρ)) * ∑ w ∈ Z n, ‖f w‖ ^ 2 := by
    refine (setIntegral_mono_set hint.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun _ hw ↦ self_subset_cthickening (droplet Q) hw)).trans ((hCn f hfH).trans ?_)
    gcongr
    exact le_max_left _ _
  have h1 : ∑ i, ‖c i‖ ^ 2 ≤ A * (1 - γ) * ∑ i, ‖c i‖ ^ 2 := by
    calc ∑ i, ‖c i‖ ^ 2 = ∫ w, ‖f w‖ ^ 2 ∂areaMeasure := hnorm.symm
      _ ≤ max C₀ 0 * ∫ w in droplet Q, ‖f w‖ ^ 2 ∂areaMeasure :=
          (hm f hfH).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (integral_nonneg fun _ ↦ sq_nonneg _))
      _ ≤ max C₀ 0 * (max C 0 * (1 / (n * ρ)) * (B * n * ((1 - γ) * ∑ i, ‖c i‖ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (hS.trans ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = A * (1 - γ) * ∑ i, ‖c i‖ ^ 2 := by
          rw [hA]
          field_simp
  have h2 : A * (1 - γ) < 1 := by
    rw [hγ, sub_sub_cancel, mul_one_div, div_lt_one (by positivity)]
    linarith
  exact (mul_lt_of_lt_one_left hpos h2).not_ge h1

/-- The position of a point `y` of the disc with respect to a point `w` outside `Sₙ`. -/
private theorem far_from_complement_innerDroplet {n : ℕ} {R : ℝ} {y z w : ℂ} (hR : 0 < R / √n)
    (hRδ : R / √n ≤ logScale n / 2) (hz : 3 * logScale n ≤ infDist z (droplet Q)ᶜ)
    (hy : dist y z < R / √n) (hw : w ∈ (innerDroplet Q n)ᶜ) :
    y ∈ droplet Q ∧ 3 * logScale n - dist y z ≤ infDist y (droplet Q)ᶜ ∧
      logScale n / 2 ≤ dist y w := by
  have hdy : 3 * logScale n - dist y z ≤ infDist y (droplet Q)ᶜ := by
    have := infDist_le_infDist_add_dist (s := (droplet Q)ᶜ) (x := z) (y := y)
    rw [dist_comm] at this
    linarith
  have hyS : y ∈ droplet Q := by
    by_contra hc
    rw [infDist_zero_of_mem (show y ∈ (droplet Q)ᶜ from hc)] at hdy
    linarith
  refine ⟨hyS, hdy, ?_⟩
  by_cases hwS : w ∈ droplet Q
  · have hdw : infDist w (droplet Q)ᶜ < 2 * logScale n := not_le.1 fun h ↦ hw ⟨hwS, h⟩
    have := infDist_le_infDist_add_dist (s := (droplet Q)ᶜ) (x := y) (y := w)
    linarith
  · have := infDist_le_dist_of_mem (x := y) (show w ∈ (droplet Q)ᶜ from hwS)
    linarith

/-- The `L¹` norm of an element of an orthonormal basis on a set of measure `≤ 1`. -/
private theorem setIntegral_norm_onb_le_one {H : Submodule ℂ (ℂ → ℂ)}
    (hH : IsL2Space areaMeasure H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB areaMeasure H b) (i : Fin (finrank ℂ H)) {Ω : Set ℂ} (hΩ : areaMeasure Ω ≤ 1) :
    Integrable (fun y ↦ ‖(b i : ℂ → ℂ) y‖) (areaMeasure.restrict Ω) ∧
      ∫ y in Ω, ‖(b i : ℂ → ℂ) y‖ ∂areaMeasure ≤ 1 := by
  have : IsFiniteMeasure (areaMeasure.restrict Ω) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ENNReal.one_ne_top hΩ)
  have hbm : MemLp (b i : ℂ → ℂ) 2 areaMeasure := hH.memLp _ (b i).property
  have hbi : Integrable (fun y ↦ ‖(b i : ℂ → ℂ) y‖ ^ 2) areaMeasure :=
    hbm.integrable_norm_pow two_ne_zero
  have hb1' : Integrable (fun y ↦ ‖(b i : ℂ → ℂ) y‖) (areaMeasure.restrict Ω) :=
    ((hbm.restrict Ω).integrable one_le_two).norm
  refine ⟨hb1', ?_⟩
  have harea : areaMeasure.real Ω ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
  have hint : Integrable (fun y ↦ (‖(b i : ℂ → ℂ) y‖ ^ 2 + 1) / 2)
      (areaMeasure.restrict Ω) := (hbi.restrict.add (integrable_const 1)).div_const 2
  refine (integral_mono hb1' hint fun y ↦ ?_).trans ?_
  · dsimp only
    nlinarith [sq_nonneg (‖(b i : ℂ → ℂ) y‖ - 1)]
  · rw [integral_div, integral_add hbi.restrict (integrable_const 1), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
    have h1 := setIntegral_le_integral (s := Ω) hbi (.of_forall fun y ↦ sq_nonneg _)
    have h2 := integral_norm_sq_onb hb i
    linarith

/-- The integration step of Lemma 4.2. -/
private theorem mul_setIntegral_le {t l M Cg : ℝ}
    {H : Submodule ℂ (ℂ → ℂ)} (hH : IsL2Space areaMeasure H)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB areaMeasure H b) (i : Fin (finrank ℂ H))
    (hg : Integrable (gapWeight Q t) areaMeasure ∧ ∫ z, gapWeight Q t z ∂areaMeasure ≤ Cg)
    (hl : 0 ≤ l) (hM : 0 ≤ M) {Cg' : ℝ} (hCg : Cg ≤ Cg') {A : Set ℂ}
    (hA : MeasurableSet A) (h : ∀ w ∈ Aᶜ, l * ‖(b i : ℂ → ℂ) w‖ ≤ M * gapWeight Q (t / 2) w) :
    l * ∫ w in Aᶜ, ‖(b i : ℂ → ℂ) w‖ ^ 2 ∂areaMeasure ≤ M * ((1 + Cg') / 2) := by
  have hbm : MemLp (b i : ℂ → ℂ) 2 areaMeasure := hH.memLp _ (b i).property
  have hbi : Integrable (fun y ↦ ‖(b i : ℂ → ℂ) y‖ ^ 2) areaMeasure :=
    hbm.integrable_norm_pow two_ne_zero
  have hg0 (w : ℂ) : 0 ≤ gapWeight Q t w := by
    unfold gapWeight
    split_ifs
    exacts [le_rfl, (Real.exp_pos _).le]
  have hg2 (w : ℂ) : gapWeight Q (t / 2) w ^ 2 = gapWeight Q t w := by
    unfold gapWeight
    split_ifs
    · simp
    · rw [sq, ← Real.exp_add]
      congr 1
      ring
  have hsum : Integrable (fun w ↦ M * ((‖(b i : ℂ → ℂ) w‖ ^ 2 + gapWeight Q t w) / 2))
      areaMeasure := ((hbi.add hg.1).div_const 2).const_mul M
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (g := fun w ↦
    M * ((‖(b i : ℂ → ℂ) w‖ ^ 2 + gapWeight Q t w) / 2)) ?_ hsum.restrict ?_).trans ?_
  · refine (ae_restrict_mem hA.compl).mono fun w _ ↦ ?_
    exact mul_nonneg hl (sq_nonneg _)
  · refine (ae_restrict_mem hA.compl).mono fun w hw ↦ ?_
    calc l * ‖(b i : ℂ → ℂ) w‖ ^ 2 = l * ‖(b i : ℂ → ℂ) w‖ * ‖(b i : ℂ → ℂ) w‖ := by ring
      _ ≤ M * gapWeight Q (t / 2) w * ‖(b i : ℂ → ℂ) w‖ :=
          mul_le_mul_of_nonneg_right (h w hw) (norm_nonneg _)
      _ ≤ _ := by
          dsimp only
          rw [← hg2, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hM
          nlinarith [sq_nonneg (‖(b i : ℂ → ℂ) w‖ - gapWeight Q (t / 2) w)]
  · refine (setIntegral_le_integral hsum (.of_forall fun w ↦ ?_)).trans ?_
    · exact mul_nonneg hM (div_nonneg (add_nonneg (sq_nonneg _) (hg0 w)) two_pos.le)
    · rw [integral_const_mul, integral_div, integral_add hbi hg.1, integral_norm_sq_onb hb i]
      gcongr
      exact hg.2.trans hCg

/-- **Lemma 4.2**: the eigenfunctions are small off `Sₙ`. -/
theorem lemma4_2 (hQ : IsAdmissible Q) (hρ : 0 < ρ) (K : ℕ) : ∃ C : ℝ, ∀ R > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q, 3 * logScale n ≤ infDist z (droplet Q)ᶜ →
      ∀ b, IsONB areaMeasure (weightedPoly Q (n * ρ)) b →
        (∀ i j, ip (areaMeasure.restrict (ball z (R / √n))) (b i) (b j) = if i = j then
          (concentrationEigenvalue areaMeasure (weightedPoly Q (n * ρ)) (ball z (R / √n)) i : ℂ)
            else 0) →
        ∀ i, concentrationEigenvalue areaMeasure (weightedPoly Q (n * ρ)) (ball z (R / √n)) i *
          ∫ w in (innerDroplet Q n)ᶜ, ‖(b i : ℂ → ℂ) w‖ ^ 2 ∂areaMeasure ≤ C / (n : ℝ) ^ K := by
  obtain ⟨c, C₁, hc, hC₁, hdamp⟩ := hQ.lemma2_10_ii
  obtain ⟨Cg, hCg⟩ := hQ.exists_integral_gapWeight_le
  set a : ℝ := c * √ρ / 2 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨C₁ * ρ * ((1 + max Cg 0) / 2), fun R hR ↦ ?_⟩
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hnat
  filter_upwards [eventually_ge_atTop 1, hnat.eventually_ge_atTop (1 / ρ),
    hnat.eventually_ge_atTop (R ^ 2), hlog.eventually_ge_atTop ((K + 1) / a),
    (hlog.atTop_mul_atTop₀ hlog).eventually_ge_atTop (2 * R)]
    with n hn hnρ hnR hlogK hlogR z _ hz
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have ht : 1 ≤ n * ρ := (div_le_iff₀ hρ).1 hnρ
  set H := weightedPoly Q (n * ρ)
  set Ω := ball z (R / √n) with hΩ
  have hH : IsL2Space areaMeasure H := hQ.isL2Space_weightedPoly (by positivity)
  intro b hb hd i
  set l := concentrationEigenvalue areaMeasure H Ω i
  have hl0 : 0 ≤ l := ((hH.exists_eigenbasis Ω).2.1 i).1
  set M : ℝ := C₁ * (n * ρ) * Real.exp (-(a * Real.log n ^ 2)) with hM
  have hRδ : R / √n ≤ logScale n / 2 := by
    rw [logScale, div_right_comm]
    exact div_le_div_of_nonneg_right (by rw [sq]; linarith) hsq.le
  have hδ0 : 0 ≤ logScale n := by rw [logScale]; positivity
  have hpt : ∀ w ∈ (innerDroplet Q n)ᶜ,
      l * ‖(b i : ℂ → ℂ) w‖ ≤ M * gapWeight Q (n * ρ / 2) w := by
    intro w hw
    have hg0 : 0 ≤ gapWeight Q (n * ρ / 2) w := by
      unfold gapWeight
      split_ifs
      exacts [le_rfl, (Real.exp_pos _).le]
    have hker : ∀ y ∈ Ω, ‖kernel areaMeasure H w y‖ ≤ M * gapWeight Q (n * ρ / 2) w := by
      intro y hy
      obtain ⟨hyS, hdy, hyw⟩ := far_from_complement_innerDroplet (by positivity) hRδ hz
        (by rwa [hΩ, mem_ball] at hy) hw
      have h1 := hdamp (n * ρ) ht y hyS w
      rw [← hH.conj_kernel, RCLike.norm_conj]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hg0)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      have hmin : logScale n / 2 ≤ min (dist y w) (infDist y (droplet Q)ᶜ) :=
        le_min hyw (by
          rw [hΩ, mem_ball] at hy
          linarith)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmin (by positivity))
      rw [ha, logScale, Real.sqrt_mul hn0.le]
      field_simp
    have h1 := hH.eigenfunction_eq Ω hb hd i w
    have hΩa : areaMeasure Ω = ENNReal.ofReal ((R / √n) ^ 2) := areaMeasure_ball z (by positivity)
    have harea : areaMeasure Ω ≤ 1 := by
      rw [hΩa, ENNReal.ofReal_le_one, div_pow, Real.sq_sqrt hn0.le]
      exact (div_le_one hn0).2 hnR
    have : IsFiniteMeasure (areaMeasure.restrict Ω) :=
      isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ENNReal.one_ne_top harea)
    obtain ⟨hb1', hL1⟩ := setIntegral_norm_onb_le_one hH hb i harea
    calc l * ‖(b i : ℂ → ℂ) w‖ = ‖∫ y in Ω, (b i : ℂ → ℂ) y * kernel areaMeasure H w y
          ∂areaMeasure‖ := by
          rw [← h1, norm_mul, Complex.norm_of_nonneg hl0]
      _ ≤ ∫ y in Ω, ‖(b i : ℂ → ℂ) y‖ * (M * gapWeight Q (n * ρ / 2) w) ∂areaMeasure := by
          refine norm_integral_le_of_norm_le (hb1'.mul_const _)
            ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hker y hy) (norm_nonneg _)
      _ ≤ M * gapWeight Q (n * ρ / 2) w := by
          rw [integral_mul_const]
          exact mul_le_of_le_one_left (mul_nonneg (by positivity) hg0) hL1
  have hfin : l * ∫ w in (innerDroplet Q n)ᶜ, ‖(b i : ℂ → ℂ) w‖ ^ 2 ∂areaMeasure ≤
      M * ((1 + max Cg 0) / 2) :=
    mul_setIntegral_le (M := M) hH hb i (hCg _ ht) hl0 (by positivity) (le_max_left _ _)
      (show MeasurableSet (innerDroplet Q n) by
        simpa [innerDroplet] using hQ.measurableSet_droplet_infDist (2 * logScale n) 1) hpt
  refine hfin.trans ?_
  have hexp : Real.exp (-(a * Real.log n ^ 2)) ≤ ((n : ℝ) ^ (K + 1))⁻¹ := by
    rw [← Real.exp_log (pow_pos hn0 (K + 1)), ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 := (div_le_iff₀ ha0).1 hlogK
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.log_natCast_nonneg n)
    push_cast at h2 ⊢
    nlinarith
  calc M * ((1 + max Cg 0) / 2)
      ≤ C₁ * (n * ρ) * ((n : ℝ) ^ (K + 1))⁻¹ * ((1 + max Cg 0) / 2) := by
        rw [hM]
        gcongr
    _ = _ := by
        rw [pow_succ]
        field_simp

/-- The integral of `|∑ cᵢ φᵢ|²`, if every `φᵢ` with `cᵢ ≠ 0` has a small integral. -/
private theorem setIntegral_norm_sq_combination_le {ι : Type*} [Fintype ι] {ν : Measure ℂ}
    {φ : ι → ℂ → ℂ} (hφ : ∀ i, Integrable (fun w ↦ ‖φ i w‖ ^ 2) ν) {c : ι → ℂ} {f : ℂ → ℂ}
    (hf : ∀ w, f w = ∑ i, c i * φ i w) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i, c i ≠ 0 → ∫ w, ‖φ i w‖ ^ 2 ∂ν ≤ e) (hfi : Integrable (fun w ↦ ‖f w‖ ^ 2) ν) :
    ∫ w, ‖f w‖ ^ 2 ∂ν ≤ (∑ i, ‖c i‖ ^ 2) * (Fintype.card ι * e) := by
  classical
  set g : ℂ → ℝ := fun w ↦ ∑ i, if c i = 0 then 0 else ‖φ i w‖ ^ 2 with hg
  have hgi (i) : Integrable (fun w ↦ if c i = 0 then (0 : ℝ) else ‖φ i w‖ ^ 2) ν := by
    split_ifs
    exacts [integrable_zero _ _ _, hφ i]
  have hfg (w : ℂ) : ‖f w‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * g w := by
    have h1 : ‖f w‖ ≤ ∑ i, ‖c i‖ * (if c i = 0 then 0 else ‖φ i w‖) := by
      rw [hf]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      split_ifs with h
      exacts [by simp [h], norm_mul _ _]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    simp only [hg, ite_pow, zero_pow two_ne_zero]
  refine (integral_mono hfi ((integrable_finsetSum _ fun i _ ↦ hgi i).const_mul _) hfg).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [integral_finsetSum _ fun i _ ↦ hgi i]
  refine (Finset.sum_le_sum (g := fun _ ↦ e) fun i _ ↦ ?_).trans_eq (by simp)
  split_ifs with hci
  exacts [(integral_zero _ _).trans_le he, h i hci]

/-- **Lemma 4.3**: for a family of class `M_{Sₙ,ρ}`, `λ_{N⁺+1} < γ`. -/
theorem lemma4_3 (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZ : IsInnerMFamily Q ρ Z) :
    ∃ s > (0 : ℝ), ∃ γ < (1 : ℝ), ∀ R > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q,
      3 * logScale n ≤ infDist z (droplet Q)ᶜ →
        eigenCount Q (n * ρ) (ball z (R / √n)) γ ≤
          ((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard := by
  obtain ⟨hZS, hus, C, hC⟩ := hZ
  obtain ⟨s, hs0, B, hB, hw⟩ := exists_witness hQ hρ hZS hus
  obtain ⟨C₂, h42⟩ := hQ.lemma4_2 hρ 2
  set A : ℝ := max C 0 * B / ρ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨γ, hγ0, hγ1, hAγ⟩ := exists_threshold hA0
  refine ⟨s, hs0, γ, hγ1, fun R hR ↦ ?_⟩
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hC, h42 R hR, eventually_ge_atTop 1,
    hnat.eventually_ge_atTop (4 * (ρ + 1) * max C₂ 0 / γ)] with n hCn h2 hn hbig z hz hzd
  by_contra! hlt
  obtain ⟨b, hb, hd, c, f, hfH, hfc, hcγ, hpos, hnorm, hsum⟩ := hw n hn z R γ hlt
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : IsL2Space areaMeasure (weightedPoly Q (n * ρ)) :=
    hQ.isL2Space_weightedPoly (by positivity)
  have hint : Integrable (fun w ↦ ‖f w‖ ^ 2) areaMeasure :=
    (hH.memLp f hfH).integrable_norm_pow two_ne_zero
  have hSn : MeasurableSet (innerDroplet Q n) := by
    simpa [innerDroplet] using hQ.measurableSet_droplet_infDist (2 * logScale n) 1
  have hin : ∫ w in innerDroplet Q n, ‖f w‖ ^ 2 ∂areaMeasure ≤
      A * (1 - γ) * ∑ i, ‖c i‖ ^ 2 := by
    calc _ ≤ max C 0 * (1 / (n * ρ)) * ∑ w ∈ Z n, ‖f w‖ ^ 2 :=
          (hCn f hfH).trans (by gcongr; exact le_max_left _ _)
      _ ≤ max C 0 * (1 / (n * ρ)) * (B * n * ((1 - γ) * ∑ i, ‖c i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
          rw [hA]
          field_simp
  have hφ (i) : Integrable (fun w ↦ ‖(b i : ℂ → ℂ) w‖ ^ 2) areaMeasure :=
    (hH.memLp _ (b i).property).integrable_norm_pow two_ne_zero
  -- the eigenfunctions with `c i ≠ 0` are small off `Sₙ`
  set e : ℝ := max C₂ 0 / (γ * (n : ℝ) ^ 2) with he
  have hsmall (i) : (if c i = 0 then (0 : ℝ) else
      ∫ w in (innerDroplet Q n)ᶜ, ‖(b i : ℂ → ℂ) w‖ ^ 2 ∂areaMeasure) ≤ e := by
    split_ifs with hci
    · positivity
    have hγl := not_lt.1 fun h ↦ hci (hcγ i h)
    have h3 := (mul_le_mul_of_nonneg_right hγl (integral_nonneg fun _ ↦ sq_nonneg _)).trans
      (h2 z hz hzd b hb hd i)
    rw [he, mul_comm γ, ← div_div, le_div_iff₀ hγ0]
    refine (mul_comm _ _).trans_le (h3.trans (by gcongr; exact le_max_left _ _))
  have hout := setIntegral_norm_sq_combination_le (fun i ↦ (hφ i).restrict
    (s := (innerDroplet Q n)ᶜ)) hfc (e := e) (by positivity) fun i hci ↦ by
      have h1 := hsmall i
      rwa [ite_eq_right hci] at h1
  replace hout := hout hint.restrict
  rw [Fintype.card_fin] at hout
  have hdim : (finrank ℂ (weightedPoly Q (n * ρ)) : ℝ) * e ≤ 1 / 4 := by
    have h1 : (finrank ℂ (weightedPoly Q (n * ρ)) : ℝ) ≤ (ρ + 1) * n := by
      have h3 : finrank ℂ (weightedPoly Q (n * ρ)) ≤ ⌈(n : ℝ) * ρ⌉₊ := by
        have : FiniteDimensional ℂ (Polynomial.degreeLT ℂ ⌈(n : ℝ) * ρ⌉₊) :=
          (Polynomial.degreeLTEquiv ℂ _).symm.finiteDimensional
        refine (Submodule.finrank_map_le _ _).trans_eq ?_
        rw [(Polynomial.degreeLTEquiv ℂ _).finrank_eq, finrank_fin_fun]
      have h4 := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * ρ by positivity)
      have h5 : (finrank ℂ (weightedPoly Q (n * ρ)) : ℝ) ≤ ⌈(n : ℝ) * ρ⌉₊ := by exact_mod_cast h3
      nlinarith
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    have h6 := (div_le_iff₀ hγ0).1 hbig
    have h7 : (ρ + 1) * n * e = (ρ + 1) * max C₂ 0 / (γ * n) := by
      rw [he]
      field_simp
    rw [h7, div_le_iff₀ (by positivity)]
    linarith
  have htot := integral_add_compl hSn hint
  rw [hnorm] at htot
  have h8 := mul_le_mul_of_nonneg_right hAγ hpos.le
  have h9 := mul_le_mul_of_nonneg_left hdim hpos.le
  linarith

/-- `|𝐊(w, ζ)|²` is integrable on products. -/
private theorem integrable_norm_kernel_sq_prod {H : Submodule ℂ (ℂ → ℂ)}
    (hH : IsL2Space areaMeasure H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB areaMeasure H b) (E Ω : Set ℂ) :
    Integrable (Function.uncurry fun w ζ ↦ ‖kernel areaMeasure H w ζ‖ ^ 2)
      ((areaMeasure.restrict E).prod (areaMeasure.restrict Ω)) := by
  have : SFinite areaMeasure := by
    unfold areaMeasure
    infer_instance
  have hm (i) : MemLp (b i : ℂ → ℂ) 2 areaMeasure := hH.memLp _ (b i).property
  have hsq (i) (E : Set ℂ) : Integrable (fun w ↦ ‖(b i : ℂ → ℂ) w‖ ^ 2)
      (areaMeasure.restrict E) := ((hm i).integrable_norm_pow two_ne_zero).restrict
  have hK : (Function.uncurry fun w ζ ↦ kernel areaMeasure H w ζ) =
      fun p : ℂ × ℂ ↦ ∑ i, (b i : ℂ → ℂ) p.1 * conj ((b i : ℂ → ℂ) p.2) := by
    funext p
    exact hH.kernel_eq_sum hb _ _
  have hKae : AEStronglyMeasurable (Function.uncurry fun w ζ ↦ kernel areaMeasure H w ζ)
      ((areaMeasure.restrict E).prod (areaMeasure.restrict Ω)) := by
    rw [hK]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    exact ((hm i).restrict E).aestronglyMeasurable.comp_fst.mul
      ((hm i).restrict Ω).star.aestronglyMeasurable.comp_snd
  refine Integrable.mono' (g := fun p : ℂ × ℂ ↦
    (∑ i, ‖(b i : ℂ → ℂ) p.1‖ ^ 2) * ∑ i, ‖(b i : ℂ → ℂ) p.2‖ ^ 2)
    ((integrable_finsetSum _ fun i _ ↦ hsq i E).mul_prod
      (integrable_finsetSum _ fun i _ ↦ hsq i Ω)) (hKae.norm.pow 2) (.of_forall fun p ↦ ?_)
  rw [Function.uncurry, Real.norm_of_nonneg (sq_nonneg _), hH.kernel_eq_sum hb]
  have h1 : ‖∑ i, (b i : ℂ → ℂ) p.1 * conj ((b i : ℂ → ℂ) p.2)‖ ≤
      ∑ i, ‖(b i : ℂ → ℂ) p.1‖ * ‖(b i : ℂ → ℂ) p.2‖ :=
    (norm_sum_le _ _).trans_eq (by simp)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- For `f` spanned by the eigenfunctions with eigenvalue `≥ γ`, `f = P(1_Ω h)` with `‖h‖ ≤ ‖f‖/γ`;
so `∫_E |f|²` is controlled by the integrals of `|𝐊(·, ζ)|²` over `E`, `ζ ∈ Ω`. -/
private theorem setIntegral_norm_sq_le_of_kernel {H : Submodule ℂ (ℂ → ℂ)}
    (hH : IsL2Space areaMeasure H) {Ω : Set ℂ} {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB areaMeasure H b)
    (hd : ∀ i j, ip (areaMeasure.restrict Ω) (b i) (b j) =
      if i = j then (concentrationEigenvalue areaMeasure H Ω i : ℂ) else 0)
    {γ : ℝ} (hγ : 0 < γ) {c : Fin (finrank ℂ H) → ℂ}
    (hc : ∀ i, concentrationEigenvalue areaMeasure H Ω i < γ → c i = 0) {f : ℂ → ℂ}
    (hf : ∀ w, f w = ∑ i, c i * (b i : ℂ → ℂ) w) (E : Set ℂ) {k : ℝ}
    (hk : ∀ ζ ∈ Ω, ∫ w in E, ‖kernel areaMeasure H w ζ‖ ^ 2 ∂areaMeasure ≤ k)
    (hΩ : areaMeasure Ω ≠ ⊤) (hΩm : MeasurableSet Ω := by exact measurableSet_ball) :
    ∫ w in E, ‖f w‖ ^ 2 ∂areaMeasure ≤
      (∑ i, ‖c i‖ ^ 2) * (areaMeasure.real Ω * k / γ ^ 2) := by
  set l := concentrationEigenvalue areaMeasure H Ω with hl
  set d : Fin (finrank ℂ H) → ℂ := fun i ↦ c i / l i with hdd
  set h : ℂ → ℂ := fun ζ ↦ ∑ i, d i * (b i : ℂ → ℂ) ζ with hh
  have : IsFiniteMeasure (areaMeasure.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  have : SFinite areaMeasure := by
    unfold areaMeasure
    infer_instance
  have hm (i) : MemLp (b i : ℂ → ℂ) 2 areaMeasure := hH.memLp _ (b i).property
  have hhm : MemLp h 2 areaMeasure := by
    have := memLp_finsetSum (μ := areaMeasure) (p := 2) Finset.univ
      (f := fun i ζ ↦ d i * (b i : ℂ → ℂ) ζ) fun i _ ↦ (hm i).const_mul (d i)
    exact this
  have hKm (w : ℂ) : MemLp (fun ζ ↦ kernel areaMeasure H w ζ) 2 areaMeasure := by
    refine (hH.memLp _ (hH.kernel_mem w)).star.ae_eq (.of_forall fun ζ ↦ ?_)
    exact hH.conj_kernel ζ w
  -- the norm of `h`
  have hhΩ : ∫ ζ in Ω, ‖h ζ‖ ^ 2 ∂areaMeasure ≤ (∑ i, ‖c i‖ ^ 2) / γ ^ 2 := by
    refine (setIntegral_le_integral (hhm.integrable_norm_pow two_ne_zero)
      (.of_forall fun _ ↦ sq_nonneg _)).trans ?_
    rw [hh, integral_norm_sq_combination hH le_rfl b (fun _ ↦ 1) (by simpa [IsONB] using hb) d,
      Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [one_mul]
    rcases lt_or_ge (l i) γ with hi | hi
    · simp [hdd, hc i hi]
    · rw [hdd, norm_div, Complex.norm_of_nonneg (hγ.le.trans hi), div_pow]
      gcongr
  -- `f = P(1_Ω h)`
  have hrep (w : ℂ) : f w = ∫ ζ in Ω, h ζ * kernel areaMeasure H w ζ ∂areaMeasure := by
    have hi (i) : Integrable (fun ζ ↦ d i * ((b i : ℂ → ℂ) ζ * kernel areaMeasure H w ζ))
        (areaMeasure.restrict Ω) :=
      (((hm i).restrict Ω).integrable_mul ((hKm w).restrict Ω)).const_mul _
    have h1 (ζ : ℂ) : h ζ * kernel areaMeasure H w ζ =
        ∑ i, d i * ((b i : ℂ → ℂ) ζ * kernel areaMeasure H w ζ) := by
      simp only [hh, Finset.sum_mul, mul_assoc]
    simp only [h1]
    rw [hf, integral_finsetSum _ fun i _ ↦ hi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, ← hH.eigenfunction_eq Ω hb hd i w, ← mul_assoc, ← hl]
    rcases lt_or_ge (l i) γ with hi | hi
    · simp [hdd, hc i hi]
    · rw [hdd, div_mul_cancel₀]
      exact_mod_cast (hγ.trans_le hi).ne'
  have hCS (w : ℂ) : ‖f w‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) / γ ^ 2 *
      ∫ ζ in Ω, ‖kernel areaMeasure H w ζ‖ ^ 2 ∂areaMeasure := by
    have h1 : ‖f w‖ ≤ ∫ ζ in Ω, ‖h ζ‖ * ‖kernel areaMeasure H w ζ‖ ∂areaMeasure := by
      rw [hrep]
      exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul])
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    refine (sq_integral_mul_le (hhm.restrict Ω).norm ((hKm w).restrict Ω).norm
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).trans ?_
    exact mul_le_mul_of_nonneg_right hhΩ (integral_nonneg fun _ ↦ sq_nonneg _)
  -- exchange of the integrals
  have hprod := integrable_norm_kernel_sq_prod hH hb E Ω
  have hfi : Integrable (fun w ↦ ‖f w‖ ^ 2) areaMeasure := by
    have : f = fun w ↦ ∑ i, c i * (b i : ℂ → ℂ) w := funext hf
    rw [this]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ (hm i).const_mul (c i)).integrable_norm_pow
      two_ne_zero
  refine (integral_mono hfi.restrict (hprod.integral_prod_left.const_mul _) hCS).trans ?_
  simp only [integral_const_mul, Function.uncurry_apply_pair]
  rw [integral_integral_swap hprod]
  have h2 : ∫ ζ in Ω, ∫ w in E, ‖kernel areaMeasure H w ζ‖ ^ 2 ∂areaMeasure ∂areaMeasure ≤
      areaMeasure.real Ω * k := by
    refine (integral_mono_ae hprod.integral_prod_right (integrable_const k)
      ((ae_restrict_mem hΩm).mono hk)).trans_eq ?_
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

/-- The `L²` damping of the kernel `𝐊(·, ζ)`, `ζ` in the disc, off the set `S^M`. -/
private theorem setIntegral_norm_kernel_compl_le {κ Cd M L R : ℝ} {n : ℕ} {z ζ : ℂ}
    (hH : IsL2Space areaMeasure (weightedPoly Q (n * ρ)))
    (hdamp : ∀ z ∈ droplet Q, ∀ r : ℝ, 0 ≤ r → r ≤ infDist z (droplet Q)ᶜ →
      ∫ w in (ball z r)ᶜ, ‖corrKernel Q (n * ρ) z w‖ ^ 2 ∂areaMeasure ≤
        Cd * (n * ρ) * Real.exp (-(κ * √(n * ρ) * r)))
    (hn : 1 ≤ n) (hL : 0 < L) (hM : 0 ≤ M)
    (hz : L + M + R ≤ √n * infDist z (droplet Q)ᶜ) (hζ : ζ ∈ ball z (R / √n)) :
    ∫ w in {w ∈ droplet Q | M ≤ √n * infDist w (droplet Q)ᶜ}ᶜ,
        ‖kernel areaMeasure (weightedPoly Q (n * ρ)) w ζ‖ ^ 2 ∂areaMeasure ≤
      Cd * (n * ρ) * Real.exp (-(κ * √ρ * L)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [mem_ball] at hζ
  have hdζ : (L + M) / √n ≤ infDist ζ (droplet Q)ᶜ := by
    have h1 : (L + M + R) / √n ≤ infDist z (droplet Q)ᶜ := by
      rw [div_le_iff₀ hsq, mul_comm]
      exact hz
    rw [add_div] at h1
    have := infDist_le_infDist_add_dist (s := (droplet Q)ᶜ) (x := z) (y := ζ)
    rw [dist_comm] at this
    linarith
  have hζS : ζ ∈ droplet Q := by
    by_contra hc
    rw [infDist_zero_of_mem (show ζ ∈ (droplet Q)ᶜ from hc)] at hdζ
    have : 0 < (L + M) / √n := div_pos (by positivity) hsq
    linarith
  have hLr : L / √n ≤ infDist ζ (droplet Q)ᶜ :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hM) hsq.le).trans hdζ
  have hsub : {w ∈ droplet Q | M ≤ √n * infDist w (droplet Q)ᶜ}ᶜ ⊆ (ball ζ (L / √n))ᶜ := by
    intro w hw hwζ
    rw [mem_ball, dist_comm] at hwζ
    have h1 := infDist_le_infDist_add_dist (s := (droplet Q)ᶜ) (x := ζ) (y := w)
    rw [add_div] at hdζ
    have h2 : M / √n < infDist w (droplet Q)ᶜ := by linarith
    have hwS : w ∈ droplet Q := by
      by_contra hc
      rw [infDist_zero_of_mem (show w ∈ (droplet Q)ᶜ from hc)] at h2
      exact h2.not_ge (div_nonneg hM hsq.le)
    rw [div_lt_iff₀ hsq, mul_comm] at h2
    exact hw ⟨hwS, h2.le⟩
  have hKe (w : ℂ) : ‖kernel areaMeasure (weightedPoly Q (n * ρ)) w ζ‖ =
      ‖corrKernel Q (n * ρ) ζ w‖ := by
    rw [corrKernel, ← hH.conj_kernel, RCLike.norm_conj]
  have hKi : Integrable (fun w ↦ ‖corrKernel Q (n * ρ) ζ w‖ ^ 2) areaMeasure := by
    simp only [← hKe]
    exact (hH.memLp _ (hH.kernel_mem ζ)).integrable_norm_pow two_ne_zero
  have h1 := hdamp ζ hζS (L / √n) (by positivity) hLr
  have h2 : κ * √(n * ρ) * (L / √n) = κ * √ρ * L := by
    rw [Real.sqrt_mul hn0.le]
    field_simp
  rw [h2] at h1
  simp only [hKe]
  exact (setIntegral_mono_set hKi.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
    (.of_forall hsub)).trans h1

/-- Lemma 4.3 for discs with `√n dist(z, ℂ ∖ S)` large. -/
theorem lemma4_3_strong (hQ : IsAdmissible Q) (hρ : 0 < ρ)
    (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q) (hs : IsUniformlySeparated Z) {C M : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z in {z ∈ droplet Q | M ≤ √n * infDist z (droplet Q)ᶜ}, ‖f z‖ ^ 2 ∂areaMeasure ≤
        C * (1 / (n * ρ)) * ∑ z ∈ Z n, ‖f z‖ ^ 2) :
    ∃ s > (0 : ℝ), ∃ γ < (1 : ℝ), ∀ R > (0 : ℝ), ∃ M' : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z ∈ droplet Q,
      M' ≤ √n * infDist z (droplet Q)ᶜ →
        eigenCount Q (n * ρ) (ball z (R / √n)) γ ≤
          ((Z n : Set ℂ) ∩ ball z ((R + s) / √n)).ncard := by
  obtain ⟨s, hs0, B, hB, hw⟩ := exists_witness hQ hρ hZS hs
  obtain ⟨κ, Cd, hκ, hCd, hdamp⟩ := hQ.exists_setIntegral_norm_corrKernel_sq_le
  set A : ℝ := max C 0 * B / ρ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨γ, hγ0, hγ1, hAγ⟩ := exists_threshold hA0
  refine ⟨s, hs0, γ, hγ1, fun R hR ↦ ?_⟩
  -- `L = M' - M - R` is chosen so large that the damping term is `≤ 1/4`
  have hlim : Tendsto (fun L : ℝ ↦ R ^ 2 * ρ * Cd * Real.exp (-(κ * √ρ * L)) / γ ^ 2) atTop
      (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < κ * √ρ by positivity))
    simpa using (h.const_mul (R ^ 2 * ρ * Cd)).div_const (γ ^ 2)
  obtain ⟨L, hL, hL0⟩ := ((hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
    (eventually_gt_atTop 0)).exists
  refine ⟨L + max M 0 + R, ?_⟩
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hC, eventually_ge_atTop 1, hnat.eventually_ge_atTop (1 / ρ)]
    with n hCn hn hnρ z _ hzd
  by_contra! hlt
  obtain ⟨b, hb, hd, c, f, hfH, hfc, hcγ, hpos, hnorm, hsum⟩ := hw n hn z R γ hlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 1 ≤ n * ρ := (div_le_iff₀ hρ).1 hnρ
  have hH : IsL2Space areaMeasure (weightedPoly Q (n * ρ)) :=
    hQ.isL2Space_weightedPoly (by positivity)
  have hint : Integrable (fun w ↦ ‖f w‖ ^ 2) areaMeasure :=
    (hH.memLp f hfH).integrable_norm_pow two_ne_zero
  set SM := {w ∈ droplet Q | max M 0 ≤ √n * infDist w (droplet Q)ᶜ}
  have hSMm : MeasurableSet SM := hQ.measurableSet_droplet_infDist (max M 0) (√n)
  have hin : ∫ w in SM, ‖f w‖ ^ 2 ∂areaMeasure ≤ A * (1 - γ) * ∑ i, ‖c i‖ ^ 2 := by
    have hsub : SM ⊆ {w ∈ droplet Q | M ≤ √n * infDist w (droplet Q)ᶜ} :=
      fun w hw ↦ ⟨hw.1, (le_max_left _ _).trans hw.2⟩
    calc _ ≤ max C 0 * (1 / (n * ρ)) * ∑ w ∈ Z n, ‖f w‖ ^ 2 :=
          (setIntegral_mono_set hint.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
            (.of_forall hsub)).trans ((hCn f hfH).trans (by gcongr; exact le_max_left _ _))
      _ ≤ max C 0 * (1 / (n * ρ)) * (B * n * ((1 - γ) * ∑ i, ‖c i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
          rw [hA]
          field_simp
  have hker : ∀ ζ ∈ ball z (R / √n),
      ∫ w in SMᶜ, ‖kernel areaMeasure (weightedPoly Q (n * ρ)) w ζ‖ ^ 2 ∂areaMeasure ≤
        Cd * (n * ρ) * Real.exp (-(κ * √ρ * L)) := fun ζ hζ ↦
    setIntegral_norm_kernel_compl_le hH (hdamp (n * ρ) ht) hn hL0 (le_max_right M 0) hzd hζ
  have hout := setIntegral_norm_sq_le_of_kernel hH hb hd hγ0 hcγ hfc SMᶜ hker
  have harea : areaMeasure.real (ball z (R / √n)) = R ^ 2 / n := by
    rw [measureReal_def, areaMeasure_ball z (by positivity),
      ENNReal.toReal_ofReal (sq_nonneg _), div_pow, Real.sq_sqrt hn0.le]
  have hfin : areaMeasure (ball z (R / √n)) ≠ ⊤ := by
    simp [areaMeasure_ball z (show 0 ≤ R / √n by positivity)]
  have hout' : ∫ w in SMᶜ, ‖f w‖ ^ 2 ∂areaMeasure ≤ (∑ i, ‖c i‖ ^ 2) * (1 / 4) := by
    refine (hout hfin).trans ?_
    rw [harea, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hL) hpos.le
    field_simp
  have htot := integral_add_compl hSMm hint
  rw [hnorm] at htot
  have h8 := mul_le_mul_of_nonneg_right hAγ hpos.le
  linarith

/-- Interpolation of minimal norm: a linear map giving the coefficients, in an orthonormal basis, of
the interpolating function which is orthogonal to the functions that vanish on `Λ`. -/
private theorem exists_minimal_interpolation {H : Submodule ℂ (ℂ → ℂ)}
    (hH : IsL2Space areaMeasure H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB areaMeasure H b) (Λ : Finset ℂ) {B : ℝ}
    (h : ∀ v : Λ → ℂ, ∃ f ∈ H, (∀ x : Λ, f x = v x) ∧
      ∫ x, ‖f x‖ ^ 2 ∂areaMeasure ≤ B * ∑ x, ‖v x‖ ^ 2) :
    ∃ g : (Λ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ H)),
      (∀ v (x : Λ), ∑ i, g v i * (b i : ℂ → ℂ) x = v x) ∧
        ∀ v, ∑ i, ‖g v i‖ ^ 2 ≤ B * ∑ x, ‖v x‖ ^ 2 := by
  let E : EuclideanSpace ℂ (Fin (finrank ℂ H)) →ₗ[ℂ] (Λ → ℂ) :=
    LinearMap.pi fun x ↦ ∑ i, (b i : ℂ → ℂ) x • (EuclideanSpace.proj i).toLinearMap
  have hE (c) (x : Λ) : E c x = ∑ i, c i * (b i : ℂ → ℂ) x := by
    simp [E, mul_comm]
  -- the coefficients of an interpolating function
  have hcoef (v : Λ → ℂ) : ∃ c, E c = v ∧ ‖c‖ ^ 2 ≤ B * ∑ x, ‖v x‖ ^ 2 := by
    obtain ⟨f, hf, hfv, hfn⟩ := h v
    set c : EuclideanSpace ℂ (Fin (finrank ℂ H)) := WithLp.toLp 2 (b.repr ⟨f, hf⟩)
    have hfc (x : ℂ) : f x = ∑ i, c i * (b i : ℂ → ℂ) x := by
      have := congrArg (fun u : H ↦ (u : ℂ → ℂ) x) (b.sum_repr ⟨f, hf⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    refine ⟨c, funext fun x ↦ by rw [hE, ← hfc, hfv], ?_⟩
    have hn := integral_norm_sq_combination hH le_rfl b (fun _ ↦ 1) (by simpa [IsONB] using hb) c
    simp only [← hfc, one_mul] at hn
    rwa [EuclideanSpace.norm_sq_eq, ← hn]
  let W := (LinearMap.ker E)ᗮ
  have hinj : Function.Injective (E ∘ₗ W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (w : EuclideanSpace ℂ (Fin (finrank ℂ H))) ∈ LinearMap.ker E ⊓ W :=
      ⟨hw, w.property⟩
    exact Subtype.ext ((Submodule.mem_bot ℂ).1
      ((LinearMap.ker E).inf_orthogonal_eq_bot.le h1))
  have hproj (c) : E (W.starProjection c) = E c := by
    have h1 : c - W.starProjection c ∈ LinearMap.ker E := by
      have : c - W.starProjection c ∈ (LinearMap.ker E)ᗮᗮ :=
        W.sub_starProjection_mem_orthogonal c
      rwa [Submodule.orthogonal_orthogonal] at this
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hsurj : Function.Surjective (E ∘ₗ W.subtype) := fun v ↦ by
    obtain ⟨c, hc, -⟩ := hcoef v
    exact ⟨⟨W.starProjection c, W.starProjection_apply_mem c⟩, (hproj c).trans hc⟩
  let e := LinearEquiv.ofBijective (E ∘ₗ W.subtype) ⟨hinj, hsurj⟩
  have he (v) : E (e.symm v : EuclideanSpace ℂ (Fin (finrank ℂ H))) = v := e.apply_symm_apply v
  refine ⟨W.subtype ∘ₗ e.symm.toLinearMap, fun v x ↦ ?_, fun v ↦ ?_⟩
  · rw [← hE]
    exact congrFun (he v) x
  · obtain ⟨c, hc, hcn⟩ := hcoef v
    have h1 : (e.symm v : EuclideanSpace ℂ (Fin (finrank ℂ H))) = W.starProjection c := by
      have h2 : e ⟨W.starProjection c, W.starProjection_apply_mem c⟩ = v := (hproj c).trans hc
      rw [← h2, e.symm_apply_apply]
    rw [← EuclideanSpace.norm_sq_eq]
    change ‖(e.symm v : EuclideanSpace ℂ (Fin (finrank ℂ H)))‖ ^ 2 ≤ _
    rw [h1]
    exact (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le c) 2).trans hcn

/-- **Lemma 4.4**, with `δ` independent also of `R`. -/
theorem lemma4_4 (hQ : IsAdmissible Q) (hρ : 0 < ρ) (hZS : ∀ n, (Z n : Set ℂ) ⊆ droplet Q)
    (hZ : IsInterpolating Q ρ Z) : ∃ s > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ z,
      ∀ R : ℝ, ((Z n : Set ℂ) ∩ ball z ((R - s) / √n)).ncard ≤
        eigenCount Q (n * ρ) (ball z (R / √n)) δ := by
  classical
  obtain ⟨σ, hσ, hsep⟩ := hQ.lemma2_1 hρ hZS hZ
  obtain ⟨C, hC⟩ := hZ
  obtain ⟨r₀, C₁, hr₀, hC₁, h22⟩ := hQ.exists_sum_norm_sq_le
  obtain ⟨s, hs0, hsσ, hsn⟩ := exists_radius hr₀ hσ hρ
  set D : ℝ := max C 0 * C₁ / (ρ * s ^ 2) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨s, hs0, D⁻¹, inv_pos.2 hD0, fun n hn z R ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set H := weightedPoly Q (n * ρ)
  have hH : IsL2Space areaMeasure H := hQ.isL2Space_weightedPoly (by positivity)
  obtain ⟨b, hb⟩ := hH.exists_isONB
  set near := (Z n).filter fun w ↦ w ∈ ball z ((R - s) / √n) with hnear
  have hset : (Z n : Set ℂ) ∩ ball z ((R - s) / √n) = near := by
    rw [hnear, Finset.coe_filter]
    rfl
  have hnearZ : near ⊆ Z n := Finset.filter_subset _ _
  obtain ⟨g, hg, hgn⟩ := exists_minimal_interpolation hH hb (Z n)
    (B := max C 0 * (1 / (n * ρ))) fun v ↦ by
      set w : ℂ → ℂ := fun x ↦ if h : x ∈ Z n then v ⟨x, h⟩ else 0 with hw
      obtain ⟨f, hf, hfZ, hfn⟩ := hC n hn w
      have hwv (x : Z n) : w x = v x := by simp [hw]
      refine ⟨f, hf, fun x ↦ (hfZ x x.property).trans (hwv x), hfn.trans ?_⟩
      have h1 : ∑ x ∈ Z n, ‖w x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hwv]
      rw [h1]
      gcongr
      exact le_max_left _ _
  -- extension by zero of values on `near`
  let ext : (near → ℂ) →ₗ[ℂ] (Z n → ℂ) := LinearMap.pi fun x ↦
    if h : (x : ℂ) ∈ near then LinearMap.proj ⟨x, h⟩ else 0
  let T : (near → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    ∑ i, ((EuclideanSpace.proj i).toLinearMap ∘ₗ g ∘ₗ ext).smulRight (b i : ℂ → ℂ)
  have hT (v) (x : ℂ) : T v x = ∑ i, g (ext v) i * (b i : ℂ → ℂ) x := by
    simp [T, Finset.sum_apply]
  have hTnear (v) (x : near) : T v x = v x := by
    rw [hT, hg (ext v) ⟨x, hnearZ x.property⟩]
    simp [ext]
  have hTinj : Function.Injective T := fun u v huv ↦ by
    funext x
    rw [← hTnear u x, ← hTnear v x, huv]
  have hTH : LinearMap.range T ≤ H := by
    rintro _ ⟨v, rfl⟩
    have : T v = ∑ i, g (ext v) i • (b i : ℂ → ℂ) := by
      funext x
      simp [hT]
    rw [this]
    exact H.sum_mem fun i _ ↦ H.smul_mem _ (b i).property
  have hcount := hH.finrank_le_card_eigenvalue (ball z (R / √n)) hTH (δ := D⁻¹) (by
    rintro _ ⟨v, rfl⟩
    have hTv : T v ∈ H := hTH ⟨v, rfl⟩
    have hnorm : ∫ x, ‖T v x‖ ^ 2 ∂areaMeasure = ∑ i, ‖g (ext v) i‖ ^ 2 := by
      simp only [hT]
      simpa using integral_norm_sq_combination hH le_rfl b (fun _ ↦ 1)
        (by simpa [IsONB] using hb) (g (ext v))
    have hvals : ∑ x, ‖ext v x‖ ^ 2 = ∑ x ∈ near, ‖T v x‖ ^ 2 := by
      have h1 : ∑ x, ‖ext v x‖ ^ 2 = ∑ x ∈ Z n, ‖T v x‖ ^ 2 := by
        rw [← Finset.sum_coe_sort (Z n)]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hT, hg]
      rw [h1]
      refine (Finset.sum_subset hnearZ fun x hx hxn ↦ ?_).symm
      rw [hT, hg (ext v) ⟨x, hx⟩]
      simp [ext, hxn]
    have h2 := h22 (n * ρ) (by positivity) (T v) hTv (s / √n) (by positivity) (hsn n hn).1
      (hsn n hn).2 near (fun x hx ↦ hZS n (hnearZ hx)) (fun x hx y hy hxy ↦ by
        have h3 := hsep n hn x (hnearZ hx) y (hnearZ hy) hxy
        have h4 : 2 * (s / √n) ≤ σ / √n := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hsσ hsq.le
        exact h4.trans h3.le) (ball z (R / √n)) (fun x hx y hy ↦ by
        have h3 := (Finset.mem_filter.1 hx).2
        rw [mem_ball, sub_div] at h3
        rw [mem_ball] at hy ⊢
        linarith [dist_triangle y x z])
    have h5 : ∫ x, ‖T v x‖ ^ 2 ∂areaMeasure ≤
        D * ∫ x in ball z (R / √n), ‖T v x‖ ^ 2 ∂areaMeasure := by
      have : 0 ≤ ∫ x in ball z (R / √n), ‖T v x‖ ^ 2 ∂areaMeasure :=
        integral_nonneg fun _ ↦ sq_nonneg _
      calc _ ≤ max C 0 * (1 / (n * ρ)) * ∑ x ∈ near, ‖T v x‖ ^ 2 := by
            rw [hnorm, ← hvals]
            exact hgn _
        _ ≤ max C 0 * (1 / (n * ρ)) *
              (C₁ / (s / √n) ^ 2 * ∫ x in ball z (R / √n), ‖T v x‖ ^ 2 ∂areaMeasure) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (D - 1) * ∫ x in ball z (R / √n), ‖T v x‖ ^ 2 ∂areaMeasure := by
            rw [hD, div_pow, Real.sq_sqrt hn0.le]
            field_simp
            ring
        _ ≤ _ := by
            gcongr
            linarith
    exact (inv_mul_le_iff₀ hD0).2 h5)
  rwa [hset, ncard_coe_finset, ← Fintype.card_coe, ← finrank_fintype_fun_eq_card ℂ,
    ← LinearMap.finrank_range_of_inj hTinj]

end IsAdmissible

end WeightedFekete

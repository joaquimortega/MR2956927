/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Defs

/-!
# Finite dimensional spaces of square integrable functions

Reproducing kernel, orthogonal projection and concentration operator of a finite dimensional space
`H` of functions (Sections 2.1, 4 and the beginning of Section 7 of the paper).

The proofs are adapted from the repository `joaquimortega/MR3459956`, commit `1e79e71`, files
`FeketeManifolds/Abstract/Kernel.lean` and `FeketeManifolds/Abstract/Landau.lean`.

## Implementation notes

* Continuity of the sections on a compact space, used there, is replaced by `MemLp f 2 μ`, and the
  positivity of the norm by `IsL2Space.eq_zero`.
* The set `Ω` is not assumed measurable: only `μ.restrict Ω ≤ μ` is used.
* The eigenfunctions are obtained from the Hermitian matrix of `∫_Ω f conj g` in an orthonormal
  basis (spectral theorem for matrices).
* The min-max inequality is proved by a dimension count over all the eigenfunctions with
  eigenvalue `≥ δ`.
-/

public section

open MeasureTheory Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace WeightedFekete

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : Submodule ℂ (X → ℂ)}

/-- A finite dimensional space of square integrable functions, in which only the function `0`
vanishes almost everywhere. -/
structure IsL2Space (μ : Measure X) (H : Submodule ℂ (X → ℂ)) : Prop where
  finiteDimensional : FiniteDimensional ℂ H
  memLp : ∀ f ∈ H, MemLp f 2 μ
  eq_zero : ∀ f ∈ H, f =ᵐ[μ] 0 → f = 0

namespace IsL2Space

/-- The product of a function of the space and the conjugate of an `L²` function is integrable. -/
private theorem integrable_mul_conj {ν : Measure X} {f g : X → ℂ} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) : Integrable (fun x ↦ f x * conj (g x)) ν :=
  hf.integrable_mul hg.star

/-- The square of the modulus of a function of the space is integrable on every set. -/
private theorem integrable_norm_sq (hH : IsL2Space μ H) {f : X → ℂ} (hf : f ∈ H) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (hH.memLp f hf).integrable_norm_pow two_ne_zero

/-- Conjugating the scalar product exchanges its arguments. -/
private theorem conj_ip (ν : Measure X) (f g : X → ℂ) : conj (ip ν f g) = ip ν g f := by
  rw [ip, ip, ← integral_conj]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

/-- The scalar product of a function with itself. -/
private theorem ip_self (ν : Measure X) (f : X → ℂ) :
    ip ν f f = ((∫ x, ‖f x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  rw [ip, ← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.mul_conj'])

/-- The scalar product is linear over finite sums of elements of the space. -/
private theorem ip_sum_left (hH : IsL2Space μ H) {ν : Measure X} (hν : ν ≤ μ) {ι : Type*}
    (u : Finset ι) (c : ι → ℂ) (f : ι → H) {t : X → ℂ} (ht : MemLp t 2 ν) :
    ip ν ((∑ i ∈ u, c i • f i : H) : X → ℂ) t = ∑ i ∈ u, c i * ip ν (f i) t := by
  simp only [ip, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦ (integrable_mul_conj
    ((hH.memLp _ (f i).property).mono_measure hν) ht).const_mul (c i)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Finset.sum_mul, mul_assoc]

/-- The coefficients of an element in an orthonormal basis are its scalar products with it. -/
private theorem ip_eq_repr (hH : IsL2Space μ H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB μ H b) (s : H) (j : Fin (finrank ℂ H)) : ip μ s (b j) = b.repr s j := by
  conv_lhs => rw [← b.sum_repr s]
  rw [ip_sum_left hH le_rfl _ _ _ (hH.memLp _ (b j).property)]
  simp [hb _ j]

/-- The expansion of an element of the space in an orthonormal basis, at every point. -/
private theorem expansion (hH : IsL2Space μ H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB μ H b) {f : X → ℂ} (hf : f ∈ H) (x : X) :
    f x = ∑ j, ip μ f (b j) * (b j : X → ℂ) x := by
  have h := congrArg (fun g : H ↦ (g : X → ℂ) x) (b.sum_repr ⟨f, hf⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hH.ip_eq_repr hb ⟨f, hf⟩ j]

/-- There is an orthonormal basis. -/
theorem exists_isONB (hH : IsL2Space μ H) : ∃ b, IsONB μ H b := by
  have := hH.finiteDimensional
  have hint (s t : H) : Integrable (fun x ↦ (s : X → ℂ) x * conj ((t : X → ℂ) x)) μ :=
    integrable_mul_conj (hH.memLp _ s.property) (hH.memLp _ t.property)
  let core : InnerProductSpace.Core ℂ H :=
    { inner := fun s t ↦ ip μ t s
      conj_inner_symm := fun s t ↦ conj_ip _ _ _
      re_inner_nonneg := fun s ↦ by
        change 0 ≤ (ip μ (s : X → ℂ) s).re
        rw [ip_self, Complex.ofReal_re]
        exact integral_nonneg fun x ↦ sq_nonneg _
      add_left := fun s t u ↦ by
        change ip μ u ((s : X → ℂ) + t) = ip μ u s + ip μ u t
        simp only [ip]
        rw [← integral_add (hint u s) (hint u t)]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_add])
      smul_left := fun s t c ↦ by
        change ip μ t (c • (s : X → ℂ)) = conj c * ip μ t s
        simp only [ip, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring)
      definite := fun s hs ↦ by
        change ip μ (s : X → ℂ) s = 0 at hs
        rw [ip_self, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg
          (fun x ↦ sq_nonneg _) (hH.integrable_norm_sq s.property)] at hs
        refine Subtype.ext (hH.eq_zero _ s.property (hs.mono fun x hx ↦ ?_))
        simpa using hx }
  let : NormedAddCommGroup H := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ H := InnerProductSpace.ofCore core.toCore
  refine ⟨(stdOrthonormalBasis ℂ H).toBasis, fun i j ↦ ?_⟩
  simp only [OrthonormalBasis.coe_toBasis]
  change inner ℂ (stdOrthonormalBasis ℂ H j) (stdOrthonormalBasis ℂ H i) = _
  rw [(stdOrthonormalBasis ℂ H).inner_eq_ite]
  simp only [eq_comm]

/-- Two orthonormal bases give the same sum `∑ⱼ bⱼ(x) conj bⱼ(y)`. -/
private theorem sum_eq_sum (hH : IsL2Space μ H) {b b' : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB μ H b) (hb' : IsONB μ H b') (x y : X) :
    ∑ j, (b' j : X → ℂ) x * conj ((b' j : X → ℂ) y) =
      ∑ j, (b j : X → ℂ) x * conj ((b j : X → ℂ) y) := by
  let U : Matrix (Fin (finrank ℂ H)) (Fin (finrank ℂ H)) ℂ :=
    Matrix.of fun i j ↦ ip μ (b' i) (b j)
  have hexp : ∀ i z, (b' i : X → ℂ) z = ∑ j, U i j * (b j : X → ℂ) z :=
    fun i z ↦ hH.expansion hb (b' i).property z
  have hU : U * U.conjTranspose = 1 := by
    ext i k
    have hrepr : ∀ j, b.repr (b' i) j = U i j := fun j ↦ (hH.ip_eq_repr hb (b' i) j).symm
    have h := hH.ip_sum_left le_rfl Finset.univ (b.repr (b' i)) b (hH.memLp _ (b' k).property)
    rw [b.sum_repr, hb' i k] at h
    rw [Matrix.one_apply, h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr, Matrix.conjTranspose_apply, ← conj_ip μ (b' k : X → ℂ) (b j)]
    simp [U]
  have hU' : ∀ j l, ∑ i, conj (U i j) * U i l = if j = l then 1 else 0 := fun j l ↦ by
    have h2 : U.conjTranspose * U = 1 := mul_eq_one_comm.1 hU
    have := congrArg (fun M : Matrix _ _ ℂ ↦ M j l) h2
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ i, (b' i : X → ℂ) x * conj ((b' i : X → ℂ) y)
      = ∑ i, ∑ l, ∑ j, conj (U i j) * U i l *
          ((b l : X → ℂ) x * conj ((b j : X → ℂ) y)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hexp i x, hexp i y, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        ring
    _ = ∑ l, ∑ j, (∑ i, conj (U i j) * U i l) *
          ((b l : X → ℂ) x * conj ((b j : X → ℂ) y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ = ∑ j, (b j : X → ℂ) x * conj ((b j : X → ℂ) y) := by
        simp [hU']

/-- The kernel does not depend on the orthonormal basis. -/
theorem kernel_eq_sum (hH : IsL2Space μ H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB μ H b) (x y : X) :
    kernel μ H x y = ∑ j, (b j : X → ℂ) x * conj ((b j : X → ℂ) y) := by
  have h : ∃ b, IsONB μ H b := ⟨b, hb⟩
  rw [kernel, dite_eq_left h]
  exact hH.sum_eq_sum hb h.choose_spec x y

/-- `𝐊(·, y)` belongs to the space. -/
theorem kernel_mem (hH : IsL2Space μ H) (y : X) : (fun x ↦ kernel μ H x y) ∈ H := by
  obtain ⟨b, hb⟩ := hH.exists_isONB
  have : (fun x ↦ kernel μ H x y) = ∑ j, conj ((b j : X → ℂ) y) • (b j : X → ℂ) := by
    funext x
    simp [hH.kernel_eq_sum hb, mul_comm]
  rw [this]
  exact H.sum_mem fun j _ ↦ H.smul_mem _ (b j).property

/-- The kernel is Hermitian. -/
theorem conj_kernel (hH : IsL2Space μ H) (x y : X) : conj (kernel μ H x y) = kernel μ H y x := by
  obtain ⟨b, hb⟩ := hH.exists_isONB
  simp [hH.kernel_eq_sum hb, mul_comm]

/-- The modulus of the kernel is symmetric. -/
theorem norm_kernel_comm (hH : IsL2Space μ H) (x y : X) :
    ‖kernel μ H x y‖ = ‖kernel μ H y x‖ := by
  rw [← hH.conj_kernel x y, RCLike.norm_conj]

/-- The formula `P u (x) = ∑ⱼ ⟨u, bⱼ⟩ bⱼ(x)` for the projection. -/
private theorem ip_kernel_eq_sum (hH : IsL2Space μ H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB μ H b) {u : X → ℂ} (hu : MemLp u 2 μ) (x : X) :
    ip μ u (fun y ↦ kernel μ H y x) = ∑ j, ip μ u (b j) * (b j : X → ℂ) x := by
  have h : ∀ y, u y * conj (kernel μ H y x) =
      ∑ j, (b j : X → ℂ) x * (u y * conj ((b j : X → ℂ) y)) := fun y ↦ by
    rw [hH.conj_kernel, hH.kernel_eq_sum hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [ip]
  simp_rw [h]
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_mul_conj hu (hH.memLp _ (b j).property)).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, mul_comm, ip]

/-- The reproducing property `f(x) = ⟨f, 𝐊(·, x)⟩`. -/
theorem reproducing (hH : IsL2Space μ H) {f : X → ℂ} (hf : f ∈ H) (x : X) :
    ip μ f (fun y ↦ kernel μ H y x) = f x := by
  obtain ⟨b, hb⟩ := hH.exists_isONB
  rw [hH.ip_kernel_eq_sum hb (hH.memLp f hf), ← hH.expansion hb hf]

/-- `∫ |𝐊(x, y)|² dμ(y) = 𝐊(x, x)`. -/
theorem integral_norm_kernel_sq (hH : IsL2Space μ H) (x : X) :
    ((∫ y, ‖kernel μ H x y‖ ^ 2 ∂μ : ℝ) : ℂ) = kernel μ H x x := by
  have h := hH.reproducing (hH.kernel_mem x) x
  rw [ip_self] at h
  simp_rw [hH.norm_kernel_comm x]
  exact h

/-- `|f(x)|² ≤ 𝐊(x, x) ‖f‖²`. -/
theorem norm_sq_le (hH : IsL2Space μ H) {f : X → ℂ} (hf : f ∈ H) (x : X) :
    ‖f x‖ ^ 2 ≤ ‖kernel μ H x x‖ * ∫ y, ‖f y‖ ^ 2 ∂μ := by
  obtain ⟨b, hb⟩ := hH.exists_isONB
  have hnorm : ∫ y, ‖f y‖ ^ 2 ∂μ = ∑ j, ‖ip μ f (b j)‖ ^ 2 := by
    have h := hH.ip_sum_left le_rfl Finset.univ (b.repr ⟨f, hf⟩) b (hH.memLp f hf)
    rw [b.sum_repr, ip_self] at h
    have h' : ∀ j, b.repr ⟨f, hf⟩ j * ip μ (b j) f = ((‖ip μ f (b j)‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [← hH.ip_eq_repr hb ⟨f, hf⟩ j, ← conj_ip μ f, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [h'] at h
    exact_mod_cast h
  have hK : ‖kernel μ H x x‖ = ∑ j, ‖(b j : X → ℂ) x‖ ^ 2 := by
    have h : kernel μ H x x = ((∑ j, ‖(b j : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      simp [hH.kernel_eq_sum hb, Complex.mul_conj']
    rw [h, Complex.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
  rw [hK, hnorm, mul_comm]
  have h1 : ‖f x‖ ≤ ∑ j, ‖ip μ f (b j)‖ * ‖(b j : X → ℂ) x‖ := by
    conv_lhs => rw [hH.expansion hb hf x]
    exact (norm_sum_le _ _).trans_eq (by simp)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `∫ |𝐊(y, x)|² dμ(y) = |𝐊(x, x)|`. -/
private theorem integral_norm_kernel_sq_left (hH : IsL2Space μ H) (x : X) :
    ∫ y, ‖kernel μ H y x‖ ^ 2 ∂μ = ‖kernel μ H x x‖ := by
  simp_rw [hH.norm_kernel_comm _ x]
  rw [← hH.integral_norm_kernel_sq x, Complex.norm_of_nonneg
    (integral_nonneg fun y ↦ sq_nonneg _)]

/-- If `|f(x)|² ≤ C ‖f‖²` on the space, then `𝐊(x, x) ≤ C`. -/
theorem norm_kernel_self_le (hH : IsL2Space μ H) {x : X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f ∈ H, ‖f x‖ ^ 2 ≤ C * ∫ y, ‖f y‖ ^ 2 ∂μ) : ‖kernel μ H x x‖ ≤ C := by
  have h1 := h _ (hH.kernel_mem x)
  rw [hH.integral_norm_kernel_sq_left, sq] at h1
  rcases (norm_nonneg (kernel μ H x x)).eq_or_lt with h0 | h0
  · rwa [← h0]
  · exact le_of_mul_le_mul_right h1 h0

/-- `|𝐊(x, y)|² ≤ 𝐊(x, x) 𝐊(y, y)`. -/
theorem norm_kernel_sq_le (hH : IsL2Space μ H) (x y : X) :
    ‖kernel μ H x y‖ ^ 2 ≤ ‖kernel μ H x x‖ * ‖kernel μ H y y‖ := by
  have h := hH.norm_sq_le (hH.kernel_mem y) x
  rwa [hH.integral_norm_kernel_sq_left] at h

/-- The orthogonal projection `P u (x) = ⟨u, 𝐊(·, x)⟩` belongs to the space. -/
theorem proj_mem (hH : IsL2Space μ H) {u : X → ℂ} (hu : MemLp u 2 μ) :
    (fun x ↦ ip μ u fun y ↦ kernel μ H y x) ∈ H := by
  obtain ⟨b, hb⟩ := hH.exists_isONB
  have : (fun x ↦ ip μ u fun y ↦ kernel μ H y x) = ∑ j, ip μ u (b j) • (b j : X → ℂ) := by
    funext x
    simp [hH.ip_kernel_eq_sum hb hu]
  rw [this]
  exact H.sum_mem fun j _ ↦ H.smul_mem _ (b j).property

/-- `u - P u` is orthogonal to the space. -/
theorem ip_sub_proj (hH : IsL2Space μ H) {u : X → ℂ} (hu : MemLp u 2 μ) {f : X → ℂ} (hf : f ∈ H) :
    ip μ (fun x ↦ u x - ip μ u fun y ↦ kernel μ H y x) f = 0 := by
  obtain ⟨b, hb⟩ := hH.exists_isONB
  set P : X → ℂ := fun x ↦ ip μ u fun y ↦ kernel μ H y x with hP
  have hPH : P ∈ H := hH.proj_mem hu
  have hg : MemLp (fun x ↦ u x - P x) 2 μ := hu.sub (hH.memLp _ hPH)
  have hj (j) : ip μ (b j) (fun x ↦ u x - P x) = 0 := by
    have hbj := hH.memLp _ (b j).property
    have h1 : ip μ P (b j) = ip μ u (b j) := by
      have e : ((∑ i, ip μ u (b i) • b i : H) : X → ℂ) = P := by
        funext x
        simp [hP, hH.ip_kernel_eq_sum hb hu]
      rw [← e, hH.ip_sum_left le_rfl _ _ _ hbj]
      simp [hb _ j]
    have h2 : ip μ (fun x ↦ u x - P x) (b j) = ip μ u (b j) - ip μ P (b j) := by
      simp only [ip]
      rw [← integral_sub (integrable_mul_conj hu hbj)
        (integrable_mul_conj (hH.memLp _ hPH) hbj)]
      simp_rw [sub_mul]
    rw [← conj_ip, h2, h1, sub_self, map_zero]
  have h := hH.ip_sum_left le_rfl Finset.univ (b.repr ⟨f, hf⟩) b hg
  rw [b.sum_repr] at h
  simp only [hj, mul_zero, Finset.sum_const_zero] at h
  rw [← conj_ip, h, map_zero]

/-- The scalar product of two linear combinations, expanded as a double sum. -/
private theorem ip_sum_sum (hH : IsL2Space μ H) {ν : Measure X} (hν : ν ≤ μ) {ι : Type*}
    [Fintype ι] (b : ι → H) (c d : ι → ℂ) :
    ip ν (∑ p, c p • b p : H) (∑ q, d q • b q : H) =
      ∑ p, ∑ q, c p * conj (d q) * ip ν (b p) (b q) := by
  have hm (f : H) : MemLp (f : X → ℂ) 2 ν := (hH.memLp _ f.property).mono_measure hν
  rw [hH.ip_sum_left hν _ _ _ (hm _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← conj_ip ν _ (b p : X → ℂ), hH.ip_sum_left hν _ _ _ (hm _), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_mul, conj_ip, mul_assoc]

/-- The integral of `|∑ cᵢ bᵢ|²` for a family which is orthogonal for `ν`. -/
private theorem integral_norm_sq_sum (hH : IsL2Space μ H) {ν : Measure X} (hν : ν ≤ μ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → H) (l : ι → ℝ)
    (hb : ∀ i j, ip ν (b i) (b j) = if i = j then (l i : ℂ) else 0) (c : ι → ℂ) :
    ∫ x, ‖((∑ i, c i • b i : H) : X → ℂ) x‖ ^ 2 ∂ν = ∑ i, l i * ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← ip_self, hH.ip_sum_sum hν, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hb, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Complex.mul_conj']
  push_cast
  ring

/-- The orthonormal basis which diagonalizes the form `∫_Ω f conj g`. -/
private theorem exists_diagonal_onb (hH : IsL2Space μ H) (Ω : Set X)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB μ H b) :
    ∃ l : Fin (finrank ℂ H) → ℝ, Antitone l ∧ ∃ b', IsONB μ H b' ∧
      ∀ i j, ip (μ.restrict Ω) (b' i) (b' j) = if i = j then (l i : ℂ) else 0 := by
  have := hH.finiteDimensional
  let M : Matrix (Fin (finrank ℂ H)) (Fin (finrank ℂ H)) ℂ :=
    Matrix.of fun p q ↦ ip (μ.restrict Ω) (b p) (b q)
  have hM : M.IsHermitian := Matrix.IsHermitian.ext fun p q ↦ conj_ip _ _ _
  let e := Fintype.card_fin (finrank ℂ H)
  let σ : Fin (finrank ℂ H) ≃ Fin (finrank ℂ H) :=
    (finCongr e.symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let U : Matrix (Fin (finrank ℂ H)) (Fin (finrank ℂ H)) ℂ := hM.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hD : star U * M * U = Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
    have := hM.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at this
  let v : Fin (finrank ℂ H) → H := fun i ↦ ∑ p, conj (U p (σ i)) • b p
  have hv (ν : Measure X) (hν : ν ≤ μ) (i j) : ip ν (v i) (v j) =
      (star U * (Matrix.of fun p q ↦ ip ν (b p) (b q)) * U) (σ i) (σ j) := by
    simp only [v]
    rw [hH.ip_sum_sum hν, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.of_apply,
      Finset.sum_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hon (i j) : ip μ (v i) (v j) = if i = j then 1 else 0 := by
    have h1 : (Matrix.of fun p q ↦ ip μ (b p) (b q)) = 1 := by
      ext p q
      simp [hb p q, Matrix.one_apply]
    rw [hv μ le_rfl, h1, mul_one, hU, Matrix.one_apply]
    simp [σ.injective.eq_iff]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := hH.ip_sum_sum le_rfl v c (Pi.single j 1)
    have h0 (t : X → ℂ) : ip μ ((0 : H) : X → ℂ) t = 0 := by simp [ip]
    rw [hc, h0] at this
    simpa [hon, Pi.single_apply, apply_ite conj, mul_ite, ite_mul] using this.symm
  refine ⟨fun i ↦ hM.eigenvalues₀ (finCongr e.symm i),
    fun i j hij ↦ hM.eigenvalues₀_antitone (by simpa using hij),
    Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge, ?_, ?_⟩
  · simpa [IsONB] using hon
  · intro i j
    simp only [Basis.coe_mk]
    rw [hv _ Measure.restrict_le_self]
    change (star U * M * U) (σ i) (σ j) = _
    rw [hD, Matrix.diagonal_apply]
    simp only [σ.injective.eq_iff]
    refine if_congr Iff.rfl ?_ rfl
    simp [σ, Matrix.IsHermitian.eigenvalues]

/-- The eigenvalues of the concentration operator, with an orthonormal basis of eigenfunctions. -/
theorem exists_eigenbasis (hH : IsL2Space μ H) (Ω : Set X) :
    Antitone (concentrationEigenvalue μ H Ω) ∧
      (∀ i, 0 ≤ concentrationEigenvalue μ H Ω i ∧ concentrationEigenvalue μ H Ω i ≤ 1) ∧
      ∃ b, IsONB μ H b ∧ ∀ i j, ip (μ.restrict Ω) (b i) (b j) =
        if i = j then (concentrationEigenvalue μ H Ω i : ℂ) else 0 := by
  obtain ⟨b, hb⟩ := hH.exists_isONB
  have h := hH.exists_diagonal_onb Ω hb
  have hl : concentrationEigenvalue μ H Ω = h.choose := by
    rw [concentrationEigenvalue, dite_eq_left h]
  obtain ⟨hanti, b', hb', hd⟩ := h.choose_spec
  rw [hl]
  refine ⟨hanti, fun i ↦ ?_, b', hb', hd⟩
  have hi : ∫ x in Ω, ‖(b' i : X → ℂ) x‖ ^ 2 ∂μ = h.choose i := by
    apply Complex.ofReal_injective
    rw [← ip_self, hd, ite_eq_left rfl]
  have h1 : ∫ x, ‖(b' i : X → ℂ) x‖ ^ 2 ∂μ = 1 := by
    apply Complex.ofReal_injective
    rw [← ip_self, hb', ite_eq_left rfl, Complex.ofReal_one]
  rw [← hi, ← h1]
  exact ⟨integral_nonneg fun x ↦ sq_nonneg _,
    setIntegral_le_integral (hH.integrable_norm_sq (b' i).property)
      (.of_forall fun x ↦ sq_nonneg _)⟩

/-- The eigenfunctions satisfy `λ φ(x) = ∫_Ω φ(y) 𝐊(x, y) dμ(y)`. -/
theorem eigenfunction_eq (hH : IsL2Space μ H) (Ω : Set X)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB μ H b)
    (hd : ∀ i j, ip (μ.restrict Ω) (b i) (b j) =
      if i = j then (concentrationEigenvalue μ H Ω i : ℂ) else 0) (i : Fin (finrank ℂ H)) (x : X) :
    (concentrationEigenvalue μ H Ω i : ℂ) * (b i : X → ℂ) x =
      ∫ y in Ω, (b i : X → ℂ) y * kernel μ H x y ∂μ := by
  have h : ∀ y, (b i : X → ℂ) y * kernel μ H x y =
      ∑ j, (b j : X → ℂ) x * ((b i : X → ℂ) y * conj ((b j : X → ℂ) y)) := fun y ↦ by
    rw [hH.kernel_eq_sum hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hm (j) : MemLp (b j : X → ℂ) 2 (μ.restrict Ω) := (hH.memLp _ (b j).property).restrict Ω
  simp_rw [h]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_conj (hm i) (hm j)).const_mul _]
  have hip (j) : ∫ y in Ω, (b i : X → ℂ) y * conj ((b j : X → ℂ) y) ∂μ =
      ip (μ.restrict Ω) (b i) (b j) := rfl
  simp_rw [integral_const_mul, hip, hd]
  simp [mul_comm]

/-- The trace of the concentration operator (Section 7). -/
theorem sum_concentrationEigenvalue (hH : IsL2Space μ H) (Ω : Set X) :
    ∑ i, concentrationEigenvalue μ H Ω i = ∫ x in Ω, ‖kernel μ H x x‖ ∂μ := by
  obtain ⟨-, -, b, hb, hd⟩ := hH.exists_eigenbasis Ω
  have hK (x : X) : ‖kernel μ H x x‖ = ∑ i, ‖(b i : X → ℂ) x‖ ^ 2 := by
    have h : kernel μ H x x = ((∑ i, ‖(b i : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      simp [hH.kernel_eq_sum hb, Complex.mul_conj']
    rw [h, Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [hK]
  rw [integral_finsetSum _ fun i _ ↦ (hH.integrable_norm_sq (b i).property).restrict]
  refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_injective ?_
  rw [← ip_self, hd, ite_eq_left rfl]

/-- The double integral of `|𝐊|²` over `Ω × Ω` in terms of the matrix of the restricted form. -/
private theorem integral_integral_norm_kernel_sq (hH : IsL2Space μ H)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB μ H b) (Ω : Set X) :
    ((∫ x in Ω, ∫ y in Ω, ‖kernel μ H x y‖ ^ 2 ∂μ ∂μ : ℝ) : ℂ) =
      ∑ i, ∑ j, ip (μ.restrict Ω) (b i) (b j) * conj (ip (μ.restrict Ω) (b i) (b j)) := by
  let f (i j : Fin (finrank ℂ H)) (x : X) : ℂ := (b i : X → ℂ) x * conj ((b j : X → ℂ) x)
  have hm (j) : MemLp (b j : X → ℂ) 2 (μ.restrict Ω) := (hH.memLp _ (b j).property).restrict Ω
  have hf (i j) : Integrable (f i j) (μ.restrict Ω) := integrable_mul_conj (hm i) (hm j)
  have hfc (i j) : Integrable (fun y ↦ conj (f i j y)) (μ.restrict Ω) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hf i j)
  have hpt (x y : X) : ((‖kernel μ H x y‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, f i j x * conj (f i j y) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hH.kernel_eq_sum hb, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, map_mul, Complex.conj_conj]
    ring
  have hin (x : X) : ((∫ y in Ω, ‖kernel μ H x y‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ i, ∑ j, f i j x * conj (ip (μ.restrict Ω) (b i) (b j)) := by
    rw [← integral_complex_ofReal]
    simp only [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hfc i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hfc i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_conj]
    rfl
  rw [← integral_complex_ofReal]
  simp only [hin]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hf i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hf i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _

/-- The trace of the square of the concentration operator (Section 7). -/
theorem sum_concentrationEigenvalue_sq (hH : IsL2Space μ H) (Ω : Set X) :
    ∑ i, concentrationEigenvalue μ H Ω i ^ 2 =
      ∫ x in Ω, ∫ y in Ω, ‖kernel μ H x y‖ ^ 2 ∂μ ∂μ := by
  obtain ⟨-, -, b, hb, hd⟩ := hH.exists_eigenbasis Ω
  apply Complex.ofReal_injective
  rw [hH.integral_integral_norm_kernel_sq hb, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hd, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Complex.conj_ofReal, sq, Complex.ofReal_mul]

/-- The lower bound for the number of large eigenvalues in Section 5.1. -/
theorem le_card_eigenvalue (hH : IsL2Space μ H) (Ω : Set X) {γ : ℝ} (hγ : γ < 1) :
    (∑ i, concentrationEigenvalue μ H Ω i) - 1 / (1 - γ) *
      ((∑ i, concentrationEigenvalue μ H Ω i) - ∑ i, concentrationEigenvalue μ H Ω i ^ 2) ≤
        Nat.card {i // γ < concentrationEigenvalue μ H Ω i} := by
  obtain ⟨-, h01, -⟩ := hH.exists_eigenbasis Ω
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := h01 i
  have hg : 0 < 1 - γ := by linarith
  rw [one_div_mul_eq_div, sub_le_iff_le_add]
  split_ifs with h
  · have : 0 ≤ (concentrationEigenvalue μ H Ω i - concentrationEigenvalue μ H Ω i ^ 2) /
        (1 - γ) := div_nonneg (by nlinarith) hg.le
    linarith
  · rw [zero_add, le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) h0]

/-- The upper bound for the number of eigenvalues that are not small in Section 5.2. -/
theorem card_eigenvalue_le (hH : IsL2Space μ H) (Ω : Set X) {δ : ℝ} (hδ : 0 < δ) :
    (Nat.card {i // δ ≤ concentrationEigenvalue μ H Ω i} : ℝ) ≤
      (∑ i, concentrationEigenvalue μ H Ω i) + 1 / δ *
        ((∑ i, concentrationEigenvalue μ H Ω i) - ∑ i, concentrationEigenvalue μ H Ω i ^ 2) := by
  obtain ⟨-, h01, -⟩ := hH.exists_eigenbasis Ω
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := h01 i
  rw [one_div_mul_eq_div]
  have hn : 0 ≤ concentrationEigenvalue μ H Ω i - concentrationEigenvalue μ H Ω i ^ 2 := by
    nlinarith
  split_ifs with h
  · have : 1 - concentrationEigenvalue μ H Ω i ≤
        (concentrationEigenvalue μ H Ω i - concentrationEigenvalue μ H Ω i ^ 2) / δ := by
      rw [le_div_iff₀ hδ]
      nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.2 h1)]
    linarith
  · exact add_nonneg h0 (div_nonneg hn hδ.le)

/-- The part of the Weyl–Courant lemma that is used in Section 4.3: if `∫_Ω |f|² ≥ δ ‖f‖²` on a
subspace `F` of the space, there are at least `dim F` eigenvalues `≥ δ`. -/
theorem finrank_le_card_eigenvalue (hH : IsL2Space μ H) (Ω : Set X) {F : Submodule ℂ (X → ℂ)}
    (hF : F ≤ H) {δ : ℝ} (h : ∀ f ∈ F, δ * ∫ x, ‖f x‖ ^ 2 ∂μ ≤ ∫ x in Ω, ‖f x‖ ^ 2 ∂μ) :
    finrank ℂ F ≤ Nat.card {i // δ ≤ concentrationEigenvalue μ H Ω i} := by
  obtain ⟨-, -, b, hb, hd⟩ := hH.exists_eigenbasis Ω
  have := hH.finiteDimensional
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le hF
  by_contra! hlt
  -- some `f ≠ 0` in `F` is orthogonal to the eigenfunctions with eigenvalue `≥ δ`
  let T : F →ₗ[ℂ] ({i // δ ≤ concentrationEigenvalue μ H Ω i} → ℂ) :=
    LinearMap.pi fun i ↦ (b.coord i.val).comp (Submodule.inclusion hF)
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt <| by
    rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  obtain ⟨f, hfT, hf0⟩ := (Submodule.ne_bot_iff _).mp hker
  let g : H := Submodule.inclusion hF f
  set c : Fin (finrank ℂ H) → ℂ := fun i ↦ b.repr g i
  have hg : ∑ i, c i • b i = g := b.sum_repr g
  have hc0 (i) (hi : δ ≤ concentrationEigenvalue μ H Ω i) : c i = 0 :=
    congrFun (LinearMap.mem_ker.1 hfT) ⟨i, hi⟩
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra! h
    have hg0 : g = 0 := by rw [← hg]; simp [h]
    exact hf0 (Subtype.ext (congrArg (fun u : H ↦ (u : X → ℂ)) hg0))
  have h1 := hH.integral_norm_sq_sum le_rfl b (fun _ ↦ 1) (by simpa [IsONB] using hb) c
  have h2 := hH.integral_norm_sq_sum Measure.restrict_le_self b _ hd c
  rw [hg] at h1 h2
  have h3 : δ * ∑ i, 1 * ‖c i‖ ^ 2 ≤ ∑ i, concentrationEigenvalue μ H Ω i * ‖c i‖ ^ 2 := by
    rw [← h1, ← h2]
    exact h _ f.property
  rw [Finset.mul_sum] at h3
  refine h3.not_gt (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩)
  · rcases le_or_gt δ (concentrationEigenvalue μ H Ω i) with hi | hi
    · simp [hc0 i hi]
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
  · rw [one_mul]
    exact mul_lt_mul_of_pos_right (not_le.1 fun hk' ↦ hk (hc0 k hk'))
      (pow_pos (norm_pos_iff.2 hk) 2)

end IsL2Space

end WeightedFekete

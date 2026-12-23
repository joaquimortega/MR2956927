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

/-- There is an orthonormal basis. -/
theorem exists_isONB (hH : IsL2Space μ H) : ∃ b, IsONB μ H b := by sorry

/-- The kernel does not depend on the orthonormal basis. -/
theorem kernel_eq_sum (hH : IsL2Space μ H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB μ H b) (x y : X) :
    kernel μ H x y = ∑ j, (b j : X → ℂ) x * conj ((b j : X → ℂ) y) := by sorry

/-- `𝐊(·, y)` belongs to the space. -/
theorem kernel_mem (hH : IsL2Space μ H) (y : X) : (fun x ↦ kernel μ H x y) ∈ H := by sorry

/-- The kernel is Hermitian. -/
theorem conj_kernel (hH : IsL2Space μ H) (x y : X) : conj (kernel μ H x y) = kernel μ H y x := by
  sorry

/-- The reproducing property `f(x) = ⟨f, 𝐊(·, x)⟩`. -/
theorem reproducing (hH : IsL2Space μ H) {f : X → ℂ} (hf : f ∈ H) (x : X) :
    ip μ f (fun y ↦ kernel μ H y x) = f x := by sorry

/-- `∫ |𝐊(x, y)|² dμ(y) = 𝐊(x, x)`. -/
theorem integral_norm_kernel_sq (hH : IsL2Space μ H) (x : X) :
    ((∫ y, ‖kernel μ H x y‖ ^ 2 ∂μ : ℝ) : ℂ) = kernel μ H x x := by sorry

/-- `|f(x)|² ≤ 𝐊(x, x) ‖f‖²`. -/
theorem norm_sq_le (hH : IsL2Space μ H) {f : X → ℂ} (hf : f ∈ H) (x : X) :
    ‖f x‖ ^ 2 ≤ ‖kernel μ H x x‖ * ∫ y, ‖f y‖ ^ 2 ∂μ := by sorry

/-- If `|f(x)|² ≤ C ‖f‖²` on the space, then `𝐊(x, x) ≤ C`. -/
theorem norm_kernel_self_le (hH : IsL2Space μ H) {x : X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f ∈ H, ‖f x‖ ^ 2 ≤ C * ∫ y, ‖f y‖ ^ 2 ∂μ) : ‖kernel μ H x x‖ ≤ C := by sorry

/-- `|𝐊(x, y)|² ≤ 𝐊(x, x) 𝐊(y, y)`. -/
theorem norm_kernel_sq_le (hH : IsL2Space μ H) (x y : X) :
    ‖kernel μ H x y‖ ^ 2 ≤ ‖kernel μ H x x‖ * ‖kernel μ H y y‖ := by sorry

/-- The orthogonal projection `P u (x) = ⟨u, 𝐊(·, x)⟩` belongs to the space. -/
theorem proj_mem (hH : IsL2Space μ H) {u : X → ℂ} (hu : MemLp u 2 μ) :
    (fun x ↦ ip μ u fun y ↦ kernel μ H y x) ∈ H := by sorry

/-- `u - P u` is orthogonal to the space. -/
theorem ip_sub_proj (hH : IsL2Space μ H) {u : X → ℂ} (hu : MemLp u 2 μ) {f : X → ℂ} (hf : f ∈ H) :
    ip μ (fun x ↦ u x - ip μ u fun y ↦ kernel μ H y x) f = 0 := by sorry

/-- The eigenvalues of the concentration operator, with an orthonormal basis of eigenfunctions. -/
theorem exists_eigenbasis (hH : IsL2Space μ H) (Ω : Set X) :
    Antitone (concentrationEigenvalue μ H Ω) ∧
      (∀ i, 0 ≤ concentrationEigenvalue μ H Ω i ∧ concentrationEigenvalue μ H Ω i ≤ 1) ∧
      ∃ b, IsONB μ H b ∧ ∀ i j, ip (μ.restrict Ω) (b i) (b j) =
        if i = j then (concentrationEigenvalue μ H Ω i : ℂ) else 0 := by sorry

/-- The eigenfunctions satisfy `λ φ(x) = ∫_Ω φ(y) 𝐊(x, y) dμ(y)`. -/
theorem eigenfunction_eq (hH : IsL2Space μ H) (Ω : Set X)
    {b : Basis (Fin (finrank ℂ H)) ℂ H} (hb : IsONB μ H b)
    (hd : ∀ i j, ip (μ.restrict Ω) (b i) (b j) =
      if i = j then (concentrationEigenvalue μ H Ω i : ℂ) else 0) (i : Fin (finrank ℂ H)) (x : X) :
    (concentrationEigenvalue μ H Ω i : ℂ) * (b i : X → ℂ) x =
      ∫ y in Ω, (b i : X → ℂ) y * kernel μ H x y ∂μ := by sorry

/-- The trace of the concentration operator (Section 7). -/
theorem sum_concentrationEigenvalue (hH : IsL2Space μ H) (Ω : Set X) :
    ∑ i, concentrationEigenvalue μ H Ω i = ∫ x in Ω, ‖kernel μ H x x‖ ∂μ := by sorry

/-- The trace of the square of the concentration operator (Section 7). -/
theorem sum_concentrationEigenvalue_sq (hH : IsL2Space μ H) (Ω : Set X) :
    ∑ i, concentrationEigenvalue μ H Ω i ^ 2 =
      ∫ x in Ω, ∫ y in Ω, ‖kernel μ H x y‖ ^ 2 ∂μ ∂μ := by sorry

/-- The lower bound for the number of large eigenvalues in Section 5.1. -/
theorem le_card_eigenvalue (hH : IsL2Space μ H) (Ω : Set X) {γ : ℝ} (hγ : γ < 1) :
    (∑ i, concentrationEigenvalue μ H Ω i) - 1 / (1 - γ) *
      ((∑ i, concentrationEigenvalue μ H Ω i) - ∑ i, concentrationEigenvalue μ H Ω i ^ 2) ≤
        Nat.card {i // γ < concentrationEigenvalue μ H Ω i} := by sorry

/-- The upper bound for the number of eigenvalues that are not small in Section 5.2. -/
theorem card_eigenvalue_le (hH : IsL2Space μ H) (Ω : Set X) {δ : ℝ} (hδ : 0 < δ) :
    (Nat.card {i // δ ≤ concentrationEigenvalue μ H Ω i} : ℝ) ≤
      (∑ i, concentrationEigenvalue μ H Ω i) + 1 / δ *
        ((∑ i, concentrationEigenvalue μ H Ω i) - ∑ i, concentrationEigenvalue μ H Ω i ^ 2) := by
  sorry

/-- The part of the Weyl–Courant lemma that is used in Section 4.3: if `∫_Ω |f|² ≥ δ ‖f‖²` on a
subspace `F` of the space, there are at least `dim F` eigenvalues `≥ δ`. -/
theorem finrank_le_card_eigenvalue (hH : IsL2Space μ H) (Ω : Set X) {F : Submodule ℂ (X → ℂ)}
    (hF : F ≤ H) {δ : ℝ} (h : ∀ f ∈ F, δ * ∫ x, ‖f x‖ ^ 2 ∂μ ≤ ∫ x in Ω, ‖f x‖ ^ 2 ∂μ) :
    finrank ℂ F ≤ Nat.card {i // δ ≤ concentrationEigenvalue μ H Ω i} := by sorry

end IsL2Space

end WeightedFekete

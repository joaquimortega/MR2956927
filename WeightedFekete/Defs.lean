/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Defs

/-!
# Weighted Fekete sets: definitions

Definitions of Sections 1 and 2 of Y. Ameur, J. Ortega-Cerdà, *Beurling–Landau densities of weighted
Fekete sets and correlation kernel estimates*, J. Funct. Anal. 263 (2012), 1825–1861.

The area measure is normalized, `dA = dx dy / π`, and `ΔQ = ∂∂̄Q` is one quarter of the usual
Laplacian. The potential takes values in `ℝ ∪ {+∞}`.

The paper indexes the spaces of weighted polynomials by a real number `t = nρ`. Here `H̃ₜ` is the
space of the functions `p e^{-tQ/2}`, `p` a polynomial of degree `< t`. If `t` is not an integer,
the paper rounds it; with real `t` the degrees and the weights of products add up (see
`NOTEBOOK.md`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bornology AnalysisToolkit
open scoped ComplexConjugate ENNReal Topology

namespace WeightedFekete

/-- The normalized area measure `dA = π⁻¹ dx dy`. -/
def areaMeasure : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • volume

/-- Subharmonic functions `u : ℂ → ℝ`: upper semicontinuous, with the sub-mean value property on all
circles. -/
structure IsSubharmonic (u : ℂ → ℝ) : Prop where
  upperSemicontinuous : UpperSemicontinuous u
  circleIntegrable : ∀ z r, 0 < r → CircleIntegrable u z r
  le_circleAverage : ∀ z r, 0 < r → u z ≤ Real.circleAverage u z r

/-- The class `SH_Q` of the subharmonic minorants `u ≤ Q` with `u(z) ≤ log⁺ |z|² + const`. -/
def subharmonicMinorants (Q : ℂ → WithTop ℝ) : Set (ℂ → ℝ) :=
  {u | IsSubharmonic u ∧ (∃ C : ℝ, ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) ∧
    ∀ z, (u z : WithTop ℝ) ≤ Q z}

/-- The equilibrium potential `Q̂(z) = sup {u(z) : u ∈ SH_Q}`. -/
def equilibriumPotential (Q : ℂ → WithTop ℝ) (z : ℂ) : ℝ :=
  sSup ((fun u : ℂ → ℝ ↦ u z) '' subharmonicMinorants Q)

/-- The droplet `S = {Q = Q̂}`. -/
def droplet (Q : ℂ → WithTop ℝ) : Set ℂ := {z | Q z = (equilibriumPotential Q z : WithTop ℝ)}

/-- The finite values of `Q` (and `0` where `Q = +∞`). -/
def finitePart (Q : ℂ → WithTop ℝ) (z : ℂ) : ℝ := (Q z).untopD 0

/-- The normalized Laplacian `ΔQ = ∂∂̄Q`, used only where `Q` is finite and smooth. -/
def lap (Q : ℂ → WithTop ℝ) (z : ℂ) : ℝ := ddbar (finitePart Q) z

/-- The standing assumptions of the paper (Section 1.1): `Q` is lower semicontinuous, not
identically `+∞`, `Q(z) / log |z|² → +∞`, and `Q` is of class `C³` and strictly subharmonic in a
neighbourhood of the droplet. (Then `Q` attains its minimum at a point of the droplet, so the
droplet is not empty and `Q` is finite on a nonempty open set.) -/
structure IsAdmissible (Q : ℂ → WithTop ℝ) : Prop where
  lowerSemicontinuous : LowerSemicontinuous Q
  exists_ne_top : ∃ z, Q z ≠ ⊤
  growth : ∀ A : ℝ, ∀ᶠ z in cobounded ℂ, ((A * Real.log (‖z‖ ^ 2) : ℝ) : WithTop ℝ) ≤ Q z
  smooth : ∃ Λ : Set ℂ, IsOpen Λ ∧ droplet Q ⊆ Λ ∧ (∀ z ∈ Λ, Q z ≠ ⊤) ∧
    ContDiffOn ℝ 3 (finitePart Q) Λ ∧ ∀ z ∈ Λ, 0 < lap Q z

/-- The weight `e^{-tQ}`, equal to `0` where `Q = +∞`. -/
def expWeight (Q : ℂ → WithTop ℝ) (t : ℝ) (z : ℂ) : ℝ :=
  if Q z = ⊤ then 0 else Real.exp (-(t * finitePart Q z))

/-- The weighted Vandermonde determinant `Vₙ`. -/
def vandermonde (Q : ℂ → WithTop ℝ) (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  (∏ i, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) * ∏ i, expWeight Q n (z i)

/-- `F = {z₁, …, zₙ}` is an `n`-Fekete set: it maximizes `Vₙ`. -/
def IsFekete (Q : ℂ → WithTop ℝ) (n : ℕ) (F : Finset ℂ) : Prop :=
  ∃ z : Fin n → ℂ, (F : Set ℂ) = range z ∧ ∀ w : Fin n → ℂ, vandermonde Q n w ≤ vandermonde Q n z

/-- The quotient `#(Zₙ ∩ D(zₙ; R/√n)) / (R² ΔQ(zₙ))` of Definition 1.2. -/
def densityQuotient (Q : ℂ → WithTop ℝ) (Z : ℕ → Finset ℂ) (ζ : ℕ → ℂ) (R : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (((Z n : Set ℂ) ∩ ball (ζ n) (R / √n)).encard : ℝ≥0∞) / ENNReal.ofReal (R ^ 2 * lap Q (ζ n))

/-- The lower Beurling–Landau density `D⁻(Z; ζ)`. -/
def lowerDensity (Q : ℂ → WithTop ℝ) (Z : ℕ → Finset ℂ) (ζ : ℕ → ℂ) : ℝ≥0∞ :=
  liminf (fun R : ℝ ↦ liminf (fun n : ℕ ↦ densityQuotient Q Z ζ R n) atTop) atTop

/-- The upper Beurling–Landau density `D⁺(Z; ζ)`. -/
def upperDensity (Q : ℂ → WithTop ℝ) (Z : ℕ → Finset ℂ) (ζ : ℕ → ℂ) : ℝ≥0∞ :=
  limsup (fun R : ℝ ↦ limsup (fun n : ℕ ↦ densityQuotient Q Z ζ R n) atTop) atTop

/-- `δₙ = log² n / √n`. -/
def logScale (n : ℕ) : ℝ := Real.log n ^ 2 / √n

/-- The Ginibre potential `Q(z) = |z|²`. -/
def ginibre (z : ℂ) : WithTop ℝ := ((‖z‖ ^ 2 : ℝ) : WithTop ℝ)

/-! ### Weighted polynomials and the correlation kernel -/

/-- The space `H̃ₜ` of the weighted polynomials `p e^{-tQ/2}`, where `p` has degree `< t`. -/
def weightedPoly (Q : ℂ → WithTop ℝ) (t : ℝ) : Submodule ℂ (ℂ → ℂ) :=
  (Polynomial.degreeLT ℂ ⌈t⌉₊).map
    ({ toFun := fun p z ↦ p.eval z * (expWeight Q (t / 2) z : ℂ)
       map_add' := fun p q ↦ by ext z; simp [add_mul]
       map_smul' := fun c p ↦ by ext z; simp [mul_assoc] } : Polynomial ℂ →ₗ[ℂ] ℂ → ℂ)

variable {X : Type*} [MeasurableSpace X]

/-- The scalar product `∫ f conj g dμ` of two functions. -/
def ip (μ : Measure X) (f g : X → ℂ) : ℂ := ∫ x, f x * conj (g x) ∂μ

/-- `b` is an orthonormal basis of the space of functions `H`. -/
def IsONB (μ : Measure X) (H : Submodule ℂ (X → ℂ)) (b : Basis (Fin (finrank ℂ H)) ℂ H) : Prop :=
  ∀ i j, ip μ (b i) (b j) = if i = j then 1 else 0

open Classical in
/-- The reproducing kernel `∑ⱼ eⱼ(x) conj eⱼ(y)` of a space of functions. -/
def kernel (μ : Measure X) (H : Submodule ℂ (X → ℂ)) (x y : X) : ℂ :=
  if h : ∃ b, IsONB μ H b then ∑ j, (h.choose j : X → ℂ) x * conj ((h.choose j : X → ℂ) y) else 0

/-- The correlation kernel `𝐊ₜ(z, w)` of the potential `Q`. -/
def corrKernel (Q : ℂ → WithTop ℝ) (t : ℝ) (z w : ℂ) : ℂ :=
  kernel areaMeasure (weightedPoly Q t) z w

open Classical in
/-- The eigenvalues, in decreasing order, of the concentration operator `f ↦ P(1_Ω f)` on `H`: the
diagonal entries of the form `∫_Ω f conj g` in an orthonormal basis for which it is diagonal. -/
def concentrationEigenvalue (μ : Measure X) (H : Submodule ℂ (X → ℂ)) (Ω : Set X) :
    Fin (finrank ℂ H) → ℝ :=
  if h : ∃ l : Fin (finrank ℂ H) → ℝ, Antitone l ∧ ∃ b, IsONB μ H b ∧
    ∀ i j, ip (μ.restrict Ω) (b i) (b j) = if i = j then (l i : ℂ) else 0 then h.choose else 0

/-! ### Triangular families -/

/-- A family is uniformly separated if `|z - w| > s/√n` for distinct points of `Zₙ`. -/
def IsUniformlySeparated (Z : ℕ → Finset ℂ) : Prop :=
  ∃ s > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Z n, ∀ w ∈ Z n, z ≠ w → s / √n < dist z w

/-- `ρ`-interpolating families (Section 2.2). -/
def IsInterpolating (Q : ℂ → WithTop ℝ) (ρ : ℝ) (Z : ℕ → Finset ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ c : ℂ → ℂ, ∃ f ∈ weightedPoly Q (n * ρ), (∀ z ∈ Z n, f z = c z) ∧
    ∫ z, ‖f z‖ ^ 2 ∂areaMeasure ≤ C * (1 / (n * ρ)) * ∑ z ∈ Z n, ‖c z‖ ^ 2

/-- The class `M_{S,ρ}` (Definition 2.2). -/
def IsMFamily (Q : ℂ → WithTop ℝ) (ρ : ℝ) (Z : ℕ → Finset ℂ) : Prop :=
  (∀ n, (Z n : Set ℂ) ⊆ droplet Q) ∧ ∃ s > (0 : ℝ),
    (∀ n : ℕ, 1 ≤ n → ∀ z ∈ Z n, ∀ w ∈ Z n, z ≠ w → 2 * s / √n < dist z w) ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z in cthickening (s / √n) (droplet Q), ‖f z‖ ^ 2 ∂areaMeasure ≤
        C * (1 / (n * ρ)) * ∑ z ∈ Z n, ‖f z‖ ^ 2

/-- The set `Sₙ = {z ∈ S : dist(z, ℂ ∖ S) ≥ 2δₙ}`. -/
def innerDroplet (Q : ℂ → WithTop ℝ) (n : ℕ) : Set ℂ :=
  {z ∈ droplet Q | 2 * logScale n ≤ infDist z (droplet Q)ᶜ}

/-- The class `M_{Sₙ,ρ}` (Definition 2.3). -/
def IsInnerMFamily (Q : ℂ → WithTop ℝ) (ρ : ℝ) (Z : ℕ → Finset ℂ) : Prop :=
  (∀ n, (Z n : Set ℂ) ⊆ droplet Q) ∧ IsUniformlySeparated Z ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f ∈ weightedPoly Q (n * ρ),
      ∫ z in innerDroplet Q n, ‖f z‖ ^ 2 ∂areaMeasure ≤ C * (1 / (n * ρ)) * ∑ z ∈ Z n, ‖f z‖ ^ 2

end WeightedFekete

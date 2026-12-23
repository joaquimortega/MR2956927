# Referee report rv1: foundations and equilibrium measure

Scope: `Defs`, `Space`, `Subharmonic`, `Droplet`, `Local`, `Equilibrium`; `blueprint/A_foundations.md`, `blueprint/E_equilibrium.md`; NOTEBOOK entries 6, 7, 12 (and 5, because `Defs` uses the scale). The paper was read in the PDF (pp. 1826–1833) and in the text (§3–§7). `scratch/PLAN.md` was not opened. The Lean statements are all `sorry`; the checks below are by hand, except where a Lean file is named.

| Module | Verdict |
|---|---|
| Defs | accept after minor changes (D1, D2; the docstring repeats the wrong claim N1) |
| Space | accept, no findings |
| Subharmonic | accept; the proof document should reuse Tau Ceti (S1) |
| Droplet | accept after changes: all statements are true, but `Q̂` continuous and `S` compact belong here (E1) |
| Local | accept, one remark (L1) |
| Equilibrium | true as stated, but **change before freezing**: E1 (superfluous hypothesis), E2 (import), E3 (gap in step 4) |
| NOTEBOOK 6 | first sentence is wrong, must be corrected (N1); 5, 7 right; 12 wording |

No blockers. No false statement found.

## Majors

**E1. `hc : Continuous (expWeight Q 1)` is superfluous in all four theorems of `Equilibrium.lean`** (`continuous_equilibriumPotential`, `isCompact_droplet`, `integral_equilibriumPotential_mul_ddbar`, `theorem1_1_tendsto`). The paper only assumes that `e^{-Q/2}` is upper semicontinuous (p. 1826), so with `hc` Theorem 1.1 (2) is weaker than printed, e.g. for a potential that is `+∞` off a closed disc and finite on it. Proof without `hc` (touching argument of A3 plus continuity of `Q` near `S` only):
 - `closure S` is compact and contained in `Λ`, so `Q` is uniformly continuous near `S`. For `u ∈ SH_Q`, `z ∈ S`, small `r`: `(u*k_r)(z) ≤ (Q*k_r)(z) ≤ Q(z) + ε(r)`, `ε(r) → 0` independent of `u` and `z`.
 - `u*k_r - ε(r)` is subharmonic, has the right growth and is `≤ Q` on `S`; by the touching argument it is `≤ Q` on `ℂ`, hence `≤ Q̂`.
 - So `u ≤ u*k_r ≤ Q̂ + ε(r)` on `ℂ`. Take `u ≥ min Q` (replace `u` by `max(u, min Q)`): the functions `u*k_r` are equicontinuous on compact sets for fixed `r`, and `sup_u u*k_r` is within `ε(r)` of `Q̂`. So `Q̂` is continuous, and then `Q̂ ∈ SH_Q`.
 - `S = {Q ≤ Q̂}` is closed, because `Q` is lsc and `Q̂` is continuous.
 - Steps 3–9 of E use only the continuity of `Q̂`, `S` closed, and `Q ∈ C²` near `S`. In step 3, `Q̂(z±h) ≤ Q(z±h)` is needed only for `z ∈ S`, `|h|` small.

 *Fix.* Delete `hc` everywhere and the last sentence of the module docstring. Move to `Droplet.lean`:
 ```lean
 theorem equilibriumPotential_mem (hQ : IsAdmissible Q) :
     equilibriumPotential Q ∈ subharmonicMinorants Q
 theorem continuous_equilibriumPotential (hQ : IsAdmissible Q) : Continuous (equilibriumPotential Q)
 theorem isCompact_droplet (hQ : IsAdmissible Q) : IsCompact (droplet Q)
 ```
 Consequences: `lowerSemicontinuous_equilibriumPotential` and `exists_minorant_near` become corollaries (take `u = Q̂`, no `ε`) and can be removed; in `exists_weight` (B1) one can take `U = Q̂`; `exists_continuous_minorant` is needed no more; the remark "`S` need not be closed" in B3 can go; `droplet Q` is measurable in all the integrals over it.

**E2. `Equilibrium.lean` cannot use Lemma 2.10 (ii).** Step 8 needs it, but the file imports only `Asymptotics`, which imports `Projection`, not `Damping`. Checked: with `import WeightedFekete.Equilibrium`, `IsAdmissible.lemma2_10_ii` is an unknown constant (`scratch/rv1_a.lean`). *Fix.* Add `public import WeightedFekete.Damping`; in README write "Asymptotics, Damping → Equilibrium".

**E3. Step 4 of E (`Q̂` harmonic off `S`) has a gap.** "The Poisson modification is subharmonic" is not immediate for `IsSubharmonic`, which asks for the sub-mean property on **all** circles. At points of `D` it is clear only for circles inside `D`. A local-to-global lemma is needed and is stated nowhere. *Fix.* Tau Ceti has what is needed: `TauCeti.SubharmonicOn` (continuous, local sub-mean property on balls), `TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere` (Dirichlet problem on a ball) and `TauCeti.SubharmonicOn.le_of_le_sphere`. The bridge
 ```lean
 theorem isSubharmonic_of_subharmonicOn {u : ℂ → ℝ} (hu : TauCeti.SubharmonicOn u univ) :
     IsSubharmonic u
 ```
 is **proved** in `scratch/rv1_b.lean` (about 15 lines, no `sorry`). Add it to `Subharmonic.lean`. For the modification `u`: on `D` it is harmonic; off `D`, `u = Q̂` and `u ≥ Q̂` everywhere, so the small balls are fine there too.

**N1. NOTEBOOK entry 6, first claim, and the docstring of `Defs.lean`: the alleged error is not in the paper.** Page 1830 says "When `ρn` **is not an integer**, we interpret `H̃_{ρn}` as the space `H_k` where `k` is the largest integer satisfying `k < ρn`". For `ρ = 1` the convention does not apply, and `𝐊_{ρn} = 𝐊ₙ`. The second claim is right: in Section 6 the weights do not add up (`⌊n(1-2ε)⌋ + 2⌊nε⌋` is in general not `n`). *Fix.* Proposed text for the entry: "**p. 1830.** For `ρn ∉ ℤ` the paper uses the weight `e^{-kQ/2}`, `k = ⌊ρn⌋`, and degree `≤ k-1`. Then the products in Section 6 are not exactly in the spaces named there (`⌊n(1-2ε)⌋ + 2⌊nε⌋ ≠ n` in general). Here: degree `< ρn` and weight `e^{-ρnQ/2}`, which is the same space for `ρn ∈ ℤ`." Correct the docstring of `Defs.lean` in the same way. Say also that for `ρn ∉ ℤ` the space has dimension `k+1` instead of `k`. So `IsInterpolating` is implied by the paper's notion (for `Z ⊆ S`: multiply by `e^{-(ρn-k)Q/2}`), but `IsMFamily`, `IsInnerMFamily` are not the paper's notions verbatim. Theorems 1.3 and 1.5 are not affected.

## Minors

**D1. `IsAdmissible.smooth`: `closure (droplet Q) ⊆ Λ` can be `droplet Q ⊆ Λ`**, which is the paper's hypothesis verbatim. It is equivalent: let `w` be the usc regularization of `Q̂` (locally bounded above; subharmonic by the reverse Fatou lemma). `w - Q` attains its maximum `m` at some `z₁`, and `w - m ∈ SH_Q` touches `Q` there, so `z₁ ∈ S ⊆ Λ`. As `Q` is continuous at `z₁` and `Q̂ ≤ Q`, `w(z₁) ≤ Q(z₁)`, so `m ≤ 0`, `w ∈ SH_Q`, `w = Q̂`. With E1 one gets that `S` is compact. Either weaken the hypothesis (then use this proof in E1, since the mollifier proof uses the compactness of `closure S`), or keep it and note the equivalence in the docstring.

**D2. `IsAdmissible` is satisfiable and not too strong.** `isAdmissible_ginibre` is true. `exists_ne_top` is needed (for `Q ≡ +∞`, `sSup` gives `Q̂ = 0`, the droplet is empty, and `smooth` holds with `Λ = ∅`). Positive capacity of `{Q < ∞}` follows: `Q` attains its minimum at a point of `S`, and `Λ` is a nonempty open set where `Q` is finite. So the junk value of `sSup` never occurs under `IsAdmissible`. Worth one sentence in the docstring.

**P1. `mul_mem_weightedPoly`: `hs`, `ht` are not needed.** If `s ≤ 0` or `t ≤ 0` the space is `{0}`. Checked in `scratch/rv1_a.lean`. *Fix.* Delete both hypotheses.

**P2. The touching lemma is missing in `Droplet.lean`.** A3 asks for it, and B2 and E use it, so it must be a public statement. *Fix.*
 ```lean
 theorem exists_mem_droplet_forall_sub_le (hQ : IsAdmissible Q) {u : ℂ → ℝ} (hu : IsSubharmonic u)
     (hg : ∃ C : ℝ, ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) : ∃ z₁ ∈ droplet Q, ∀ z,
       (u z : WithTop ℝ) ≤ Q z + ((u z₁ - finitePart Q z₁ : ℝ) : WithTop ℝ)
 theorem le_equilibriumPotential_of_le_on_droplet (hQ : IsAdmissible Q) {u : ℂ → ℝ}
     (hu : IsSubharmonic u) (hg : ∃ C : ℝ, ∀ z, u z ≤ Real.posLog (‖z‖ ^ 2) + C) {c : ℝ}
     (h : ∀ z ∈ droplet Q, u z ≤ finitePart Q z + c) (z : ℂ) : u z ≤ equilibriumPotential Q z + c
 ```

**S1. `Subharmonic.lean` / A2: reuse and missing lemmas.** `isSubharmonic_of_ddbar_nonneg` follows in three lines from the bridge of E3 and `ContDiffOn.subharmonicOn_of_laplacian_nonneg` (checked in `scratch/rv1_b.lean`); no Green's formula. Missing, and used in A2, A3 and E: translates `u(· + h)` are subharmonic (E step 3), and the mollified function `u*k_r` is subharmonic, continuous and `≥ u`. State both.

**L1. A4, `lemma2_1`: the comment on the paper is inaccurate.** The paper's curve avoids the points of `Zₙ`, not the zeros of `f` (p. 1835), and `f` can have other zeros, where `|f|` is not differentiable and Lemma 3.1 does not apply. The first-zero argument of A4 repairs this. Correct the parenthesis and add the point to the NOTEBOOK.

**E4. Step 3**: "mollifying gives bounded second derivatives" needs its two lines. For `f = Q̂*k_s`: `∂²_h f ≤ C` for all unit `h`, and `Δf ≥ 0` gives `∂²_h f = Δf - ∂²_{h⊥} f ≥ -C`. So the gradients are Lipschitz with one constant, and `f → Q̂` locally uniformly gives `Q̂ ∈ C^{1,1}` with globally Lipschitz gradient (`C` and the range of `|h|` do not depend on `z`).

**E5. Step 5**: the sentence in parentheses is garbled and one step is missing. Write: `Q - Q̂ ≥ 0` vanishes on `S`, so its gradient `G` vanishes on `S`. `G` is Lipschitz near `S`, so differentiable a.e. (Rademacher). At a density point of `S` where `G` is differentiable, `DG = 0`. So `ddbar Q̂ = ΔQ` a.e. on `S`, and `= 0` off `S` by step 4. Integration by parts: `integral_lineDeriv_mul_eq` in `Mathlib/Analysis/Calculus/Rademacher.lean`.

**E6. Step 6**: the derivative of the circle average of a `C^{1,1}` function is one more lemma. It can be avoided with step 5: let `g ∈ C²(ℝ)`, `g = 1` on `(-∞,1]`, `g = 0` on `[2,∞)`, `L = log R²`, `χ_R(z) = g(log⁺|z|²/L)`. Write `Q̂ = log⁺|z|² + b`, `b` bounded. Then `∫|ddbar χ_R| dA = O(1/L)` and `∫ log⁺|z|² ddbar χ_R dA = ∫₀^∞ x g''(x) dx = 1`. So `σ(ℂ) = lim ∫χ_R dσ = 1`.

**E7. Step 7** is right. For the implementer: `c` is the lower bound `c₀` of `ΔQ` near `S`; `v = Q - Q̂ - c₀|z-z₂|²` is subharmonic on `D(z₂,r/2)∖S` by step 4, `v(z₂) > 0`, `v ≤ 0` on `S`; so the maximum is on `|z-z₂| = r/2`. The disc of radius `c'r` comes from `Q - Q̂ ≤ C dist(·,S)²`. `S` must be closed.

**N2. NOTEBOOK entry 12**: the paper also defines `SH_Q` with `u : ℂ → ℝ` (p. 1826). What differs is only that the proof of Lemma 2.8 uses `n⁻¹ log|p|²`, which is `-∞` at the zeros of `p`. Reword.

## Checked and correct

* **Defs.** `areaMeasure`, `lap`, `vandermonde`, `IsFekete` (positive maximum, so `n` distinct points; `n = 0` gives `∅`), `densityQuotient` (open disc, `ΔQ > 0` at points of `S`), nested `liminf`/`limsup` in `ℝ≥0∞`, `logScale`. In `innerDroplet`, `infDist z Sᶜ` is the paper's `dist(z,∂S)` for `z ∈ S`; `Sᶜ ≠ ∅`. `IsInterpolating` with one constant for each `n` separately is equivalent to the version of the paper with sequences. `IsMFamily` uses the same `s` for the separation and for `S⁺`, as in Definition 2.2. `kernel` and `concentrationEigenvalue` do not depend on the choices.
* **Space.** All 18 statements, also for `Ω` not measurable, `γ < 0`, `δ ≤ 0`, `H = 0`.
* **Subharmonic.** Bernstein–Walsh and its proof (choice of the farthest maximum point); `Real.log 0` in `isSubharmonic_log_max` is harmless because of the truncation.
* **Droplet.** The order of the argument in A3 (first `S ≠ ∅`, then finite suprema) is right and necessary. `lemma2_8` (`M ≥ 0` because `S ≠ ∅`), `exists_lagrange`, `theorem1_1_subset`.
* **Local.** `0 ≤ K` in Lemma 2.9 is needed and the counterexample is right; constants and radii in Lemma 3.1; the uniformity in `t ≥ t₀`; `lemma2_10_i`.
* **Equilibrium.** Constants: `ddbar` and `dA` agree with (1.1) (`log⁺|z|²` has mass 1). Step 8: `∑_a w_a(y) = K_n(y,y)` is Lagrange's formula for `K_n(·,y)`; both cases of the coupling estimate are right (for `a ∉ supp f` use `y` as base point); `exists_integral_gapWeight_le` with parameter `n/2` needs `n ≥ 2`. Step 9.
* **NOTEBOOK 7** is right: the hypothesis of Lemma 2.8 is only on `S`. **Entry 5**: `max 3 log²n/√n = 6.496` at `n = 55`.

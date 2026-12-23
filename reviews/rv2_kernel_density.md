# Referee report rv2: kernel estimates and densities

Scope: `Projection`, `Damping`, `Asymptotics`, `Trace`, `Landau`, `Density`, `FeketeBulk`; `blueprint/B_kernel.md`, `blueprint/C_density.md`; `NOTEBOOK.md` 1, 2, 5, 8, 9, 10, 13–16 (and the sentence on (6.10) in 11).
Statements of `Droplet.lean`, `Local.lean`, `Space.lean`, `Subharmonic.lean` were assumed. `scratch/PLAN.md` was not opened.

## Verdicts

| Module | Verdict |
|---|---|
| Projection | accept (minor remarks on the text) |
| Damping | accept (minor remarks on the text) |
| Asymptotics | accept (minor remarks on the text) |
| Trace | accept |
| Landau | accept |
| Density | accept after finding 1 (unused hypothesis; the statement is true) |
| FeketeBulk | accept (one superfluous hypothesis, finding 3) |
| NOTEBOOK (my entries) | correct, except the sentence on (6.10) in entry 11 (finding 2); entry 10 is incomplete (finding 4) |

No blocker. I found no false statement. Two majors: findings 1 and 2.

## Major

1. **`upperDensity_le_of_trace`** (Density.lean), major: unused hypothesis. `hZ : IsUniformlySeparated Z` is not used by the proof in C2. `hcount` at the radius `R + s` reads `#(Zₙ ∩ D(ζₙ; R/√n)) ≤ eigenCount(D(ζₙ;(R+s)/√n)) δ`; then `card_eigenvalue_le` and `htr` at `R + s`. No shell estimate occurs (unlike `le_lowerDensity_of_trace`, where `hZ` is needed). The implementer's guide tells him to stop on an unused hypothesis.
   *Fix:* delete `(hZ : IsUniformlySeparated Z)` from this theorem. `hQ`, `ht`, `hζ` are used (`ΔQ` bounded above and below on `S`; `t n > 0` for `isL2Space_weightedPoly`).

2. **NOTEBOOK entry 11, "(6.10) has `Q` for `ΔQ`"**, major: false claim of an error. On p. 1846 of the PDF (viewed at 300 dpi) formula (6.10) has `e^{-nεΔQ(z)|z-z_j|²}`, and the next line says "because `ΔQ` is bounded below by a positive constant". The `Δ` is lost in `scratch/paper.txt`, everywhere (e.g. also in the definition of `K#` and in (A.2)).
   *Fix:* delete the sentence. Any other claimed "missing Δ" or "missing hat" must be checked on the PDF, not on the text.

## Minor: statements

3. **`setIntegral_norm_sq_sum_le`** (FeketeBulk.lean): `hA : 0 ≤ A` is superfluous. If `Z ≠ ∅` it follows from `h1`; if `Z = ∅` both sides are `0`. `hB` is needed (`U = ∅`). *Fix:* drop `hA`.

## Minor: notebook and documents

4. **NOTEBOOK 10, B3 (misprints of the Appendix)**. The entry is right (missing `ρ` twice in the exponent of `K#`, p. 1848; `z`, `w` mixed on pp. 1860–1861), but the misprint of the conjugation is more than `ψ(z,ζ̄)`. (A.2) and `P#f(z) = ⟨f,k_z#⟩` require `k_z#(ζ) = nΔQ(z)e^{nψ(z,ζ)}`, holomorphic in `ζ`, with no bar at all. Then the last formula of p. 1861 must be `K#(z,w) = conj(k_z#(w)) e^{-n(Q(z)+Q(w))/2}`, and on p. 1848 the exponent is `nρ conj ψ(z,w)`. *Fix:* say this in entry 10. The Lean `approxKernel` and `k(ζ) = χ(ζ) conj K#(z,ζ)` in B3 are right.
5. **Interface with Local.lean, `exists_local_bounds`**. Two proofs need bounds of derivatives that it does not state: B2 uses `|∂Q(w) - ∂Q(z) - ∂²Q(z)(w-z)| ≤ C|w-z|` (for `∂̄g`); `lemma8_1` uses `∂Q(w) = ∂Q(z) + ∂²Q(z)(w-z) + ΔQ(z) conj(w-z) + O(|w-z|²)` and `|∂²Q(w) - ∂²Q(z)| ≤ C|w-z|`. They follow again from `ContDiffOn ℝ 3` and compactness, but this should be done once. *Fix:* add to the last conjunct, with `q = cplx (finitePart Q)`:
   `‖dz q w - dz q z - dz (dz q) z * (w - z) - lap Q z * conj (w - z)‖ ≤ K * dist w z ^ 2 ∧ ‖dz (dz q) w - dz (dz q) z‖ ≤ K * dist w z`.
6. **Interface with Droplet.lean**. The touching argument (`exists_mem_droplet_forall_sub_le` in A3) is used in `Damping`, but it is not among the statements of `Droplet.lean`. *Fix:* add it there as a public theorem.
7. **B1, `exists_weight`**. `G` is only submean for radii `≤ r₁`, so `exists_continuous_minorant` does not apply to it. *Fix:* state the mollification step of A2 (iii) for a continuous `G ≤ log⁺|z|² + C` with the submean property for radii `≤ r₁`: `G ≤ G * k_s`, `ddbar (G * k_s) ≥ 0`, and `G * k_s ≤ Q + a/t + 1/t` for small `s`.
8. **B2, `exists_setIntegral_norm_corrKernel_sq_le`**. Taylor's formula is used on `D(z,1/√t)`, so `1/√t ≤ r₀` is needed; `t ≥ 1` does not give it. *Fix:* add "`A' ≥ diam(S)/r₀`, so `1/√t ≤ r/A' ≤ r₀`".
9. **B2, `lemma2_10_ii` (b)**. (i) The sentence that defines `χ` is garbled. *Fix:* `χ(ζ) = Θ₁(|ζ-z|²/d²)`, `Θ₁` smooth, nondecreasing, `Θ₁(x) = x` near `0`, `Θ₁ = 1` for `x ≥ (3/8)²`; then `|ddbar χ| ≤ C/d²` and `c₁χ ≤ min(|·-z|/d,1)` for a small absolute `c₁ > 0`. (ii) The choice of `ε` is missing: `ε ≤ 1` so small (depending on `t`, `p`) that `W ≤ Q + ηC/t` also where the maximum is `ε`; possible since `Q` is bounded below.
10. **B3**. Say that `tδ³ ≤ 1` and `tδ² ≥ A` give `δ ≤ 1/A`, so that `D(z,2δ)` is in the range of Taylor's formula; that is what the hypothesis `tδ³ ≤ 1` is for besides `|ε| ≤ C`. In `exists_asymptotics` add `B ≥ 2R` (so that `w₂ ∈ D̄(w₁,δ)`) and `B² ≥ A`.
11. **C1**. `lemma4_3_strong`: replace `M` by `max M 0` first; for `M < 0` the radius `(M'-M-R)/√n` can exceed `d(ζ)`. `lemma4_3`, `lemma4_3_strong`: say `γ > 0` (the proofs divide by `γ`).

## What was checked

**`exists_projection_estimate`, `exists_weight`.** The constants `A, c, C, κ` depend only on `Q`; only the growth constant `C'` depends on `t, z₀, δ, w`, and it is used only to show that `h` is a polynomial. Gluing with `a = 8.1`, `b = 10`: `V - Q ≥ 0` for `|z-z₀| ≤ 0.9δ`, `V - Q ≤ (8.1 - 9.8)/t < -1/t` for `|z-z₀| ≥ 0.99δ`. All six properties of `φ` hold, also at `t = 1`, and uniformly in `w`: `Q̂(w) ≤ log⁺|w|² + C`. The orthogonality step, the degree count (`⌈t⌉₊`, real `t`) and the absorption (`κ` chosen after `c`, `C`) are right.
Library theorem `exists_differentiableOn_setLIntegral_sub_le` (toolkit v0.3.0): apply it with `Ω = univ`, weight `φ+ψ`, `Λ = ddbar (φ+ψ)`. Then `Λ` is continuous and positive everywhere, `G = v e^ψ` is `C¹`, and the integral is finite because `∂̄G` has compact support. I elaborated this application (`Ω = univ`, `Λ = ddbar Φ`) in a scratch file with `scripts/lbuild --file`; it is accepted. `Dbar/Hormander.lean` has the same normalization (`ddbar = Δ/4`, constant 1).

**`lemma2_10_ii`.** On `S`: from the `L²` damping and Lemma 2.9. Off `S`: `m = d(z)`; `ddbar` of the bracket is `≥ ηc - CD/d²` on the small disc and `> 0` off it; `η = C''/(√t d) ≤ ½`; the loss in the exponent is `4Cη ≤ C`. The weight is chosen for the given `w`, but its constants do not depend on `w`, so the final constant is uniform. The factor `gapWeight Q (t/2) w` is the one of the paper.

**Lemma 7.4.** The three steps are right with base point `z` throughout. `⟨f,k⟩ = ∫ χ f K#(z,·)` has the holomorphic factor `e^{-tH_z}`; step 2 is `conj (Pk)(w) = ⟨K(·,w),k⟩`; in step 3 `k e^{tQ/2}` is holomorphic where `χ = 1`, and the general form of Lemma 2.9 (`norm_sq_mul_exp_le_setIntegral`) must be used, since `u` is not a weighted polynomial. The supports fit (`1.4 < ¾·1.9`, `1.9δ < 2δ ≤ d(z)`). The constants do not depend on `z`, `δ`, `t`. Numerical test with `Q = |z|² + 0.4 Re z²`, `t = 30`, four points of the bulk: `max |K - K#|/t = 4·10⁻⁵`; so the conjugations in `approxKernel` are right.

**Traces.** `C` in `lemma7_1` depends on `R` (needed as argued: the term `|ΔQ(w)-ΔQ(z)|` contributes `R³/√n`). In 7.2, 7.3 and `exists_trace_estimates` `C` does not depend on `R`, only the threshold for `n` (or `M`) does. This is the order that Section 5 needs.

**Landau.** `lemma4_1` with `hmass` is true and its proof is complete; `γ`, `s` and the threshold do not depend on `R`, `z`. `lemma4_2`: `C` does not depend on `R`, as in the paper (`n₀ = n₀(R)`). `lemma4_3_strong`: quantifiers `∃ s γ, ∀ R, ∃ M'` are right; `f = P(1_Ω h)`, `‖h‖ ≤ ‖f‖/γ`, and the damping with `r = (M'-M-R)/√n ≤ d(ζ)`. `lemma4_4`: `F ⊆ W = (ker)^⊥` has the dimension claimed, and `δ` depends only on `Q, ρ`, the constant of interpolation and `s`; it holds for all `n ≥ 1`, all `z ∈ ℂ`, all real `R`.

**Densities, Theorem 1.3, strong forms.** True and completely proved by the text. In the strong form the family `F ∩ S^M` has the same quotients as `F` for large `n`, because `√n d(ζₙ) → ∞`; `K(z,z) ≥ cn` on `S^M`; `∑_a |K(a,z)|² ≤ Cn K(z,z) ≤ C'n²`, for every `z ∈ ℂ`, replaces the exponential damping. Junk values are harmless: `ΔQ(ζₙ) ≥ c₀` on `S`, the counts are finite, `infDist` to `Sᶜ ≠ ∅` is the distance to `∂S` for points of `S`.

**Claims about the paper, checked on the PDF.**
- 1: real. P. 1837 writes `∫_{Aₙ} = ∫_{S⁺} - ∫_{S⁺∖Aₙ}`; it needs `Aₙ(z) ⊂ S⁺`, and the lemma is stated for all `z ∈ S`.
- 2: real. P. 1839 has the constant `C Nₙ⁻`, `Nₙ⁻ ≈ R²`; p. 1841 says `δ = δ(R,s)`, and p. 1842 absorbs `(1/δ)·O(1/R)` in `O(1/R)`.
- 5: real. `max 3δₙ = 6.496` at `n = 55`; for the Ginibre potential `dₙ ≤ 1`, so the hypothesis "for all `n`" is never satisfied there. (Worth saying in the entry.)
- 8: real. The integral tends to the area `∫_S dA`, which is `1` for the Ginibre potential but not in general.
- 9: real. P. 1850 scales by `√(nρ)` only; the limit (8.1) is then wrong if `ΔQ(zₙ)` does not tend to `1`. It does no harm in the paper, which applies the lemma to the Ginibre potential. Class `C³` is enough.
- 10: real. P. 1859 takes `1+O(nδₙ³)` out of the integral of `χ_z F_n e^{…}`, `F_n` complex; the estimate (A.3) is still true, with the proof in B3.
- 13, 15, 16: right.
- 14: right. The conjecture (p. 1828–1829) assumes `Q` real-analytic, `∂S` without singularities and `L = lim √n dₙ = +∞`; `theorem1_3_strong` contains its part (i).

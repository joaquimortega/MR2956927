# C. Densities

## C1 `Landau.lean`
`Ω = D(z;R/√n)`, `N⁺ = #(Zₙ ∩ D(z;(R+s)/√n))`, `t = nρ`. Common step: if `eigenCount γ > N⁺`, some `f ≠ 0` in the span of `N⁺+1` eigenfunctions with `λ ≥ γ` vanishes on `Zₙ ∩ D(z;(R+s)/√n)`, and `∫_Ω|f|² = ∑λⱼ|cⱼ|² ≥ γ‖f‖²`. For small `s` ((2.2) with `r = s/√n`; the discs around the other points do not meet `Ω`): `(1/n)∑|f(z_j)|² ≤ C₁∫_{Ωᶜ}|f|² ≤ C₁(1-γ)‖f‖²`.
* `exists_ncard_shell_le`: disjoint discs of radius `σ/(2√n)` in the shell `D((R+s+σ)/√n)∖D((R-σ)₊/√n)`, of area `≤ CR/n` for `R ≥ 1`.
* `lemma4_1`: `‖f‖² ≤ C₀∫_S|f|² ≤ C₀C(1/n)∑|f(z_j)|² ≤ C₀CC₁(1-γ)‖f‖²`; choose `γ` with `C₀CC₁(1-γ) < 1`. **Gap in the paper**: it writes `∫_{Aₙ} = ∫_{S⁺} - ∫_{S⁺∖Aₙ}`, but `Aₙ(z) ⊄ S⁺` for `z` near `∂S`, the case that Lemma 2.6 needs. `hmass` repairs it (D1).
* `lemma4_2`: `λφ(w) = ∫_Ω φ(ζ)K(w,ζ)dA(ζ)`; for `w ∉ Sₙ`, `ζ ∈ Ω`: `|ζ-w| ≥ δₙ/2`, `d(ζ) ≥ δₙ`, so `|K(ζ,w)| ≤ Cne^{-c log²n}gap(w)`; multiply by `conj φ(w)`, integrate over `Sₙᶜ`, Cauchy–Schwarz, `∫gap ≤ C`. (The paper says `∫e^{-n(Q-Q̂)} = 1+o(1)`; only boundedness is true in general and needed.)
* `lemma4_3`: by 4.2 and Cauchy–Schwarz `∫_{Sₙᶜ}|f|² ≤ (N⁺+1)(C/γ)n^{-K}‖f‖²`, `N⁺ ≤ C(R)`, `γ > 0`; `∫_{Sₙ}|f|² ≤ CC₁(1-γ)‖f‖²`. Choose `CC₁(1-γ) ≤ ½`.
* `lemma4_3_strong` (first replace `M` by `max M 0`; `γ > 0`): `f = P(1_Ω h)`, `h = ∑(cⱼ/λⱼ)φⱼ`, `‖h‖ ≤ ‖f‖/γ`. For `A = {w : w ∉ S or √n d(w) < M}`: `∫_A|f|² ≤ (‖f‖²/γ²)∫_Ω∫_A|K(ζ,w)|²dA(w)dA(ζ) ≤ γ^{-2}(R²/n)Cte^{-c(M'-M-R)}‖f‖²` by the `L²` damping with `r = (M'-M-R)/√n` (`d` is 1-Lipschitz and `0` off `S`). Then as before, with `M' = M'(R)` large.
* `lemma4_4`: let `W ⊆ H̃ₜ` be the orthogonal complement of the functions that vanish on `Zₙ`. The interpolating `f` of given values, projected on `W`, still interpolates, and has smaller norm: for `f ∈ W`, `‖f‖² ≤ (C/n)∑_{Zₙ}|f|²`. Let `F ⊆ W` consist of the `f` that vanish on `Zₙ∖D(z;(R-s)/√n)`; `dim F = #(Zₙ ∩ D(z;(R-s)/√n))`. For `f ∈ F`, by (2.2), `‖f‖² ≤ C'∫_Ω|f|²`; `finrank_le_card_eigenvalue`, `δ = 1/C'`. **Gap in the paper**: its constant is about `R²` (triangle inequality over the points of the disc), and then `(1/δ)(tr - tr²)/R²` does not tend to `0` in Section 5.2.

## C2 `Density.lean`
* `lowerDensity_le_upperDensity`: `liminf ≤ limsup` twice. `le_lowerDensity`, `upperDensity_le`: divide by `R²ΔQ(ζₙ) ≥ c₀R²`; `E R/(c₀R²) → 0`.
* `le_lowerDensity_of_trace`: `eigenCount γ ≥ tr - (tr - tr²)/(1-γ)` (`le_card_eigenvalue`), then `exists_ncard_shell_le`. `upperDensity_le_of_trace`: replace `R` by `R+s`; `card_eigenvalue_le`. `δ`, `γ` do not depend on `R`.
* `lemma2_4_i`, `_ii`: Lemmas 7.1, 7.3 with 4.3, resp. 4.4. The hypothesis that `(ζₙ)` converges is not needed. The strong forms use `exists_trace_estimates` and `lemma4_3_strong`.

## C3 `FeketeBulk.lean` (`ε > 0`, `K = K_{nε}`)
* `setIntegral_norm_sq_sum_le`: the paper quotes Riesz–Thorin; this case (`p = 2`) is `|∑c_aL_a|² ≤ (∑|c_a|²|L_a|)(∑|L_a|)`.
* `lemma6_2`: `∫|K(·,a)|² = K(a,a)` and `K(a,a) ≥ cn` (7.2). `lemma6_3`: `|K(a,z)|/K(a,a) ≤ Ce^{-c√(nε)min(|z-a|,δₙ)}` by Lemma 2.10 at `a ∈ Sₙ`; the sum over `|z-a| ≥ δₙ` is `≤ Cn·e^{-c log²n}`, the rest by comparison with an integral over disjoint discs.
* `lemma2_5_interpolating`: `ε = (ρ-1)/2`, `L_a = (K(·,a)/K(a,a))²ℓ_a ∈ H̃_{n(1+2ε)}`, `|ℓ_a| ≤ 1`: Lemmas 6.2, 6.3 and the interpolation of operators, for `n ≥ n₀`. For the finitely many `1 ≤ n < n₀`: `f = ∑c_aℓ_a e^{-n(ρ-1)(Q-Q(a))/2}`, any constant.
* `lemma6_5`: base point `z ∈ Sₙ`: `|K(z,a)/K(z,z)| ≤ Ce^{-c√(nε)min(|z-a|,δₙ)}` for all `a ∈ S` (6.11); the integral over `z` is `≤ C/n + Ce^{-c log²n}`. (The case distinction of the paper is not needed.) `lemma6_6` as 6.3.
* `lemma2_5_innerMFamily`: `ε = (1-ρ)/2`; `g_z(ζ) = f(ζ)(K(ζ,z)/K(z,z))² ∈ H̃ₙ`, Lagrange interpolation at `ζ = z`: `f(z) = ∑f(a)L̃_a(z)`, then 6.5, 6.6.
* `theorem1_3`: `D⁻ ≥ ρ` for `ρ < 1`. For `ρ > 1`: `D(ζₙ;R/√n) ⊆ Sₙ` for large `n`, so `F` and `F'` have the same quotients. "For all `n`" is changed into "for all large `n`": `3δₙ > 6` for `n = 55`.
* `theorem1_3_strong`: `Sₙ` is replaced by `S^M = {z ∈ S : √n d(z) ≥ M}`, `M` fixed and large, so that `K(z,z) ≥ cn` there (`exists_le_norm_corrKernel_self`). The analogues of 6.3 and 6.6 are easier: `∑_a|K(a,z)|² ≤ Cn∫|K(·,z)|² ≤ Cn²` by (2.2); 6.2 and 6.5 from `∫|K(·,a)|² = K(a,a)`. Then `lemma2_4_i_strong`, `lemma2_4_ii_strong`.

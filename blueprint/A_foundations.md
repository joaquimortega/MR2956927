# A. Foundations

## A1 `Space.lean`
`ip μ f g = ∫ f conj g`. As in `FeketeManifolds/Abstract/{Kernel,Landau}.lean` of the sibling project MR3459956 (vendor with attribution: file and commit); continuity on a compact space is replaced by `MemLp f 2 μ`, positivity of the norm by `eq_zero`.
* `exists_isONB`: `InnerProductSpace.Core` on `H` with `inner s t = ip μ t s`, then `stdOrthonormalBasis`.
* `kernel_eq_sum`: two orthonormal bases differ by a unitary matrix. `kernel_mem`, `conj_kernel`, `reproducing`, `integral_norm_kernel_sq`: expand in the basis.
* `norm_sq_le`: Cauchy–Schwarz in coordinates. `norm_kernel_self_le`: use `f = K(·,x)`: `K(x,x)² ≤ C K(x,x)`. `norm_kernel_sq_le`: Cauchy–Schwarz for `∑ bⱼ(x) conj bⱼ(y)`.
* `proj_mem`, `ip_sub_proj`: `P u = ∑ ip u bⱼ • bⱼ`.
* `exists_eigenbasis`: the matrix `(∫_Ω bᵢ conj bⱼ)` is Hermitian; spectral theorem, eigenvalues in decreasing order. `λᵢ = ∫_Ω |φᵢ|² ∈ [0,1]`. `Ω` need not be measurable: `μ.restrict Ω ≤ μ` is enough.
* `eigenfunction_eq`: `∫_Ω φᵢ(y) K(x,y) dy = ∑ⱼ φⱼ(x) ∫_Ω φᵢ conj φⱼ`.
* Traces: insert the eigenbasis in `K(x,x)` and in `|K(x,y)|²`.
* `le_card_eigenvalue`: sum over `i` of `λ - λ(1-λ)/(1-γ) ≤ 1_{λ>γ}`: for `λ ≤ γ` the factor `(1-λ)/(1-γ) ≥ 1`. `card_eigenvalue_le`: `1_{λ≥δ} ≤ λ + λ(1-λ)/δ`: for `λ ≥ δ`, `1-λ ≤ λ(1-λ)/δ`.
* `finrank_le_card_eigenvalue`: let `m = #{λ ≥ δ}`. If `dim F > m`, some `0 ≠ f ∈ F` is orthogonal to the first `m` eigenfunctions, so `∫_Ω|f|² = ∑_{i≥m} λᵢ|cᵢ|² < δ‖f‖²`.

## A2 `Subharmonic.lean`
* `isSubharmonic_const`, `max`, `combination`: from the definition (circle integrability of a maximum and of linear combinations).
* `isSubharmonic_of_ddbar_nonneg`: Green's formula: the derivative in `r` of the circle average is `(2πr)⁻¹ ∫_{D(z,r)} Laplacian ≥ 0`. A private version is in `AnalysisToolkit/CirclePolynomials/RieszRealPart.lean` (`le_circleAverage_of_laplacian_nonneg`); see also `isSubharmonicWeight_of_contDiffOn` and `IsSubharmonicWeight.le_integral_radialKernel_mul`.
* `isSubharmonic_log_max`: constant if `p = 0` or `|p(z)|² ≤ ε` (the value is then the minimum). Otherwise `log|p(z)|² ≤` circle average of `log|p|²` (`AnalyticOnNhd.circleAverage_log_norm`) `≤` average of `log max(|p|²,ε)`. In Lean `log 0 = 0` can exceed `log ε`, but `p` has finitely many zeros, so the inequality holds a.e. on the circle.
* `le_add_log` (Bernstein–Walsh): for `η > 0` let `w = u - M - (1+η) log(|z-a|²/r²)` on `|z-a| ≥ r`. It is usc, `≤ 0` on the circle, and tends to `-∞`. If `max w > 0`, the set where it is attained is compact and does not meet the circle. Take in it a point `z₁` with `|z₁-a|` maximal. On a small circle around `z₁`, `w ≤ max w`, with strict inequality on the open arc that is farther from `a`. The logarithm is harmonic there, so the average of `w` is `< w(z₁)`, against the submean property. Let `η → 0`.
* `exists_continuous_minorant`: `v = u * k_r - ε`, `k_r` the radial mollifier (`mollifierKernel`).
  (i) `u` is locally integrable: the integrals of `u⁻` over circles are `≤ ∫u⁺ - 2πu(z)`; polar coordinates. (ii) `u ≤ u * k_r` by polar coordinates; `u * k_r` is continuous, and it has the submean property by Fubini. (iii) `u * k_r ≤ Q + ε` for small `r`: for `|z| ≥ R₀`, `u ≤ log⁺(|z|+1)² + C ≤ Q(z)` on `D(z,1)`. For `|z| ≤ R₀`: `u` is usc, `Q` is lsc and `u ≤ Q`, so every `z` has a neighbourhood `N` and a radius `r_z` with `u(z'+h) < Q(z') + ε` for `z' ∈ N`, `|h| < r_z`; use compactness. (iv) `log⁺(|z|+1)² ≤ log⁺|z|² + log 4`.

## A3 `Droplet.lean`
* `expWeight_mul`, `mul_mem_weightedPoly`: `deg p ≤ ⌈s⌉-1 < s`, `deg q < t`, so `deg pq < s+t`, i.e. `deg pq < ⌈s+t⌉₊`.
* `subharmonicMinorants_nonempty`: `Q` is bounded below (lsc and growth): constants.
* `droplet_nonempty`, `exists_equilibriumPotential_le`. **Order matters**: a priori `{u(z)}` could be unbounded and `sSup = 0`. (1) `Q` attains its minimum `m` at some `z₁`, `Q z₁ ≠ ⊤`; the constant `m` is in `SH_Q` and all members are `≤ m` at `z₁`. So `Q̂(z₁) = Q(z₁)` and `z₁ ∈ S`. (2) `S ≠ ∅`, so `Λ ∋ z₁` contains a closed disc on which `Q` is finite and continuous, `≤ M`. By `le_add_log`, all `u ∈ SH_Q` are `≤ M + log(|z-z₁|²/r²)` off the disc and `≤ M` in it. So the suprema are finite.
* `le_equilibriumPotential`, `equilibriumPotential_le`, `mem_droplet_of_eq`: now immediate.
* `isBounded_droplet`: `Q ≥ 2 log|z|²` for large `|z|`, against `Q̂ ≤ log⁺|z|² + C`.
* `lowerSemicontinuous_equilibriumPotential`: by `exists_continuous_minorant`, `Q̂` is the supremum of the continuous members.
* `exists_minorant_near`: for `z ∈ K`, `Q(z) = Q̂(z)`, so there is a continuous `v_z ∈ SH_Q` with `v_z(z) > Q(z) - ε/2`, hence `v_z > Q - ε` near `z`, as `Q` is continuous near `S`. Finite cover, and one more member for `w`; take the maximum.
* `isL2Space_weightedPoly`: `|p|² e^{-tQ} ≤ C(1+|z|)^{-4}` by the growth of `Q`; `Q` is Borel. If `p e^{-tQ/2} = 0` a.e., then `p = 0` a.e. on the open set `Λ ≠ ∅`, so `p = 0`.
* **Touching argument** (used in `lemma2_8`, Theorem 1.1 (1), damping, C^{1,1}): if `u` is subharmonic, `u ≤ log⁺|z|² + C`, then `u - Q` attains its maximum `m` at some `z₁`; `u - m ∈ SH_Q` touches `Q` at `z₁`, so `z₁ ∈ S`. Hence `sup_ℂ (u - Q) = sup_S (u - Q)`. *State it as a lemma `exists_mem_droplet_forall_sub_le`.*
* `lemma2_8`: `M ≥ 0` since `S ≠ ∅`; it is enough to prove it for every `M' > M`. Let `u = t⁻¹ log max(|p|²,ε) - t⁻¹ log M'²`, with `ε` so small that `t⁻¹ log(ε/M'²) ≤ min Q`. Growth: `deg p ≤ t`. By hypothesis `u ≤ Q` on `S`, so `u ≤ Q` on `ℂ` by the touching argument, `u ∈ SH_Q`, and `u ≤ Q̂`. (The proof in the paper says that `u` is a minorant of `Q`, but the hypothesis is only on `S`.)
* `exists_integral_gapWeight_le`: `Q̂ ≤ Q`, so `gap_t ≤ gap_1` for `t ≥ 1`, and `gap_1 ≤ C(1+|z|)^{-4}`.
* `exists_isFekete`: `Vₙ ≤ ∏ (1+|zᵢ|)^{2n} e^{-nQ(zᵢ)}` is usc and tends to `0` at infinity; `n = 0`: empty product. `card_fekete`: the maximum is `> 0`, since `Q` is finite on an open set.
* `exists_lagrange`: `ℓ_a(z) = ∏_{b≠a} (z-b)/(a-b) · e^{-n(Q(z)-Q(a))/2}`. If `a` is replaced by `z`, `Vₙ` is multiplied by `|ℓ_a(z)|²`; so `|ℓ_a| ≤ 1` on `ℂ`; then `lemma2_8` with `t = n`.
* `theorem1_1_subset`: the truncation of `n⁻¹ log |p_a|²` plus a constant touches `Q` at `a`, because `|ℓ_a| ≤ 1 = |ℓ_a(a)|`.

## A4 `Local.lean`
* `norm_sq_mul_exp_le_setIntegral`: `F = |u|² e^{t(K|w-z|² - q)}` is the square of the modulus of a holomorphic function times `e^g`, `ddbar g ≥ 0`. It is `C²` and `ddbar F = e^g(|u' + u∂g|² + |u|² ddbar g) ≥ 0`, so `F(z) ≤ r⁻²∫_{D(z,r)} F dA`, and `F ≤ e^{tKr²}|u|²e^{-tq}` because `K ≥ 0` (needed: `u = 1`, `q = K|w|²`, `K < 0` is a counterexample). Library: `IsSubharmonicWeight.ofReal_norm_rpow_mul_exp_le_setLIntegral_ball`.
* `exists_local_bounds`: `closure S` is compact and contained in `Λ`; choose `r₀` with `cthickening (5r₀) S ⊆ Λ`; the derivatives up to order 3 are bounded there. Taylor: `Q(w) = Q(z) + 2Re H_z(w) + ΔQ(z)|w-z|² + O(|w-z|³)`.
* `exists_norm_sq_le_setIntegral_ball`, `exists_sum_norm_sq_le`: `C = e^K`; the discs `D(z,r)`, `z ∈ Z`, are disjoint.
* Lemma 3.1: with `g = p e^{-tH_z}`, `|f(w)| = |g(w)| e^{-t(Q(w) - 2Re H_z(w))/2}`, and the exponent has zero gradient at `z`. So `|∇|f|(z)| = |g'(z)| e^{-tQ(z)/2}`. Cauchy's estimate on the circle of radius `r = min(1,r₀√t₀)/√t`, where `|g|e^{-tQ(z)/2} ≤ C|f|`; for (3.2), the `L²` version on the disc.
* `lemma2_1`: let `f` interpolate `1` at `z`, `0` elsewhere: `‖f‖² ≤ C/(nρ)`. If `|z-w| ≤ r₀`, the segment lies in `cthickening r₀ S`. Let `ξ` be the first zero of `f` on it, starting at `z`; before `ξ`, `|f|` is differentiable with derivative `≤ C√n`. So `1 ≤ C√n|z-w|`. (The paper uses a curve that avoids the zeros.) If `|z-w| > r₀`, clear.
* `lemma2_5_separated`: the same with `ℓ_a` and (3.1).
* `lemma2_10_i`: `K_t(w,w) ≤ Ct` for `w ∈ S` (Lemma 2.9 with `r = min(r₀√t₀,1)/√t`, `norm_kernel_self_le`); Cauchy–Schwarz on `S×S`; then `lemma2_8` in each variable.

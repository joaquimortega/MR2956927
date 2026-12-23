# B. Kernel estimates

## B1 `Projection.lean`
* `exists_polynomial_of_integrableOn`: `f = ∑ a_k z^k`; by orthogonality on circles the integral is `∑|a_k|² ∫_{|z|>R}|z|^{2k}(1+|z|²)^{-t-1}`, and the integral is finite iff `k < t`. So `a_k = 0` for `k ≥ t`; `k < t ⇔ k < ⌈t⌉₊`.
* `exists_weight`. `c₀ ≤ ΔQ` near `S`. Let `θ = (0.9)²`, `b = 10`, `a = bθ`. By `exists_minorant_near` (`K` = the closed disc, `ε = 1/t`) there is `U ∈ SH_Q`, continuous, `U ≥ Q - 1/t` on the disc and `U(w) ≥ Q̂(w) - 1/t`. On the disc let `V = Q + a/t - b|z-z₀|²/(tδ²)`.
  `ddbar V = ΔQ - b/(tδ²) ≥ c₀/2` if `A ≥ 2b/c₀`. For `|z-z₀| ≤ 0.9δ`: `V ≥ Q ≥ U`. For `|z-z₀| ≥ 0.99δ`: `V ≤ Q - b(0.98-0.81)/t < Q - 1/t ≤ U`.
  Let `G = max(V,U)` on the disc and `G = U` off it. `G` is continuous and has the submean property for all radii `≤ r₁`, `r₁` uniform. `U ≤ G`, `G ≤ Q + a/t`. Mollify with a small radius: `G_s ∈ C^∞`, submean for small radii, so `ddbar G_s ≥ 0`; `G ≤ G_s ≤ Q + (a+1)/t` (as in A2 (iii)); on `D̄(z₀,3δ/4)`, `G_s = V * k_s`, so `ddbar G_s ≥ c₀/2`.
  `φ = (t - ½) G_s + ½ log(1+|z|²)`. Then `ddbar φ > 0` everywhere, `≥ c₀t/4` on the small disc. Upper bounds from `log(1+|z|²) ≤ Q + C` and `G_s ≤ log⁺|z|² + C`. Lower bound on the disc: `Q` is bounded on `S`. At `w`: `φ(w) ≥ tQ̂(w) - 1 - ½(Q̂(w) - log(1+|w|²)) ≥ tQ̂(w) - C`.
* `exists_projection_estimate`. Write `f - P f = v e^{-tQ/2}`, `v = g - p`, `deg p < t`. `v e^ψ` is orthogonal to the polynomials of degree `< t` in `L²(e^{-tQ-ψ})`. `ddbar(φ+ψ) ≥ ct/2` on the small disc `D'` if `κ ≤ c/2`, and `= ddbar φ > 0` off it. `∂̄(ve^ψ) = (∂̄g + v∂̄ψ)e^ψ` is supported in `D'`. By `exists_differentiableOn_setLIntegral_sub_le` (weight `φ+ψ`) there is an entire `h` with
  `∫|ve^ψ - h|²e^{-φ-ψ} ≤ (2/ct)∫_{D'}|∂̄g + v∂̄ψ|²e^{ψ-φ}`.
  Off `D'`, `ve^ψ = -pe^m`; as `e^{-φ} ≥ c(1+|z|²)^{-t}`, `h + pe^m` and so `h` satisfy the hypothesis of `exists_polynomial_of_integrableOn`: `deg h < t`. By orthogonality and `φ ≤ tQ + C`: `∫|v|²e^{ψ-tQ} ≤ ∫|ve^ψ-h|²e^{-tQ-ψ} ≤ e^C ∫|ve^ψ-h|²e^{-φ-ψ}`, and with `φ ≥ tQ - C` on `D'`:
  `≤ (C₁/t)∫|∂̄g|²e^{ψ-tQ} + C₁κ∫|v|²e^{ψ-tQ}`. The last integral is finite (`ψ` is bounded): absorb it if `C₁κ ≤ ½`.

## B2 `Damping.lean` (Lemma 2.10 (ii), quoted in the paper from Ameur–Hedenmalm–Makarov)
* `exists_setIntegral_norm_corrKernel_sq_le`. If `√t r ≤ A'`, use `∫|K(z,·)|² = K(z,z) ≤ Ct`. Otherwise `δ = r/2`, `D̄(z,δ) ⊆ S`. Let `β` be a radial bump of class `C^∞`, supported in `D(z,1/√t)`, `∫β dA = 1`, `β ≤ Ct`, `|∂̄β| ≤ Ct^{3/2}`, and `g = e^{-tQ(z)/2} conj(e^{-tH_z}) β e^{tQ}`. By the mean value property `∫ h conj(g) e^{-tQ} = h(z)e^{-tQ(z)/2}` for polynomials `h`. So `P(g e^{-tQ/2}) = K_t(·,z)`. By Taylor, `|g|²e^{-tQ} ≤ Ct²` and `|∂̄g|²e^{-tQ} ≤ Ct³` on the support (the gradient of `Q - 2Re H_z` is `O(|w-z|)`).
  `ψ(w) = κ'√t δ Θ(√(1/t+|w-z|²)/δ)`, `Θ` smooth, nondecreasing, `Θ(x) = x` for `x ≤ ½`, constant for `x ≥ 5/8`. Then `|∂̄ψ|² + |ddbar ψ| ≤ κt` for small `κ'`, `ψ` is constant off `D(z,3δ/4)` (`1/t ≤ δ²/A`), `ψ ≤ C` on the support of `g`, and `ψ(w) ≥ c√t min(|w-z|,δ)`. The projection estimate gives `∫|gE - K_t(·,z)|²e^ψ ≤ (C/t)·t³·t⁻¹ = Ct`, `E = e^{-tQ/2}`, and `g = 0` off `D(z,1/√t)`.
* `lemma2_10_ii`. Let `d = d(z)`, `m = min(|z-w|,d)`. If `√t m ≤ A'`, it is Lemma 2.10 (i). (a) `w ∈ S`: Lemma 2.9 in the disc `D(w, min(1,r₀)/√t)` and the previous estimate with `r = m - 1/√t`. (b) `w ∉ S`: then `|w-z| ≥ d` and `m = d`. Let `f = K_t(·,z) = pE`, `D = 2c√t d/t`. By (a), `t⁻¹log(|p|²/(Ct)²) ≤ Q - D min(|·-z|/d, 1)` on `S`. Let `χ` be smooth, `χ = 1` off `D(z,3δ/4)`, `δ = d/2`, `0 ≤ χ ≤ min(|·-z|/d,1)` on that disc … and `|ddbar χ| ≤ C/d²`, e.g. a function of `|·-z|²/d²`, multiplied by a constant `c₁ > 0`: `0 ≤ c₁χ ≤ min(|·-z|/d,1)`. Let `φ` be the weight of `exists_weight` for the disc `D̄(z,δ)` and the point `w`, and
  `W = (1-η) t⁻¹ log max(|p|²/(Ct)²,ε) + [(1-η)c₁Dχ + ηφ/t]`.
  The bracket is `C²`; its `ddbar` is `≥ -CD/d² + ηc ≥ 0` on the small disc if `η = C'D/d² = C''/(√t d) ≤ ½`, and `> 0` off it. So `W` is subharmonic, `W ≤ log⁺|z|² + C`, and `W ≤ Q + ηC/t` on `S`. Touching argument: `W ≤ Q̂ + ηC/t` on `ℂ`. At `w`, `φ(w)/t ≥ Q̂(w) - C/t`: `(1-η)(t⁻¹log(|p(w)|²/(Ct)²) + c₁D) ≤ (1-η)Q̂(w) + 2ηC/t`. Multiply by `t/(1-η)`.

## B3 `Asymptotics.lean` (Appendix)
Kernel `K#(z,w) = tΔQ(z)exp(t conj ψ(z,w) - t(Q(z)+Q(w))/2)`, `ψ(z,w) = Q(z)+H_z(w)`. Taylor: `|K#(z,w)| = tΔQ(z) e^{-tΔQ(z)|w-z|²/2 + O(t|w-z|³)}`. (Misprints in the paper: `ψ(z,w̄)`, a missing `ρ`; the base point is `z` throughout here, the last page mixes `z` and `w`.)
* `exists_norm_corrKernel_sub_approxKernel_le`. `χ` radial around `z`, `1` on `D(z,1.25δ)`, `0` off `D(z,1.4δ)`, `|∂̄χ| ≤ C/δ`. (`S` need not be closed: use the closed disc of radius `1.9δ`; `¾·1.9 > 1.4`.) Let `k = χ K#(z,·)‾` as a function of the second variable, i.e. `k(ζ) = χ(ζ) conj K#(z,ζ)`.
  Step 1: for `f = hE ∈ H̃ₜ`: `⟨f,k⟩ = e^{-tQ(z)/2}∫ χ h e^{-tH_z} tΔQ(z) e^{-tΔQ(z)|ζ-z|²+ε(ζ)}`, `|ε| ≤ Ct|ζ-z|³ ≤ C`. Replace `e^ε` by `1`: the rest is a mean value, `= f(z)(1+O(e^{-ctδ²}))`. The error is `≤ Ct·tδ³ ∫_{D(z,1.4δ)}|h e^{-tH_z}|e^{-tQ(z)/2}e^{-tΔQ|ζ-z|²} ≤ Ct²δ³·t^{-1/2}‖f‖` by Cauchy–Schwarz. (The paper takes `1+O(nδ³)` out of a complex integral, which is not allowed; this is the repair.) With `|f(z)| ≤ C√t‖f‖`: `|f(z)-⟨f,k⟩| ≤ C(t^{3/2}δ³ + √t e^{-ctδ²})‖f‖`.
  Step 2: `f = K_t(·,w)`, `‖f‖ ≤ C√t`: `|K_t(z,w) - conj (Pk)(w)| ≤ C(t²δ³ + te^{-ctδ²})`.
  Step 3: `u = k - Pk`; the projection estimate with `ψ = 0`: `‖u‖² ≤ (C/t)∫|∂̄χ|²|K#|² ≤ Cte^{-ctδ²}`. On `D(z,1.25δ)`, `u` is holomorphic times `E`; for `w ∈ D̄(z,δ)` Lemma 2.9 with radius `min(1,r₀)/√t ≤ δ/4` gives `|u(w)| ≤ Cte^{-ctδ²}`, and `k(w) = conj K#(z,w)`.
* `lemma7_4`: `t = nρ`, `δ = δₙ`: `tδₙ³ → 0`, `te^{-ctδₙ²} ≤ (nρ)²δₙ³`.
* `exists_asymptotics`: base point `w₁`, `δ = B/√t`: error `t·C(B³/√t + e^{-cB²})`; first `B`, then `M ≥ R+2B`, then `t₀`. `|ΔQ(w₁)-ΔQ(z)| ≤ CR/√t`.
* `lemma8_1`: with `u = w₁-ζ`, `v = w₂-ζ`: `H_{w₁}(w₂) = H_ζ(w₂) - H_ζ(w₁) + ΔQ(ζ) ū(v-u) + O(t^{-3/2})`, since `H_ζ` is quadratic. So `K_t(w₁,w₂)/(tΔQ(ζ)) = e^{i(θ(w₁)-θ(w₂))}(e^{ab̄-|a|²/2-|b|²/2} + o(1))`, uniformly for bounded `a, b`; such factors cancel in determinants. The scale contains `ΔQ(ζₙ)`, which the paper omits; analyticity is not needed.

## B4 `Trace.lean`
`concTrace = ∫_Ω K(z,z)`, `concTraceSq = ∬_{Ω×Ω}|K|²`.
* `lemma7_1`: Lemma 7.4 on the diagonal at the points of the disc (apply the general form with `δₙ/2`): `(R²/n)·C(nρ)²δₙ³ ≤ C_R εₙ`; `|ΔQ(w)-ΔQ(z)| ≤ CR/√n`.
* `lemma7_2`: for `z', w` in the disc, `|z'-w| ≤ 2R/√n ≤ δₙ/2`: `|K|² ≥ |K#|² - C t·t²δₙ³`, `|K#|² ≥ (tΔQ(z'))²e^{-tΔQ(z')|w-z'|²}(1-CR³/√n)`. The double integral of the error is `≤ CR⁴εₙ`. The Gaussian: `∫_{D}∫_{D} ≥ ∫_D tΔQ(z')(1 - e^{-tΔQ(z') dist(z',∂D)²})dA(z')`, and the loss is `≤ C·R` (width `1/√n`, length `R/√n`, density `n`).
* `lemma7_3`: subtract; `C_Rεₙ ≤ 1 ≤ R` eventually.
* `exists_trace_estimates`: the same, with `exists_asymptotics` (`2R` for `R`, `η` replaced by `cη/R⁴`).

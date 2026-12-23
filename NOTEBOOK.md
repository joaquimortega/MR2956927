# Notebook: mistakes, clarifications and simplifications

Page and formula numbers refer to the printed paper (J. Funct. Anal. 263 (2012), 1825–1861).

## Gaps and mistakes
1. **Lemma 4.1 (p. 1836–1837).** The proof uses `∫_{Aₙ(z)} = ∫_{S⁺} - ∫_{S⁺∖Aₙ(z)}`, that is, `Aₙ(z) ⊂ S⁺`. This is false for `z` near `∂S`, the case that is needed for Lemma 2.6. It is repaired if `‖f‖² ≤ C∫_S|f|²` for `f ∈ H̃ₙ`; for the Ginibre potential this follows from the orthogonality of the monomials on discs.
2. **Section 4.3 and 5.2.** The constant in the norm estimate for the interpolating functions grows like `R²`, so the `δ` of Lemma 4.4 depends on `R`, and the error term in Section 5.2 does not tend to `0`. Repair: interpolation of minimal norm is linear, with a constant independent of `R`.
3. **Lemma 8.6 (p. 1853–1854).** The lemma is true, but (8.8) is false for `|Φ|²`, and (8.7) has `Φ` in place of `|Φ|²`. Correct proof by Plancherel's theorem.
4. **(8.9).** The bound `|F|² ≤ C/(1+|z-w|)²` is not integrable in the plane; a uniformity argument is needed.
5. **Theorem 1.3, Lemma 2.4.** "`dist(zₙ,∂S) ≥ 3δₙ` for all `n`" is impossible for small droplets (`3δₙ > 6` for `n = 55`). It must be "for all large `n`".
6. **p. 1830.** The convention `𝐊_{ρn} = 𝐊_k`, `k` the largest integer `< ρn`, does not give `𝐊ₙ` for `ρ = 1`, and with it the weights of the products in Section 6 do not add up. Here: polynomials of degree `< ρn` with the weight `e^{-ρnQ/2}`.
7. **Lemma 2.8.** The function in the proof is a minorant of `Q` only on `S`. Repair: a maximum point of `u - Q` belongs to `S`.
8. **Lemma 4.2.** `∫e^{-n(Q-Q̂)} = 1+o(1)` is not true in general; only boundedness is needed.
9. **Lemma 8.1.** The scale must contain `ΔQ(zₙ)`. Analyticity of `Q` is not needed: class `C³` is enough.
10. **Appendix.** `1+O(nδₙ³)` cannot be taken out of a complex integral (use the Cauchy–Schwarz inequality). Misprints: `ψ(z,ζ̄)`, a missing `ρ` in `𝐊#`, base points `z` and `w` mixed on the last page.
11. **Lemma 8.5.** `Im(z-w)` must be `|Im(z-w)|`, since Dawson's function is odd. **(6.10)** has `Q` for `ΔQ`.

## Clarifications
12. `SH_Q` has real valued members here; logarithms of polynomials are truncated.
13. The convergence of `(zₙ)` in Lemma 2.4 is not needed.

## Simplifications and additions
14. Theorem 1.3 holds if only `√n dist(zₙ,∂S) → ∞`: part (i) of the conjecture of Section 1.4, for potentials of class `C³`.
15. The interpolation of operators in Section 6 is an instance of the Cauchy–Schwarz inequality.
16. Lemma 6.5 needs no case distinction. Lemmas 6.3, 6.5 and 6.6 also follow from `∫|𝐊(z,·)|² = 𝐊(z,z)` and Lemma 2.9.
17. Proposition 8.7 follows from summation by parts; the asymptotic formulas of [9] and [26] are not needed. Lemma 8.8 holds with better constants.

The entries of this draft are checked by the referees before they are final.

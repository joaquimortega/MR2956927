# Notebook: mistakes, clarifications and simplifications

Page and formula numbers refer to the printed paper (J. Funct. Anal. 263 (2012), 1825–1861).

## Gaps and mistakes
1. **Lemma 4.1 (p. 1836–1837).** The proof uses `∫_{Aₙ(z)} = ∫_{S⁺} - ∫_{S⁺∖Aₙ(z)}`, that is, `Aₙ(z) ⊂ S⁺`. This is false for `z` near `∂S`, the case that is needed for Lemma 2.6. It is repaired if `‖f‖² ≤ C∫_S|f|²` for `f ∈ H̃ₙ`; for the Ginibre potential this follows from the orthogonality of the monomials on discs.
2. **Section 4.3 and 5.2.** The constant in the norm estimate for the interpolating functions grows like `R²`, so the `δ` of Lemma 4.4 depends on `R`, and the error term in Section 5.2 does not tend to `0`. Repair: interpolation of minimal norm is linear, with a constant independent of `R`.
3. **Lemma 8.6 (p. 1853–1854).** The lemma is true, but (8.8) is false for `|Φ|²`, and (8.7) has `Φ` in place of `|Φ|²`. Correct proof by Plancherel's theorem.
4. **(8.9), p. 1854.** The factor `1+o(1)` under the integral is not uniform in `ζ ∈ D(-L;R)` (it fails near the boundary of the disc), and no argument is given. The decay in Lemma 8.5 is not enough, since `(1+|z-w|)^{-2}` is not integrable. A proof is in `blueprint/D_ginibre.md`.
5. **Theorem 1.3, Lemma 2.4.** "`dist(zₙ,∂S) ≥ 3δₙ` for all `n`" is impossible for small droplets (`3δₙ > 6` for `n = 55`). It must be "for all large `n`".
6. **p. 1830.** If `ρn` is not an integer, the paper uses the weight `e^{-kQ/2}` with the largest integer `k < ρn`. Then the products in Section 6 are not exactly in the spaces that are named there (`⌊n(1-2ε)⌋ + 2⌊nε⌋ ≠ n` in general). Here: polynomials of degree `< ρn` with the weight `e^{-ρnQ/2}`, which is the same space if `ρn` is an integer.
7. **Lemma 2.8.** The function in the proof is a minorant of `Q` only on `S`. Repair: a maximum point of `u - Q` belongs to `S`.
8. **Lemma 4.2.** `∫e^{-n(Q-Q̂)} = 1+o(1)` is not true in general; only boundedness is needed.
9. **Lemma 8.1.** The scale must contain `ΔQ(zₙ)`. Analyticity of `Q` is not needed: class `C³` is enough.
10. **Appendix.** `1+O(nδₙ³)` cannot be taken out of a complex integral (use the Cauchy–Schwarz inequality). Misprints: there must be no bar in `k_z#(ζ) = nΔQ(z)e^{nψ(z,ζ)}` (p. 1859), and `K#(z,w)` contains the conjugate of `k_z#(w)` (p. 1848, 1861); `ρ` is missing in the exponent of `K#`; the base points `z` and `w` are mixed on the last page.
11. **Lemma 8.5.** `Im(z-w)` must be `|Im(z-w)|`, since Dawson's function is odd.
12. **p. 1851–1852.** The disc `D(L;R)` must be `D(-L;R)`; `Re` is missing in the change of variables. (8.4) is not affected.
13. **Lemma 2.1, proof.** The curve avoids the points of `Zₙ`, but `f` can have other zeros, where `|f|` is not differentiable. Repair: stop at the first zero of `f` on the segment.
14. **Lemma 3.1.** It is stated here near the droplet, which is what is used.

## Clarifications
15. The members of `SH_Q` are real valued, but `n⁻¹log|p|²` in the proof of Lemma 2.8 is `-∞` at the zeros of `p`: it is truncated here.
16. `Q̂` is continuous, belongs to `SH_Q`, and `S` is compact: proved here from the assumptions of Section 1.1 only.
17. The convergence of `(zₙ)` in Lemma 2.4 is not needed.

## Simplifications and additions
18. Theorem 1.3 holds if only `√n dist(zₙ,∂S) → ∞`: part (i) of the conjecture of Section 1.4, for potentials of class `C³`.
19. The interpolation of operators in Section 6 is an instance of the Cauchy–Schwarz inequality.
20. Lemma 6.5 needs no case distinction. Lemmas 6.3, 6.5 and 6.6 also follow, without Lemma 2.10 (ii), from `∫|𝐊(z,·)|² = 𝐊(z,z)` and Lemma 2.9. The formalized proofs are those of the paper; the shorter ones are used only for the strong form of Theorem 1.3 (entry 18).
21. Remark 1.6 follows from Theorem 1.5 with `L = 0`, since moving the centres by `O(1/√n)` does not change the densities. Proposition 8.7 follows from summation by parts; the asymptotic formulas of [9] and [26] are not needed. Lemma 8.8 holds with better constants.

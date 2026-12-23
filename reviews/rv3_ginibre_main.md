# rv3: Ginibre.lean, Boundary.lean, FeketeGinibre.lean, and the paper against the whole scaffold

Checked against the page images of the PDF, not only `scratch/paper.txt`: **the text extraction drops every `Δ`**, so it cannot be used to claim a missing `Δ`. Scripts: `scratch/rv3_num.py`, `rv3_num2.py`, `rv3_num3.py`; Lean tests: `scratch/rv3_a.lean`, `rv3_b.lean`.

## Verdicts
| Module | Verdict |
|---|---|
| `Ginibre.lean` | Accept. All statements true, proofs complete. Unused hypotheses in `lemma8_10` (F5). |
| `Boundary.lean` | Accept. All statements true, signs, phases and constants correct. Minor additions F6-F10. |
| `FeketeGinibre.lean` | Statements accepted. The route to `remark1_6` must be changed or completed (F1). |
| `D_ginibre.md` | Accept after F1, F4, F7, F8. |
| `NOTEBOOK.md` 3, 4, 11, 17 | 3 and 17 correct; 4 to be reworded (F4); **the second half of 11 is false** (F2). |
| Whole scaffold against the paper | No numbered theorem is missing. Theorem 1.1 (2) is weaker than printed (F3). |

No blockers. Majors: F1, F2, F3.

## Majors

**F1. `remark1_6` (FeketeGinibre), blueprint D3: the uniform version is sufficient, but it is not in the scaffold, and it is not needed.**
Is it enough? Yes. For each `R` one needs, for all large `n`, trace bounds with an `E(R)` independent of the position of `ζₙ`; `le_lowerDensity_of_trace` and `upperDensity_le_of_trace` then apply. (The subsequence argument alone is not enough: the subsequence, hence `L`, depends on `R`, so (8.4) and (8.9) must be uniform in `L ∈ [0,M]` anyway.) But the scaffold has only the versions for fixed `L`, so the implementer would have to invent the statements.
A much shorter route: moving the centres by `O(1/√n)` does not change the densities. If `|ζₙ - ζ'ₙ| ≤ M/√n`, then `D(ζ'ₙ;(R-M)/√n) ⊆ D(ζₙ;R/√n) ⊆ D(ζ'ₙ;(R+M)/√n)` and `(R±M)²/R² → 1`. Take `ζ'ₙ = ζₙ/|ζₙ|` (`1` if `ζₙ = 0`); then `|ζₙ-ζ'ₙ| = 1-|ζₙ| ≤ M/√n` and `ζ'` has `L = 0`.
*Fix:* add to `Density.lean` or `Boundary.lean`
```lean
theorem densities_ginibre_eq_of_dist_le {Z : ℕ → Finset ℂ} {ζ ζ' : ℕ → ℂ} {M : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, dist (ζ n) (ζ' n) ≤ M / √n) :
    lowerDensity ginibre Z ζ = lowerDensity ginibre Z ζ' ∧
      upperDensity ginibre Z ζ = upperDensity ginibre Z ζ'
```
and delete the uniform version from D3. `scratch/rv3_b.lean` contains a compiled derivation of `remark1_6` from this lemma and `theorem1_5` with `L = 0` (only the lemma is `sorry`). The same lemma reduces `lemma2_6_i`, `lemma2_6_ii` to `L = 0`; keep the statements for general `L`, since the paper has them.

**F2. NOTEBOOK entry 11: "(6.10) has `Q` for `ΔQ`" is false.** The PDF, p. 1846, prints `e^{-nεΔQ(z)|z-z_j|²}` in (6.10), and "because `ΔQ` is bounded below" after it. The claim comes from the text extraction. *Fix:* delete the sentence. Check every other claimed misprint on `Δ` against the page images. (Entry 10: the misprint `ψ(z,w̄)` and the missing `ρ` in `K#` on p. 1848 are really there.)

**F3. `theorem1_1_tendsto` (Equilibrium): the hypothesis `hc : Continuous (expWeight Q 1)` is not in the paper, and it can be removed.** The paper has only `e^{-Q/2}` upper semicontinuous. The hypothesis is not recorded in the NOTEBOOK. It is used only in steps 1 and 2 of E, and these work without it:
* `closure S` is compact and contained in `Λ`, where `Q` is `C³`. Choose `r₁` with `cthickening r₁ S ⊆ Λ`; there `Q` is uniformly continuous. For `u ∈ SH_Q` (replaced by `max(u, min Q)`) and `r < r₁`: `u * k_r ≤ Q + ε(r)` **on `S`**, `ε(r) → 0` independent of `u`.
* By the touching argument of A3 (`Q` only lsc), a subharmonic function of logarithmic growth which is `≤ Q + ε` on `S` is `≤ Q + ε` on `ℂ`. So `u * k_r - ε(r) ∈ SH_Q` and `Q̂ ≤ sup_u u*k_r ≤ Q̂ + ε(r)` on `ℂ`. For fixed `r` the family `u * k_r` is equicontinuous on compact sets, so `Q̂` is a locally uniform limit of continuous functions.
* `S` is closed: `closure S ⊆ Λ`, and `Q`, `Q̂` are continuous on `Λ`. This also proves "This is a compact set" (p. 1826) in general.
Steps 3-9 use `Q` only near `S`, or `Q` lsc through the touching argument.
*Fix:* drop `hc` in the four theorems of `Equilibrium.lean` and rewrite steps 1, 2 of E. If it is kept, the NOTEBOOK must say that Theorem 1.1 (2) is proved under an additional assumption. (This file belongs to another referee; reported here because of the comparison with the paper.)

## Minors

**F4. NOTEBOOK entry 4, blueprint D2 `formula8_9`: wrong attribution.** The paper does not use `|F|² ≤ C/(1+|z-w|)²` for (8.9); p. 1854 says "By the last lemma, then" and writes a factor `1+o(1)` under the integral. The real gap is that this `o(1)` is not uniform (false for `ζ` near `∂D`), and Lemma 8.6, an integral over `ℂ`, does not give it. *Fix:* "(8.9): the factor `1+o(1)` is not uniform in `ζ ∈ D(-L;R)`, and no argument is given; the decay of Lemma 8.5 would not suffice, since `(1+|z-w|)^{-2}` is not integrable."

**F5. `lemma8_10`: three unused hypotheses.** The proof never uses `z, w ∈ closedBall 0 2`, and `z * conj w ≠ 1` is not needed (the last term is then `0` in Lean, and `|T_t(1)| ≤ 1`). Numerics with `|z|,|w| ≤ 6`: constant `≤ 0.45`. *Fix:* `∀ z w : ℂ`. Then the case `t ≤ s²` in `proposition8_7` disappears too. The statement implies the printed Lemmas 8.10 and 8.11 (`xe^{-x²/2} ≤ 1`).

**F6. The sign error of the paper in `D(L;R)` is not in the NOTEBOOK.** Pages 1851-1852 print `D(L;R)`; with `Φ(-2√ρ Re ζ)` the disc must be `D(-L;R)`, as in the Lean file. Numerically (`ρ=.8, L=.7, R=2`): the trace is `2.197, 2.244` for `n = 100, 1000`; the limit in Lean is `2.265`, the printed formula gives `0.935`. The change of variables on p. 1852 also lacks `Re`. (8.4) is not affected. *Fix:* new entry.

**F7. Formula (\*) in D2: normalization determined.** With `ds` on `(0,∞)`, exactly
`b_s(z) = (2π)^{-1/4} exp(-|z|²/2 + z²/2 - (s+2z)²/4) = (2π)^{-1/4} exp(-|z|²/2 - z²/2 - sz - s²/4)`,
that is, the formula of the document is right with constant `1` ("up to normalization" can be deleted). Proof: `Φ(-z-w̄) = (2π)^{-1/2}∫₀^∞ e^{-(s+z+w̄)²/2}ds`, and the cross term `-zw̄` cancels `e^{zw̄}`. Numerical error `< 2·10⁻¹⁶`. For `w = x+iy`: `conj b_s(w) = (2π)^{-1/4}e^{-(x+s/2)²}e^{iy(x+s)}`, so
`∫|𝐅(z,x+iy)|²dy = 2π∫₀^∞|b_s(z)|²(2π)^{-1/2}e^{-2(x+s/2)²}ds`, and with `∫e^{-2(x+s/2)²}dx = √(π/2)` and `dA = dxdy/π` the constant is `(1/π)·2π·(2π)^{-1/2}·√(π/2) = 1`. *Fix:* put this in D2. In Mathlib's normalization `y = -2πξ`.

**F8. `lemma8_6`: the library reference is not sufficient.** `MeasureTheory.Lp.norm_fourier_eq` is about the abstract Fourier transform on `Lp`; the link with the integral is missing. Use `MeasureTheory.Integrable.integral_norm_fourier_sq_eq` (`import TauCeti.Analysis.Fourier.LpSpace`, checked): `∫‖𝓕 f‖² = ∫‖f‖²` for `f ∈ L¹ ∩ L²`. For `normalCdf_ofReal` see `TauCeti/Probability/Distributions/Gaussian/Cdf.lean`.

**F9. `formula8_9`, half-plane `Re z ≤ -B`:** `∫e^{-|z-w|²}|1-Φ(-z-w̄)|²dA(w) = Φ(2 Re z)` is just Lemma 8.6 at `-z` (`1-Φ(u) = Φ(-u)`, `w ↦ -w`). No expansion or mean value property. Rest of the proof correct and complete.

**F10. Remark 8.3** is stated only as `|𝐅| < 1`. The paper also states `|𝐅(z,w)|² ≤ 𝐅(z,z)𝐅(w,w)`, which is what the proof gives. *Fix:* add `‖boundaryKernel z w‖ ^ 2 ≤ ‖boundaryKernel z z‖ * ‖boundaryKernel w w‖`.

**F11. `lemma2_7_*`, one step not written.** `setIntegral_norm_sq_sum_le` on `U = ℂ` needs `∑_a|L_a(z)| ≤ B`, while Lemma 2.8 bounds `|∑c_aL_a|`. Say: for fixed `z` choose unimodular `c_a` with `c_aL_a(z) = |L_a(z)|`. Also: Remark 8.4 and Proposition 8.7 are used at `t = nε ≥ 1`, that is `n ≥ 1/ε`, and with `s√ε` in place of `s`.

**F12. "For all `n`" or "eventually".** `hF`, `hζ : ∀ n` are reasonable: they are printed so, not vacuous, and `n = 0` is harmless (`F₀ = ∅`). The densities depend only on large `n`, so `hζ` could be `∀ᶠ`, as in `theorem1_3`. Optional.

**F13. Hypothesis `L ≥ 0`:** not needed. In `lemma2_6_*`, `theorem1_5` it follows from `‖ζ n‖ ≤ 1`; the trace limits, `formula8_4` and `formula8_9` are true for all real `L`.

## Numerical checks
| Statement | Result |
|---|---|
| Lemma 8.2 | `k=1`: error `.059, .024, .0070` for `t = 100.3, 1000.7, 10000.5`; `k=2`: `.046, .018, .0052`. Kernel with the phase `e^{i√t Im(a-b)}`: `.027, .0088, .0025`. With `Φ(+z+w̄)`: error `.97`. |
| Lemma 8.5 | Lean form: ratio `≤ 1` in 4000 samples; printed form violated in 1341; e.g. right side `< 0`. Decay constant `≈ 1.34`. |
| Lemma 8.6 | Agreement to `10⁻⁶` for 3 values of `ρ`, 3 of `z` |
| (8.4), `ρ=1` | `L=0`: `.5`; `L=1.5`: `.903, .731, .618` for `R = 2, 4, 8` (`½ + O(L/R)`) |
| (8.9), `ρ=1` | `(T-T₂)/R²`: `.168, .080, .038` (`L=0`), `.236, .097, .042` (`L=1.5`); `T-T₂ ≈ 0.3R` |
| Limit of the traces | limits `2.265`, `1.549`; `n=1000`: `2.244`, `1.538` |
| Lemma 8.8 | no violation, `a = 0, .1, 1` |
| `lemma8_10`, Prop. 8.7 (`s=1`) | constants `≤ .47` and `≤ 1.56` for `1 ≤ t ≤ 1500` |
| Remark 8.4 (`s=1`), `hmass` | lower bounds `≥ .018` and ratio `≥ .32` |

## Claimed errors of the paper, Section 8
* Entry 3: confirmed on p. 1853. The boundary term in (8.7) is `½|Φ(-2Re z)|²`, printed `½Φ(-2Re z)`; (8.8) holds for holomorphic functions of `re^{-iθ}`, not for `|Φ|²`. The two errors compensate. The Plancherel proof is complete with F7, F8.
* Entry 4: gap confirmed, description to be corrected (F4).
* Entry 11: `|Im(z-w)|` confirmed; (6.10) false (F2).
* Entry 17: confirmed. The summation by parts is correct in both cases (`c_{k+1}/c_k = t/(k+1) ≤ 1` for `k ≥ N`; `c_k/c_{k-1} = t/k ≥ 1` for `k ≤ N-1 < t`), also for non-integer `t`.

## The paper against the scaffold
| Paper | Scaffold |
|---|---|
| Thm 1.1 (1) | `theorem1_1_subset`, complete |
| Thm 1.1 (2) | **weaker**: `hc` (F3) |
| Thm 1.3 | `theorem1_3`, "for large `n`"; `theorem1_3_strong` is more |
| Thm 1.5 | `theorem1_5_top`, `theorem1_5`, complete |
| Remark 1.6 | second part `remark1_6`; the first part (`liminf = +∞`) is `theorem1_5_top`, as `liminf = +∞` is `Tendsto … atTop`. Say so in the docstring. |
| Lemmas 2.1, 2.4-2.8, 2.10 | complete |
| Lemma 2.9 | complete for `r ≤ r₀`, `tr² ≤ 1` (small `s`) |
| Lemma 3.1 | **weaker**: only near the droplet, not at any `z` with `ΔQ(z) < K`; enough for all uses, and the printed constant "depends only on `K`" is not correct for a pointwise bound. Record it. |
| Lemma 4.1 | **weaker**: extra `hmass` (documented, entry 1); enough for Ginibre |
| Lemmas 4.2-4.4, (4.3), (4.5), (4.6) | present; 4.4 stronger |
| (6.1) | only the inequality (as (6.3)); the limit `Φₙ^{1/n} → e^{Q̂}` is missing, quoted and never used |
| Lemmas 6.1-6.6 | present; 6.2, 6.3, 6.5, 6.6 for the kernel factor, which dominates `L_j`, `L̃_j` |
| Lemmas 7.1-7.4, (7.2) | present |
| (7.3) | **missing** (Berezin kernel against heat kernel); not needed, replaced by `exists_asymptotics` |
| Lemma 8.1, (8.3) | present; (8.3) as `exists_trace_estimates` |
| Lemma 8.2, 8.5, 8.6, (8.4), (8.9), Prop. 8.7, Lemmas 8.8, 8.10, 8.11 | complete |
| Remark 8.3 | partial (F10) |
| Remark 8.4 | complete, for all real `s` and `t ≥ 1` |
| Remarks 1.4, 2.11, the energy (1.2), the conjecture (ii) of 1.4 | not formalized; not used (2.11 is built into the real parameter `t`) |
| Appendix (i)-(iii), (A.1) | in `Equilibrium.lean` only partly: continuity and the Laplacian, not `C^{1,1}` as a statement |

## Interfaces
`exists_integral_le_setIntegral_ginibre` with `t₀ = ρ` gives `hmass` of `lemma4_1` (through `droplet_ginibre`). `s`, `γ`, `δ` come before `R` in `lemma4_1` and `lemma4_4`, as the lemmas of Section 5 need. `exists_trace_estimates` applies with `infDist z Sᶜ = 1-|z|`. No duplicates found.

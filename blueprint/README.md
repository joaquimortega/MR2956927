# Blueprint

Paper: Y. Ameur, J. Ortega-Cerdà, *Beurling–Landau densities of weighted Fekete sets and correlation kernel estimates*, J. Funct. Anal. 263 (2012), 1825–1861. The printed version is authoritative.

| Document | Lean files (`WeightedFekete/`) | Paper |
|---|---|---|
| A_foundations.md | Defs, Space, Subharmonic, Droplet, Local | §1–3, 6.1, Lemmas 2.1, 2.8, 2.9, 2.10 (i), 3.1, 6.1 |
| B_kernel.md | Projection, DampingL2, Damping, ApproxKernel, Asymptotics, Trace | Lemma 2.10 (ii), §7, Lemma 8.1, Appendix |
| C_density.md | Landau, Density, FeketeBulk | §4–6, Theorem 1.3 |
| D_ginibre.md | Ginibre, BoundaryKernel, Boundary, FeketeGinibre | §8, Theorem 1.5, Remark 1.6 |
| E_equilibrium.md | EquilibriumMeasure, Equilibrium | Theorem 1.1 (2) |

Dependencies: Defs → Space → Droplet ← Subharmonic; Droplet → Local → Projection → {DampingL2 → Damping, ApproxKernel → Asymptotics → Trace} → Landau → Density → FeketeBulk; Local → Ginibre → BoundaryKernel → Boundary (← Density) → FeketeGinibre (← FeketeBulk); Local → EquilibriumMeasure; EquilibriumMeasure, Asymptotics, Damping → Equilibrium.

Conventions. `dA = dx dy/π`; `ΔQ = ∂∂̄Q` (`ddbar`); a real parameter `t = nρ`; `H̃ₜ` = `{p e^{-tQ/2} : deg p < t}`; `Q` has values in `(-∞, +∞]`, and `e^{-tQ} = 0` where `Q = +∞`. `gap_t = e^{-t(Q-Q̂)}`. `C`, `c` denote constants that depend only on `Q` (and on `ρ`, `ε`). `d(z) = infDist z Sᶜ`; `S` is bounded, so `Sᶜ ≠ ∅`.
All hypotheses are those of the paper, except where the documents say otherwise. No result from the literature is assumed.

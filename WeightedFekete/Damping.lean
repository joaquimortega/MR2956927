/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.Projection

/-!
# Off-diagonal damping of the correlation kernel

Lemma 2.10 (ii), which the paper quotes from Ameur–Hedenmalm–Makarov.
-/

public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace WeightedFekete.IsAdmissible

variable {Q : ℂ → WithTop ℝ}

/-- Off-diagonal damping in `L²`. -/
theorem exists_setIntegral_norm_corrKernel_sq_le (hQ : IsAdmissible Q) : ∃ c C : ℝ, 0 < c ∧
    0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ z ∈ droplet Q, ∀ r : ℝ, 0 ≤ r → r ≤ infDist z (droplet Q)ᶜ →
      ∫ w in (ball z r)ᶜ, ‖corrKernel Q t z w‖ ^ 2 ∂areaMeasure ≤
        C * t * Real.exp (-(c * √t * r)) := by sorry

/-- **Lemma 2.10 (ii)**. -/
theorem lemma2_10_ii (hQ : IsAdmissible Q) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
    ∀ z ∈ droplet Q, ∀ w, ‖corrKernel Q t z w‖ ≤
      C * t * Real.exp (-(c * √t * min (dist z w) (infDist z (droplet Q)ᶜ))) *
        gapWeight Q (t / 2) w := by sorry

end WeightedFekete.IsAdmissible

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFekete.ApproxKernel

/-!
# Asymptotics of the correlation kernel in the bulk

Lemma 7.4 (proved in the Appendix of the paper) and its consequences (7.2) and Lemma 8.1. The form
of Lemma 7.4 with an arbitrary scale `δ` is in `WeightedFekete/ApproxKernel.lean`.

## Implementation notes

* For `exists_asymptotics` the base point of Lemma 7.4 is `w₁`, at the scale `δ = B/√t`.
* NOTEBOOK: the scale in Lemma 8.1 contains the factor `ΔQ(ζₙ)`, which the paper omits, and
  analyticity of `Q` is not needed: the potential is of class `C³`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped ComplexConjugate Topology

namespace WeightedFekete

variable {Q : ℂ → WithTop ℝ}

/-- The size of the approximate kernel, by Taylor's formula. -/
theorem norm_approxKernel {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 ≤ lap Q z) (w : ℂ) :
    ‖approxKernel Q t z w‖ = t * lap Q z * Real.exp (-(t * lap Q z * ‖w - z‖ ^ 2 / 2) -
      t * (finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re -
        lap Q z * ‖w - z‖ ^ 2) / 2) := by
  rw [approxKernel, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ht, Real.norm_of_nonneg hz, Complex.norm_exp]
  congr 2
  simp only [map_add, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.add_re, Complex.conj_re, Complex.ofReal_im, Complex.add_im, Complex.conj_im, zero_add,
    mul_neg, zero_mul, neg_zero, sub_zero, Complex.div_ofNat_re, add_zero, mul_zero]
  ring

/-- The modulus of the approximate kernel is almost a Gaussian. -/
private theorem abs_norm_approxKernel_sub_le {t K X : ℝ} {z w : ℂ} (ht : 0 ≤ t)
    (hΔ : 0 ≤ lap Q z) (hΔK : lap Q z ≤ K)
    (he : |t * (finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re -
      lap Q z * ‖w - z‖ ^ 2) / 2| ≤ X) :
    |‖approxKernel Q t z w‖ - t * lap Q z * Real.exp (-(t * lap Q z * ‖w - z‖ ^ 2 / 2))| ≤
      t * (K * (Real.exp X - 1)) := by
  set e : ℝ := finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re -
    lap Q z * ‖w - z‖ ^ 2 with hedef
  have hK : 0 ≤ K := hΔ.trans hΔK
  rw [norm_approxKernel ht hΔ, ← hedef, sub_eq_add_neg (-_), Real.exp_add, ← mul_assoc,
    ← mul_sub_one, abs_mul, abs_of_nonneg (by positivity)]
  have hE : Real.exp (-(t * lap Q z * ‖w - z‖ ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    simp only [neg_nonpos]; positivity)
  have hX : |Real.exp (-(t * e / 2)) - 1| ≤ Real.exp X - 1 := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have h1 := Real.add_one_le_exp (-(t * e / 2))
      have h2 := Real.add_one_le_exp X
      linarith [le_abs_self (t * e / 2)]
    · exact sub_le_sub_right (Real.exp_le_exp.2 ((neg_le_abs _).trans he)) _
  calc t * lap Q z * Real.exp (-(t * lap Q z * ‖w - z‖ ^ 2 / 2)) * |Real.exp (-(t * e / 2)) - 1|
      ≤ t * K * 1 * (Real.exp X - 1) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔK ht) hE
          (Real.exp_pos _).le (by positivity)) hX (abs_nonneg _) (by positivity)
    _ = t * (K * (Real.exp X - 1)) := by ring

/-- A point near a point which is far from the complement of the droplet is in the droplet, and it
is still far from the complement. -/
private theorem mem_droplet_and_le_infDist {t B R : ℝ} {z w : ℂ} (ht : 0 < t) (hB : 0 < B)
    (hzd : 2 * B + R ≤ √t * infDist z (droplet Q)ᶜ)
    (hw : dist w z ≤ R / √t) : w ∈ droplet Q ∧ 2 * B ≤ √t * infDist w (droplet Q)ᶜ := by
  have hst : (0 : ℝ) < √t := Real.sqrt_pos.2 ht
  have hd : (2 * B + R) / √t ≤ infDist z (droplet Q)ᶜ := by
    rwa [div_le_iff₀ hst, mul_comm (infDist _ _)]
  have e : (2 * B + R) / √t = 2 * B / √t + R / √t := add_div _ _ _
  have h2B : 0 < 2 * B / √t := by positivity
  refine ⟨?_, ?_⟩
  · by_contra hc
    have h := infDist_le_dist_of_mem (x := z) (show w ∈ (droplet Q)ᶜ from hc)
    rw [dist_comm] at h
    linarith
  · have h := infDist_le_infDist_add_dist (s := (droplet Q)ᶜ) (x := z) (y := w)
    rw [dist_comm] at h
    have h' : 2 * B / √t ≤ infDist w (droplet Q)ᶜ := by linarith
    rw [div_le_iff₀ hst] at h'
    linarith

/-- The function `a ↦ a e^{-ax}` is Lipschitz on bounded sets of positive numbers. -/
private theorem abs_mul_exp_sub_le {a b x K : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbK : b ≤ K) :
    |a * Real.exp (-(a * x)) - b * Real.exp (-(b * x))| ≤ |a - b| * (1 + K * x) := by
  have hle : ∀ y, 0 ≤ y → Real.exp (-(y * x)) ≤ 1 := fun y hy ↦
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hy hx))
  have hlip : |Real.exp (-(a * x)) - Real.exp (-(b * x))| ≤ |a - b| * x := by
    have key : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
      intro u v hu huv
      have h1 := Real.add_one_le_exp (u - v)
      have h2 : Real.exp (-v) = Real.exp (-u) * Real.exp (u - v) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith [Real.exp_pos (-u)]
    have h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
      intro u v hu hv
      rcases le_total u v with huv | huv
      · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg huv))), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 huv)]
        exact key u v hu huv
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg huv))),
          abs_of_nonneg (sub_nonneg.2 huv)]
        exact key v u hv huv
    refine (h _ _ (mul_nonneg ha hx) (mul_nonneg hb hx)).trans_eq ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg hx]
  have e : a * Real.exp (-(a * x)) - b * Real.exp (-(b * x)) =
      (a - b) * Real.exp (-(a * x)) + b * (Real.exp (-(a * x)) - Real.exp (-(b * x))) := by ring
  rw [e, mul_add, mul_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hle a ha)
  · rw [abs_mul, abs_of_nonneg hb]
    refine (mul_le_mul hbK hlip (abs_nonneg _) (hb.trans hbK)).trans_eq ?_
    ring

/-- Moving the base point of the Gaussian, if `t r² ≤ M²`. -/
private theorem abs_gaussian_sub_le {t a b r M d K : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbK : b ≤ K) (hab : |a - b| ≤ d) (htr : t * r ^ 2 ≤ M ^ 2) :
    |t * a * Real.exp (-(t * a * r ^ 2 / 2)) - t * b * Real.exp (-(t * b * r ^ 2 / 2))| ≤
      t * (d * (1 + K * M ^ 2 / 2)) := by
  have h := abs_mul_exp_sub_le (x := t * r ^ 2 / 2) (by positivity) ha hb hbK
  have e1 : ∀ c : ℝ, t * c * r ^ 2 / 2 = c * (t * r ^ 2 / 2) := fun c ↦ by ring
  rw [e1, e1, mul_assoc t, mul_assoc t, ← mul_sub, abs_mul, abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) ht
  have hK : 0 ≤ K := hb.trans hbK
  refine mul_le_mul hab ?_ (by positivity) ((abs_nonneg _).trans hab)
  have : K * (t * r ^ 2 / 2) ≤ K * (M ^ 2 / 2) := by gcongr
  linarith

/-- `H_w(x) = H_z(x) - H_z(w) + ΔQ(z) conj (w - z) (x - w)` up to an error of the third order, from
Taylor's formula for `∂Q` and `∂²Q`. -/
private theorem norm_holPart_sub_le {z w x : ℂ} {K α β : ℝ} (hK : 0 ≤ K) (hu : ‖w - z‖ ≤ α)
    (huv : ‖x - w‖ ≤ β)
    (h1 : ‖dz (cplx (finitePart Q)) w - dz (cplx (finitePart Q)) z -
      dz (dz (cplx (finitePart Q))) z * (w - z) - lap Q z * conj (w - z)‖ ≤ K * ‖w - z‖ ^ 2)
    (h2 : ‖dz (dz (cplx (finitePart Q))) w - dz (dz (cplx (finitePart Q))) z‖ ≤ K * ‖w - z‖) :
    ‖holPart Q w x - (holPart Q z x - holPart Q z w) - lap Q z * conj (w - z) * (x - w)‖ ≤
      K * α ^ 2 * β + K * α / 2 * β ^ 2 := by
  set X : ℂ := dz (cplx (finitePart Q)) w - dz (cplx (finitePart Q)) z -
    dz (dz (cplx (finitePart Q))) z * (w - z) - lap Q z * conj (w - z) with hX
  set Y : ℂ := dz (dz (cplx (finitePart Q))) w - dz (dz (cplx (finitePart Q))) z with hY
  have e1 : holPart Q w x - (holPart Q z x - holPart Q z w) - lap Q z * conj (w - z) * (x - w) =
      X * (x - w) + Y / 2 * (x - w) ^ 2 := by
    rw [hX, hY]; unfold holPart; ring
  have hα : 0 ≤ α := (norm_nonneg _).trans hu
  have h3 : ‖X‖ ≤ K * α ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hK)
  have h4 : ‖Y‖ ≤ K * α := h2.trans (mul_le_mul_of_nonneg_left hu hK)
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_two]
  exact add_le_add (mul_le_mul h3 huv (norm_nonneg _) (by positivity))
    (mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) huv 2) (by positivity)
      (by positivity))

/-- The real part of the exponent of the Ginibre kernel. -/
private theorem re_ginibre_exponent (a b : ℂ) :
    (a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 : ℂ).re = -(‖a - b‖ ^ 2 / 2) := by
  have h : (a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 : ℂ).re =
      (a * conj b).re - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 := by
    simp [← Complex.ofReal_pow]
  rw [h, Complex.sq_norm (a - b), Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
  ring

/-- Comparison of a rescaled kernel `𝐊`, multiplied by unimodular factors, with `eᴸ`, through the
approximation `t Δ₁ eᴱ` of `𝐊`. -/
private theorem norm_unimodular_mul_sub_lt {t Δ Δ₁ c₀ η θa θb : ℝ} {k E L : ℂ} (ht : 0 < t)
    (hc₀ : 0 < c₀) (hΔ0 : c₀ ≤ Δ) (hη : 0 < η) (hker : ‖k - t * Δ₁ * Complex.exp E‖ ≤
      c₀ * η / 4 * t)
    (hmain : ‖((Δ₁ / Δ : ℝ) : ℂ) * Complex.exp (E - Complex.I * θa + Complex.I * θb) -
      Complex.exp L‖ ≤ η / 4) :
    ‖Complex.exp (-(Complex.I * θa)) * (((t * Δ : ℝ) : ℂ)⁻¹ * k) * Complex.exp (Complex.I * θb) -
      Complex.exp L‖ < η := by
  have hΔ : 0 < Δ := hc₀.trans_le hΔ0
  set u : ℂ := Complex.exp (-(Complex.I * θa)) with hu
  set v : ℂ := Complex.exp (Complex.I * θb) with hv
  have huv : u * (((t * Δ : ℝ) : ℂ)⁻¹ * (t * Δ₁ * Complex.exp E)) * v =
      ((Δ₁ / Δ : ℝ) : ℂ) * Complex.exp (E - Complex.I * θa + Complex.I * θb) := by
    have e1 : Complex.exp (E - Complex.I * θa + Complex.I * θb) = u * Complex.exp E * v := by
      rw [hu, hv, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
    have h5 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    rw [e1]
    push_cast
    field_simp
  have hn : ∀ x : ℝ, ‖Complex.exp (Complex.I * x)‖ = 1 := fun x ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hu1 : ‖u‖ = 1 := by rw [hu, ← mul_neg, ← Complex.ofReal_neg]; exact hn _
  have hrest : ‖u * (((t * Δ : ℝ) : ℂ)⁻¹ * (k - t * Δ₁ * Complex.exp E)) * v‖ ≤ η / 4 := by
    rw [norm_mul, norm_mul, hu1, hv, hn, one_mul, mul_one, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (mul_pos ht hΔ).le,
      inv_mul_le_iff₀ (mul_pos ht hΔ)]
    refine hker.trans ?_
    have := mul_le_mul_of_nonneg_left hΔ0 (mul_pos ht hη).le
    linarith
  have hsum : u * (((t * Δ : ℝ) : ℂ)⁻¹ * k) * v - Complex.exp L =
      (((Δ₁ / Δ : ℝ) : ℂ) * Complex.exp (E - Complex.I * θa + Complex.I * θb) - Complex.exp L) +
        u * (((t * Δ : ℝ) : ℂ)⁻¹ * (k - t * Δ₁ * Complex.exp E)) * v := by
    rw [← huv]; ring
  rw [hsum]
  exact (norm_add_le _ _).trans_lt ((add_le_add hmain hrest).trans_lt (by linarith))

/-- The exponent of the rescaled approximate kernel, up to the two imaginary terms which cancel
in determinants, is almost `a conj b - |a|²/2 - |b|²/2`. Here `q₁`, `q₂` are the values of `Q` at
`w₁ = z + a/s` and `w₂ = z + b/s`, `H = H_{w₁}(w₂)`, `H₁ = H_z(w₁)`, `H₂ = H_z(w₂)`. -/
private theorem norm_exponent_sub_le {t Δ Δ₁ s R K c₀ q₁ q₂ : ℝ} {a b H H₁ H₂ : ℂ} (ht : 0 < t)
    (hs : 0 < s) (hs2 : s ^ 2 = t * Δ) (hc₀ : 0 < c₀) (hΔ0 : c₀ ≤ Δ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hΔd : |Δ₁ - Δ| ≤ K * (R / s))
    (he : |q₂ - q₁ - 2 * H.re - Δ₁ * ‖(b - a) / s‖ ^ 2| ≤ K * ‖(b - a) / s‖ ^ 3)
    (herr : ‖H - (H₂ - H₁) - Δ * conj (a / s) * ((b - a) / s)‖ ≤ 4 * K * R ^ 3 / s ^ 3) :
    ‖t * conj ((q₁ : ℂ) + H) - t * (q₁ + q₂) / 2 - Complex.I * (t * H₁.im : ℝ) +
        Complex.I * (t * H₂.im : ℝ) - (a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2)‖ ≤
      10 * K * R ^ 3 / c₀ / s := by
  have hΔ : 0 < Δ := hc₀.trans_le hΔ0
  set r : ℝ := ‖(b - a) / s‖ with hrdef
  have hr : r ≤ 2 * R / s := by
    rw [hrdef, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith)
  set e : ℝ := q₂ - q₁ - 2 * H.re - Δ₁ * r ^ 2 with hedef
  set F : ℂ := t * conj ((q₁ : ℂ) + H) - t * (q₁ + q₂) / 2 - Complex.I * (t * H₁.im : ℝ) +
    Complex.I * (t * H₂.im : ℝ) with hFdef
  set L : ℂ := a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 with hLdef
  have htr : t * r ^ 2 = ‖b - a‖ ^ 2 / Δ := by
    rw [hrdef, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, hs2]
    field_simp
  have hba : ‖b - a‖ ^ 2 ≤ 4 * R ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le b a).trans (add_le_add hb ha)) 2
    linarith
  have htr' : t * r ^ 2 ≤ 4 * R ^ 2 / c₀ := by
    rw [htr]; gcongr
  have hLre : L.re = -(‖b - a‖ ^ 2 / 2) := by
    rw [hLdef, re_ginibre_exponent, norm_sub_rev]
  have hre : |(F - L).re| ≤ 6 * K * R ^ 3 / c₀ / s := by
    have h1 : (F - L).re = -((Δ₁ - Δ) * (t * r ^ 2) + t * e) / 2 := by
      have h2 : F.re = -(t * Δ₁ * r ^ 2 + t * e) / 2 := by
        rw [hedef]
        simp only [hFdef, map_add, Complex.conj_ofReal, Complex.ofReal_mul, Complex.add_re,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.conj_re, Complex.ofReal_im,
          Complex.add_im, Complex.conj_im, zero_add, mul_neg, zero_mul, neg_zero, sub_zero,
          Complex.div_ofNat_re, add_zero, mul_zero, Complex.I_re, Complex.I_im, Complex.mul_im,
          sub_self, neg_add_rev]
        ring
      have h3 : Δ * (t * r ^ 2) = ‖b - a‖ ^ 2 := by rw [htr, mul_div_cancel₀ _ hΔ.ne']
      rw [Complex.sub_re, h2, hLre, ← h3]; ring
    have h4 : |(Δ₁ - Δ) * (t * r ^ 2)| ≤ K * (R / s) * (4 * R ^ 2 / c₀) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ t * r ^ 2 by positivity)]
      exact mul_le_mul hΔd htr' (by positivity) (by positivity)
    have h5 : |t * e| ≤ K * (4 * R ^ 2 / c₀) * (2 * R / s) := by
      rw [abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left he ht.le).trans ?_
      rw [show t * (K * r ^ 3) = K * (t * r ^ 2) * r by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left htr' hK) hr (norm_nonneg _) (by positivity)
    rw [h1, abs_div, abs_neg, abs_two, div_le_iff₀ two_pos]
    refine (abs_add_le _ _).trans ((add_le_add h4 h5).trans_eq ?_)
    ring
  have him : |(F - L).im| ≤ 4 * K * R ^ 3 / c₀ / s := by
    have h1 : (F - L).im =
        -(t * (H - (H₂ - H₁) - Δ * conj (a / s) * ((b - a) / s)).im) := by
      have h6 : t * ((Δ : ℂ) * conj (a / s) * ((b - a) / s)).im = -(a * conj b).im := by
        have h2 : (Δ : ℂ) * conj (a / s) * ((b - a) / s) = conj a * (b - a) / t := by
          have h3 : (s : ℂ) ^ 2 = t * Δ := by exact_mod_cast hs2
          have h4 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
          have h5 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
          rw [map_div₀, Complex.conj_ofReal]
          field_simp
          linear_combination (-(conj a * (b - a))) * h3
        rw [h2, Complex.div_ofReal_im, mul_div_cancel₀ _ ht.ne']
        simp only [Complex.mul_im, Complex.conj_re, Complex.sub_im, Complex.conj_im,
          Complex.sub_re, neg_mul, mul_neg, neg_add_rev, neg_neg]
        ring
      have h7 : F.im = -(t * H.im) - t * H₁.im + t * H₂.im := by
        simp [hFdef, Complex.mul_im]
      have h8 : L.im = (a * conj b).im := by
        simp [hLdef, ← Complex.ofReal_pow]
      rw [Complex.sub_im, h7, h8]
      simp only [Complex.sub_im]
      linear_combination -h6
    rw [h1, abs_neg, abs_mul, abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans herr) ht.le).trans ?_
    have e1 : t * (4 * K * R ^ 3 / s ^ 3) = 4 * K * R ^ 3 / Δ / s := by
      rw [pow_succ s 2, hs2]; field_simp
    rw [e1]
    gcongr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hre him).trans_eq ?_)
  ring

/-- `ρ eᶠ` is close to `eᴸ` if `ρ` is close to `1`, `F` is close to `L` and `Re L ≤ 0`. -/
private theorem norm_mul_cexp_sub_cexp_le {F L : ℂ} {ρ δ₁ δ₂ : ℝ} (hρ : |ρ - 1| ≤ δ₁)
    (hL : L.re ≤ 0) (hFL : ‖F - L‖ ≤ δ₂) (h1 : δ₂ ≤ 1) :
    ‖(ρ : ℂ) * Complex.exp F - Complex.exp L‖ ≤ 3 * δ₁ + 2 * δ₂ := by
  have hL1 : ‖Complex.exp L‖ ≤ 1 := by rwa [Complex.norm_exp, Real.exp_le_one_iff]
  have hexp : ‖Complex.exp F - Complex.exp L‖ ≤ 2 * δ₂ := by
    have e1 : Complex.exp F - Complex.exp L = Complex.exp L * (Complex.exp (F - L) - 1) := by
      rw [mul_sub_one, ← Complex.exp_add, add_sub_cancel]
    rw [e1, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hL1).trans ?_
    exact (Complex.norm_exp_sub_one_le (hFL.trans h1)).trans (by linarith)
  have hF3 : ‖Complex.exp F‖ ≤ 3 := by
    have h := norm_le_norm_add_norm_sub' (Complex.exp F) (Complex.exp L)
    linarith
  have e1 : (ρ : ℂ) * Complex.exp F - Complex.exp L =
      ((ρ - 1 : ℝ) : ℂ) * Complex.exp F + (Complex.exp F - Complex.exp L) := by
    push_cast; ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ hexp)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 3]
  exact mul_le_mul hρ hF3 (norm_nonneg _) ((abs_nonneg _).trans hρ)

namespace IsAdmissible

/-- At the scale `δ = B/√t`, the error of the approximate kernel is small compared with `t`. -/
private theorem exists_norm_sub_le_mul (hQ : IsAdmissible Q) (B₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, B₀ ≤ B ∧ 0 < B ∧ ∀ᶠ t : ℝ in atTop, ∀ z ∈ droplet Q,
      2 * B ≤ √t * infDist z (droplet Q)ᶜ → ∀ w ∈ closedBall z (B / √t),
        ‖corrKernel Q t z w - approxKernel Q t z w‖ ≤ ε * t := by
  obtain ⟨A, c, C, -, hc, -, h⟩ := hQ.exists_norm_corrKernel_sub_approxKernel_le
  have hexp : Tendsto (fun B : ℝ ↦ C * Real.exp (-(c * B ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun B : ℝ ↦ c * B ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  obtain ⟨B, hBe, hB₀, hB1, hBA⟩ := ((hexp.eventually_le_const (half_pos hε)).and
    ((eventually_ge_atTop B₀).and ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_ge_atTop A)))).exists
  have hB : 0 < B := one_pos.trans_le hB1
  refine ⟨B, hB₀, hB, ?_⟩
  have hdiv : ∀ a : ℝ, Tendsto (fun t : ℝ ↦ a / √t) atTop (𝓝 0) := fun a ↦
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h1 : Tendsto (fun t : ℝ ↦ C * (B ^ 3 / √t)) atTop (𝓝 0) := by
    simpa using (hdiv (B ^ 3)).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℝ), (hdiv (B ^ 3)).eventually_le_const one_pos,
    h1.eventually_le_const (half_pos hε)] with t ht h3 hsmall z hz hzd w hw
  have ht0 : 0 < t := one_pos.trans_le ht
  have hst : (0 : ℝ) < √t := Real.sqrt_pos.2 ht0
  have hss : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have h2 : t * (B / √t) ^ 2 = B ^ 2 := by rw [div_pow, hss]; field_simp
  have h3' : t * (B / √t) ^ 3 = B ^ 3 / √t := by
    rw [div_pow, pow_succ (√t) 2, hss]; field_simp
  have hd : 2 * (B / √t) ≤ infDist z (droplet Q)ᶜ := by
    rw [mul_div_assoc', div_le_iff₀ hst, mul_comm (infDist _ _)]; exact hzd
  refine (h t ht (B / √t) (by positivity) (h2 ▸ hBA.trans (le_self_pow₀ hB1 two_ne_zero))
    (h3' ▸ h3) z hz hd w hw).trans ?_
  have e1 : t ^ 2 * (B / √t) ^ 3 = t * (B ^ 3 / √t) := by rw [← h3']; ring
  have e2 : c * t * (B / √t) ^ 2 = c * B ^ 2 := by rw [mul_assoc, h2]
  rw [e1, e2]
  calc C * (t * (B ^ 3 / √t) + t * Real.exp (-(c * B ^ 2)))
      = t * (C * (B ^ 3 / √t) + C * Real.exp (-(c * B ^ 2))) := by ring
    _ ≤ t * ε := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    _ = ε * t := mul_comm _ _

/-- **Lemma 7.4**: the correlation kernel is close to the approximate kernel on the discs of
radius `logScale n` around the points of the inner droplet. -/
theorem lemma7_4 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ z ∈ innerDroplet Q n, ∀ w ∈ ball z (logScale n),
      ‖corrKernel Q (n * ρ) z w - approxKernel Q (n * ρ) z w‖ ≤
        C * (n * ρ) ^ 2 * logScale n ^ 3 := by
  obtain ⟨A, c, C, -, hc, hC, h⟩ := hQ.exists_norm_corrKernel_sub_approxKernel_le
  refine ⟨2 * C, ?_⟩
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have h3 : Tendsto (fun n : ℕ ↦ n * ρ * logScale n ^ 3) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop (r := (1 / 12 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
      |>.comp hn).pow 6
    rw [zero_pow (by norm_num)] at h
    have h' := h.mul_const ρ
    rw [zero_mul] at h'
    refine squeeze_zero' ?_ ?_ h'
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have : (0 : ℝ) ≤ logScale n := by unfold logScale; positivity
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
      have h12 : ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 6 = √n := by
        rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow]
        norm_num
      have e : n * ρ * logScale n ^ 3 = Real.log n ^ 6 / √n * ρ := by
        have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
        rw [logScale]
        field_simp
        rw [hs]
        ring
      simp only [Function.comp_apply, div_pow, h12, e, le_refl]
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ 1 ≤ n * ρ ∧ A ≤ ρ * Real.log n ^ 4 ∧
      1 ≤ c * ρ * Real.log n ^ 3 ∧ 1 ≤ ρ * √n := by
    have h4 := (tendsto_pow_atTop (α := ℝ) (n := 4) (by norm_num)).comp hlog
    have h3' := (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).comp hlog
    filter_upwards [hlog.eventually_ge_atTop 1,
      (hn.atTop_mul_const hρ).eventually_ge_atTop 1,
      (h4.const_mul_atTop hρ).eventually_ge_atTop A,
      (h3'.const_mul_atTop (mul_pos hc hρ)).eventually_ge_atTop 1,
      ((Real.tendsto_sqrt_atTop.comp hn).const_mul_atTop hρ).eventually_ge_atTop 1]
      with n h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [h3.eventually_le_const one_pos, hlarge, eventually_ge_atTop 1]
    with n h3n ⟨hL, ht, hAn, hcn, hsn⟩ hn1 z hz w hw
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs0 : (0 : ℝ) < √n := Real.sqrt_pos.2 hn0
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hδ : 0 < logScale n := by
    unfold logScale
    exact div_pos (pow_pos (one_pos.trans_le hL) 2) hs0
  have h2 : n * ρ * logScale n ^ 2 = ρ * Real.log n ^ 4 := by
    rw [logScale, div_pow, hs]; field_simp
  refine (h _ ht _ hδ (h2 ▸ hAn) h3n z hz.1 hz.2 w (ball_subset_closedBall hw)).trans ?_
  have hexp : Real.exp (-(c * (n * ρ) * logScale n ^ 2)) ≤ (n : ℝ)⁻¹ := by
    have he : c * (n * ρ) * logScale n ^ 2 = c * ρ * Real.log n ^ 3 * Real.log n := by
      rw [mul_assoc c, h2]; ring
    rw [he, ← Real.exp_log (inv_pos.2 hn0), Real.log_inv]
    exact Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_left (by linarith) hcn))
  have hkey : n * ρ * Real.exp (-(c * (n * ρ) * logScale n ^ 2)) ≤
      (n * ρ) ^ 2 * logScale n ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_
    have e : (n * ρ) ^ 2 * logScale n ^ 3 = ρ * (ρ * √n) * Real.log n ^ 6 := by
      have hs4 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
        rw [show √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring, hs]
      rw [logScale]
      field_simp
      rw [hs4]
    rw [e, show (n : ℝ) * ρ * (n : ℝ)⁻¹ = ρ by field_simp]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
    exact le_mul_of_one_le_right hρ.le hsn
  calc C * ((n * ρ) ^ 2 * logScale n ^ 3 +
          n * ρ * Real.exp (-(c * (n * ρ) * logScale n ^ 2)))
      ≤ C * ((n * ρ) ^ 2 * logScale n ^ 3 + (n * ρ) ^ 2 * logScale n ^ 3) := by gcongr
    _ = 2 * C * (n * ρ) ^ 2 * logScale n ^ 3 := by ring

/-- The kernel on the diagonal and its size off the diagonal, if `√t dist(z, ℂ ∖ S)` is large. -/
theorem exists_asymptotics (hQ : IsAdmissible Q) {R η : ℝ} (hη : 0 < η) : ∃ M t₀ : ℝ,
    ∀ t ≥ t₀, ∀ z ∈ droplet Q, M ≤ √t * infDist z (droplet Q)ᶜ →
      ∀ w₁ ∈ closedBall z (R / √t), ∀ w₂ ∈ closedBall z (R / √t),
        |‖corrKernel Q t w₁ w₂‖ -
          t * lap Q z * Real.exp (-(t * lap Q z * dist w₁ w₂ ^ 2 / 2))| ≤ η * t := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, hK, -, hloc, htay⟩ := hQ.exists_local_bounds
  set R' : ℝ := max R 0
  obtain ⟨B, hBR, hB, happ⟩ := hQ.exists_norm_sub_le_mul (2 * R') (half_pos hη)
  refine ⟨2 * B + R', ?_⟩
  have hdiv : ∀ a : ℝ, Tendsto (fun t : ℝ ↦ a / √t) atTop (𝓝 0) := fun a ↦
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  -- the two error terms that come from moving the base point and from Taylor's formula
  have hmove : Tendsto (fun t : ℝ ↦ K * (R' / √t) * (1 + K * (2 * R') ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using ((hdiv R').const_mul K).mul_const (1 + K * (2 * R') ^ 2 / 2)
  have htayl : Tendsto (fun t : ℝ ↦ K * (Real.exp (K * (2 * R') ^ 3 / √t / 2) - 1)) atTop
      (𝓝 0) := by
    have h := ((hdiv (K * (2 * R') ^ 3)).div_const 2).rexp
    rw [zero_div, Real.exp_zero] at h
    simpa using (h.sub_const 1).const_mul K
  have key : ∀ᶠ t : ℝ in atTop, ∀ z ∈ droplet Q, 2 * B + R' ≤ √t * infDist z (droplet Q)ᶜ →
      ∀ w₁ ∈ closedBall z (R / √t), ∀ w₂ ∈ closedBall z (R / √t),
        |‖corrKernel Q t w₁ w₂‖ -
          t * lap Q z * Real.exp (-(t * lap Q z * dist w₁ w₂ ^ 2 / 2))| ≤ η * t := by
    filter_upwards [happ, eventually_ge_atTop (1 : ℝ),
      hmove.eventually_le_const (show 0 < η / 4 by positivity),
      htayl.eventually_le_const (show 0 < η / 4 by positivity),
      (hdiv R').eventually_le_const (lt_min hr₀ one_pos),
      (hdiv (2 * R')).eventually_le_const hr₀] with t happ ht hm htl hsmall hsmall2
      z hz hzd w₁ hw₁ w₂ hw₂
    have ht0 : 0 < t := one_pos.trans_le ht
    have hss : √t ^ 2 = t := Real.sq_sqrt ht0.le
    have hRR : R / √t ≤ R' / √t := by gcongr; exact le_max_left _ _
    have h1 : dist w₁ z ≤ R' / √t := (mem_closedBall.1 hw₁).trans hRR
    have h2 : dist w₂ z ≤ R' / √t := (mem_closedBall.1 hw₂).trans hRR
    have h12 : dist w₁ w₂ ≤ 2 * R' / √t := by
      refine (dist_triangle_right w₁ w₂ z).trans ((add_le_add h1 h2).trans_eq ?_)
      ring
    obtain ⟨hw₁S, hd1⟩ := mem_droplet_and_le_infDist ht0 hB hzd h1
    have hw₂B : w₂ ∈ closedBall w₁ (B / √t) := by
      rw [mem_closedBall, dist_comm]
      exact h12.trans (by gcongr)
    have happr := happ w₁ hw₁S hd1 w₂ hw₂B
    have hzn : z ∈ cthickening (2 * r₀) (droplet Q) := self_subset_cthickening _ hz
    have hw₁r : dist w₁ z ≤ r₀ := h1.trans (hsmall.trans (min_le_left _ _))
    have hΔz : 0 < lap Q z ∧ lap Q z ≤ K := by
      have h := hloc z (self_subset_thickening (by positivity) _ hz)
      exact ⟨hc₀.trans_le h.2.2.1, h.2.2.2⟩
    have hw₁n : w₁ ∈ thickening (4 * r₀) (droplet Q) :=
      mem_thickening_iff.2 ⟨z, hz, by linarith⟩
    have hΔ1 : 0 < lap Q w₁ ∧ lap Q w₁ ≤ K := by
      have h := hloc w₁ hw₁n
      exact ⟨hc₀.trans_le h.2.2.1, h.2.2.2⟩
    have hΔd : |lap Q w₁ - lap Q z| ≤ K * (R' / √t) :=
      (htay z hzn w₁ (mem_closedBall.2 hw₁r)).1.trans (mul_le_mul_of_nonneg_left h1 hK.le)
    have hrem := (htay w₁ (mem_cthickening_of_dist_le w₁ z _ _ hz (by
      exact hw₁r.trans (by linarith))) w₂ (mem_closedBall.2 (by
        rw [dist_comm]; exact h12.trans hsmall2))).2.2.1
    set r : ℝ := dist w₁ w₂ with hr
    have hr' : ‖w₂ - w₁‖ = r := by rw [hr, dist_comm, dist_eq_norm]
    have htr : t * r ^ 2 ≤ (2 * R') ^ 2 := by
      have h := pow_le_pow_left₀ dist_nonneg h12 2
      rw [div_pow, hss, ← hr, le_div_iff₀ ht0] at h
      linarith
    set e : ℝ := finitePart Q w₂ - finitePart Q w₁ - 2 * (holPart Q w₁ w₂).re -
      lap Q w₁ * ‖w₂ - w₁‖ ^ 2 with he
    have hte : |t * e / 2| ≤ K * (2 * R') ^ 3 / √t / 2 := by
      rw [abs_div, abs_two, abs_mul, abs_of_pos ht0]
      gcongr
      rw [dist_eq_norm] at hrem
      have h3 : ‖w₂ - w₁‖ ^ 3 ≤ (2 * R' / √t) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) (hr'.trans_le h12) 3
      refine (mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_left h3 hK.le))
        ht0.le).trans_eq ?_
      rw [div_pow, pow_succ (√t) 2, hss]
      field_simp
    -- the modulus of the approximate kernel
    have hmod : |‖approxKernel Q t w₁ w₂‖ - t * lap Q w₁ *
        Real.exp (-(t * lap Q w₁ * r ^ 2 / 2))| ≤ η / 4 * t := by
      rw [← hr']
      refine (abs_norm_approxKernel_sub_le (X := K * (2 * R') ^ 3 / √t / 2) ht0.le hΔ1.1.le hΔ1.2
        (by rw [he] at hte; exact hte)).trans ?_
      rw [mul_comm (η / 4)]
      exact mul_le_mul_of_nonneg_left htl ht0.le
    -- moving the base point
    have hbase : |t * lap Q w₁ * Real.exp (-(t * lap Q w₁ * r ^ 2 / 2)) -
        t * lap Q z * Real.exp (-(t * lap Q z * r ^ 2 / 2))| ≤ η / 4 * t := by
      refine (abs_gaussian_sub_le ht0.le hΔ1.1.le hΔz.1.le hΔz.2 hΔd htr).trans ?_
      rw [mul_comm (η / 4)]
      exact mul_le_mul_of_nonneg_left hm ht0.le
    have h3 := (abs_norm_sub_norm_le (corrKernel Q t w₁ w₂) (approxKernel Q t w₁ w₂)).trans happr
    have h4 := abs_sub_le ‖corrKernel Q t w₁ w₂‖ ‖approxKernel Q t w₁ w₂‖
      (t * lap Q z * Real.exp (-(t * lap Q z * r ^ 2 / 2)))
    have h5 := abs_sub_le ‖approxKernel Q t w₁ w₂‖
      (t * lap Q w₁ * Real.exp (-(t * lap Q w₁ * r ^ 2 / 2)))
      (t * lap Q z * Real.exp (-(t * lap Q z * r ^ 2 / 2)))
    linarith
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 key
  exact ⟨t₀, ht₀⟩

/-- The lower bound (7.2), if `√t dist(z, ℂ ∖ S)` is large. -/
theorem exists_le_norm_corrKernel_self (hQ : IsAdmissible Q) : ∃ c M t₀ : ℝ, 0 < c ∧
    ∀ t ≥ t₀, ∀ z ∈ droplet Q, M ≤ √t * infDist z (droplet Q)ᶜ →
      c * t ≤ ‖corrKernel Q t z z‖ := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, -, -, hloc, -⟩ := hQ.exists_local_bounds
  obtain ⟨M, t₀, h⟩ := hQ.exists_asymptotics (R := 0) (half_pos hc₀)
  refine ⟨c₀ / 2, M, max t₀ 0, half_pos hc₀, fun t ht z hz hzd ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hz0 : z ∈ closedBall z (0 / √t) := by simp
  have h1 := h t ((le_max_left _ _).trans ht) z hz hzd z hz0 z hz0
  have hΔ := (hloc z (self_subset_thickening (by positivity) _ hz)).2.2.1
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, neg_zero, Real.exp_zero, mul_one] at h1
  have h2 := (abs_le.1 h1).1
  nlinarith [mul_le_mul_of_nonneg_left hΔ ht0]

/-- Taylor's formula in the exponent of the approximate kernel at the points `z + a/s`, `z + b/s`,
`s = √(t ΔQ(z))`. -/
private theorem norm_kernel_exponent_sub_le {t c₀ K r₀ R : ℝ} {z a b : ℂ} (ht0 : 0 < t)
    (hc₀ : 0 < c₀) (hK : 0 < K) (hr₀ : 0 < r₀) (hR : 0 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hz : z ∈ droplet Q) (hΔ0 : c₀ ≤ lap Q z)
    (htay : ∀ z ∈ cthickening (2 * r₀) (droplet Q), ∀ w ∈ closedBall z r₀,
      |lap Q w - lap Q z| ≤ K * dist w z ∧ ‖holPart Q z w‖ ≤ K * dist w z ∧
      |finitePart Q w - finitePart Q z - 2 * (holPart Q z w).re - lap Q z * dist w z ^ 2| ≤
        K * dist w z ^ 3 ∧
      ‖dz (cplx (finitePart Q)) w - dz (cplx (finitePart Q)) z -
        dz (dz (cplx (finitePart Q))) z * (w - z) - lap Q z * conj (w - z)‖ ≤ K * dist w z ^ 2 ∧
      ‖dz (dz (cplx (finitePart Q))) w - dz (dz (cplx (finitePart Q))) z‖ ≤ K * dist w z)
    (hsm1 : R / √c₀ / √t ≤ r₀) (hsm2 : 2 * (R / √c₀) / √t ≤ r₀) :
    let s : ℝ := √(t * lap Q z)
    let w₁ : ℂ := z + a / s
    let w₂ : ℂ := z + b / s
    |lap Q w₁ - lap Q z| ≤ K * (R / s) ∧
      ‖t * conj ((finitePart Q w₁ : ℂ) + holPart Q w₁ w₂) -
          t * (finitePart Q w₁ + finitePart Q w₂) / 2 -
          Complex.I * (t * (holPart Q z w₁).im : ℝ) + Complex.I * (t * (holPart Q z w₂).im : ℝ) -
          (a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2)‖ ≤ 10 * K * R ^ 3 / c₀ / s := by
  intro s w₁ w₂
  set Δ : ℝ := lap Q z with hΔdef
  have hΔ : 0 < Δ := hc₀.trans_le hΔ0
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos ht0 hΔ)
  have hs2 : s ^ 2 = t * Δ := Real.sq_sqrt (mul_pos ht0 hΔ).le
  have hRs : R / s ≤ R / √c₀ / √t := by
    rw [div_div, ← Real.sqrt_mul hc₀.le]
    refine div_le_div_of_nonneg_left hR (Real.sqrt_pos.2 (mul_pos hc₀ ht0)) ?_
    change √(c₀ * t) ≤ √(t * Δ)
    rw [mul_comm]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΔ0 ht0.le)
  have hu : ‖w₁ - z‖ ≤ R / s := by
    rw [show w₁ - z = a / s from add_sub_cancel_left _ _, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hs0.le]
    gcongr
  have huv : w₂ - w₁ = (b - a) / s := by
    change z + b / s - (z + a / s) = _
    ring
  have hr : ‖w₂ - w₁‖ ≤ 2 * R / s := by
    rw [huv, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith)
  have hzc : z ∈ cthickening (2 * r₀) (droplet Q) := self_subset_cthickening _ hz
  have hw₁r : w₁ ∈ closedBall z r₀ := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hu.trans hRs).trans hsm1
  have hw₁c : w₁ ∈ cthickening (2 * r₀) (droplet Q) :=
    mem_cthickening_of_dist_le w₁ z _ _ hz ((mem_closedBall.1 hw₁r).trans (by linarith))
  have h12 : w₂ ∈ closedBall w₁ r₀ := by
    rw [mem_closedBall, dist_eq_norm]
    refine (hr.trans ?_).trans hsm2
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hRs zero_le_two
  have hT1 := htay z hzc w₁ hw₁r
  have hT2 := (htay w₁ hw₁c w₂ h12).2.2.1
  have hΔd : |lap Q w₁ - Δ| ≤ K * (R / s) := by
    refine hT1.1.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    rwa [dist_eq_norm]
  refine ⟨hΔd, ?_⟩
  have he : |finitePart Q w₂ - finitePart Q w₁ - 2 * (holPart Q w₁ w₂).re -
      lap Q w₁ * ‖(b - a) / s‖ ^ 2| ≤ K * ‖(b - a) / s‖ ^ 3 := by
    rw [← huv]; rwa [dist_eq_norm] at hT2
  have herr : ‖holPart Q w₁ w₂ - (holPart Q z w₂ - holPart Q z w₁) -
      Δ * conj (a / s) * ((b - a) / s)‖ ≤ 4 * K * R ^ 3 / s ^ 3 := by
    have h1 := hT1.2.2.2.1
    have h2 := hT1.2.2.2.2
    rw [dist_eq_norm, ← hΔdef] at h1
    rw [dist_eq_norm] at h2
    have h := norm_holPart_sub_le (x := w₂) hK.le hu hr h1 h2
    rw [← hΔdef, huv, show w₁ - z = a / s from add_sub_cancel_left _ _] at h
    exact h.trans_eq (by ring)
  exact norm_exponent_sub_le ht0 hs0 hs2 hc₀ hΔ0 hK.le hR ha hb hΔd he herr

/-- The entries of the rescaled kernel matrix, up to the unimodular factors
`e^{it Im H_ζ(ζ + a/s)}`, converge to the Ginibre kernel, uniformly for bounded `a`, `b`. -/
private theorem eventually_norm_rescaled_sub_lt (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ)
    {ζ : ℕ → ℂ} (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) {R η : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R →
      ‖Complex.exp (-(Complex.I * (n * ρ * (holPart Q (ζ n)
            (ζ n + a / √(n * ρ * lap Q (ζ n)))).im : ℝ))) *
          (((n * ρ * lap Q (ζ n) : ℝ) : ℂ)⁻¹ *
            corrKernel Q (n * ρ) (ζ n + a / √(n * ρ * lap Q (ζ n)))
              (ζ n + b / √(n * ρ * lap Q (ζ n)))) *
          Complex.exp (Complex.I * (n * ρ * (holPart Q (ζ n)
            (ζ n + b / √(n * ρ * lap Q (ζ n)))).im : ℝ)) -
        Complex.exp (a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2)‖ < η := by
  obtain ⟨r₀, c₀, K, hr₀, -, hc₀, hK, -, hloc, htay⟩ := hQ.exists_local_bounds
  set R₁ : ℝ := R / √c₀ with hR₁
  obtain ⟨B, hBR, hB, happ⟩ := hQ.exists_norm_sub_le_mul (2 * R₁)
    (show 0 < c₀ * η / 4 by positivity)
  set P : ℝ := 10 * K * R ^ 3 / c₀
  have hP0 : 0 ≤ P := by positivity
  have hdiv : ∀ a : ℝ, Tendsto (fun t : ℝ ↦ a / √t) atTop (𝓝 0) := fun a ↦
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have htn : Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hρ
  have hσ : ∀ a : ℝ, Tendsto (fun n : ℕ ↦ a / √(c₀ * (n * ρ))) atTop (𝓝 0) := fun a ↦
    (hdiv a).comp (htn.const_mul_atTop hc₀)
  have hfar : ∀ᶠ n : ℕ in atTop, 2 * B + R₁ ≤ √(n * ρ) * infDist (ζ n) (droplet Q)ᶜ := by
    filter_upwards [(hd.const_mul_atTop (Real.sqrt_pos.2 hρ)).eventually_ge_atTop (2 * B + R₁)]
      with n hn
    rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_comm (√(n : ℝ)), mul_assoc]
    exact hn
  filter_upwards [hζ, hfar, htn.eventually happ, htn.eventually_ge_atTop 1,
    htn.eventually ((hdiv R₁).eventually_le_const hr₀),
    htn.eventually ((hdiv (2 * R₁)).eventually_le_const hr₀),
    (hσ P).eventually_le_const one_pos,
    (hσ (3 * (K * R / c₀) + 2 * P)).eventually_le_const (show 0 < η / 4 by positivity)]
    with n hz hzd happ ht hsm1 hsm2 hF1 hF2 a b ha hb
  set t : ℝ := n * ρ
  set z : ℂ := ζ n
  set Δ : ℝ := lap Q z with hΔdef
  set s : ℝ := √(t * Δ) with hsdef
  set w₁ : ℂ := z + a / s with hw₁
  set w₂ : ℂ := z + b / s with hw₂
  have ht0 : 0 < t := one_pos.trans_le ht
  have hΔ0 : c₀ ≤ Δ := (hloc z (self_subset_thickening (by positivity) _ hz)).2.2.1
  have hΔ : 0 < Δ := hc₀.trans_le hΔ0
  set σ : ℝ := √(c₀ * t) with hσdef
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (mul_pos hc₀ ht0)
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos ht0 hΔ)
  have hσs : σ ≤ s := by
    rw [hσdef, hsdef, mul_comm]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΔ0 ht0.le)
  have hRs : R / s ≤ R₁ / √t := by
    rw [hR₁, div_div, ← Real.sqrt_mul hc₀.le]
    exact div_le_div_of_nonneg_left hR (Real.sqrt_pos.2 (mul_pos hc₀ ht0)) hσs
  have hu : ‖w₁ - z‖ ≤ R / s := by
    rw [hw₁, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    gcongr
  have huv : w₂ - w₁ = (b - a) / s := by rw [hw₁, hw₂]; ring
  have hr : ‖w₂ - w₁‖ ≤ 2 * R / s := by
    rw [huv, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith)
  have hu₁ : dist w₁ z ≤ R₁ / √t := by rw [dist_eq_norm]; exact hu.trans hRs
  have h12 : dist w₂ w₁ ≤ 2 * R₁ / √t := by
    rw [dist_eq_norm, mul_div_assoc]
    rw [mul_div_assoc] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left hRs zero_le_two)
  obtain ⟨hw₁S, hd1⟩ := mem_droplet_and_le_infDist ht0 hB hzd hu₁
  have hker := happ w₁ hw₁S hd1 w₂ (by
    rw [mem_closedBall]
    exact h12.trans (by gcongr))
  -- Taylor's formula
  obtain ⟨hΔd, hexp⟩ := norm_kernel_exponent_sub_le ht0 hc₀ hK hr₀ hR ha hb hz hΔ0 htay hsm1 hsm2
  rw [← hΔdef, ← hsdef, ← hw₁] at hΔd
  rw [← hΔdef, ← hsdef, ← hw₁, ← hw₂] at hexp
  set Δ₁ : ℝ := lap Q w₁
  set θa : ℝ := t * (holPart Q z w₁).im
  set θb : ℝ := t * (holPart Q z w₂).im
  set E : ℂ := t * conj ((finitePart Q w₁ : ℂ) + holPart Q w₁ w₂) -
    t * (finitePart Q w₁ + finitePart Q w₂) / 2
  set F : ℂ := E - Complex.I * θa + Complex.I * θb
  set L : ℂ := a * conj b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 with hLdef
  have hFL : ‖F - L‖ ≤ P / σ :=
    hexp.trans (div_le_div_of_nonneg_left hP0 hσ0 hσs)
  -- conclusion
  have hLre : L.re ≤ 0 := by
    rw [hLdef, re_ginibre_exponent, neg_nonpos]; positivity
  have hmain : ‖((Δ₁ / Δ : ℝ) : ℂ) * Complex.exp F - Complex.exp L‖ ≤ η / 4 := by
    have h1 : |Δ₁ / Δ - 1| ≤ K * R / c₀ / σ := by
      rw [div_sub_one hΔ.ne', abs_div, abs_of_pos hΔ]
      refine (div_le_div₀ (by positivity) hΔd hc₀ hΔ0).trans ?_
      rw [show K * (R / s) / c₀ = K * R / c₀ / s by ring]
      exact div_le_div_of_nonneg_left (by positivity) hσ0 hσs
    refine (norm_mul_cexp_sub_cexp_le h1 hLre hFL hF1).trans (le_trans (le_of_eq ?_) hF2)
    ring
  exact norm_unimodular_mul_sub_lt ht0 hc₀ hΔ0 hη hker hmain

/-- **Lemma 8.1** for potentials of class `C³`: the rescaled kernels, up to factors of modulus
one that cancel in the determinants, converge to the kernel `e^{ζη̄ - |ζ|²/2 - |η|²/2}`. The scale
contains the factor `ΔQ(zₙ)`, which is `1` for the Ginibre potential. -/
theorem lemma8_1 (hQ : IsAdmissible Q) {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℕ → ℂ}
    (hζ : ∀ᶠ n in atTop, ζ n ∈ droplet Q)
    (hd : Tendsto (fun n : ℕ ↦ √n * infDist (ζ n) (droplet Q)ᶜ) atTop atTop) (k : ℕ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (a : Fin k → ℂ) ↦ ((n * ρ * lap Q (ζ n) : ℝ) : ℂ)⁻¹ ^ k *
        (Matrix.of fun i j ↦ corrKernel Q (n * ρ) (ζ n + a i / √(n * ρ * lap Q (ζ n)))
          (ζ n + a j / √(n * ρ * lap Q (ζ n)))).det)
      (fun a ↦ (Matrix.of fun i j ↦
        Complex.exp (a i * conj (a j) - ‖a i‖ ^ 2 / 2 - ‖a j‖ ^ 2 / 2)).det) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro S hS
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  set G : (Fin k → ℂ) → Fin k → Fin k → ℂ := fun a i j ↦
    Complex.exp (a i * conj (a j) - ‖a i‖ ^ 2 / 2 - ‖a j‖ ^ 2 / 2)
  have hGc : Continuous G := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fun_prop
  have hdet : Continuous fun M : Fin k → Fin k → ℂ ↦ (Matrix.of M).det :=
    Continuous.matrix_det continuous_id
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hunif := (hS.image hGc).uniformContinuousAt_of_continuousAt
    (fun M : Fin k → Fin k → ℂ ↦ (Matrix.of M).det) (fun M _ ↦ hdet.continuousAt)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨η, hη, hηε⟩ := Metric.mem_uniformity_dist.1 hunif
  filter_upwards [hQ.eventually_norm_rescaled_sub_lt hρ hζ hd (le_max_right R 0) hη]
    with n hn a ha
  set c : ℂ := ((n * ρ * lap Q (ζ n) : ℝ) : ℂ)
  set w : Fin k → ℂ := fun i ↦ ζ n + a i / √(n * ρ * lap Q (ζ n))
  set θ : Fin k → ℝ := fun i ↦ n * ρ * (holPart Q (ζ n) (w i)).im
  set N : Fin k → Fin k → ℂ := fun i j ↦ Complex.exp (-(Complex.I * θ i)) *
    (c⁻¹ * corrKernel Q (n * ρ) (w i) (w j)) * Complex.exp (Complex.I * θ j) with hN
  have hdetN : c⁻¹ ^ k * (Matrix.of fun i j ↦ corrKernel Q (n * ρ) (w i) (w j)).det =
      (Matrix.of N).det := by
    have e : Matrix.of N = Matrix.diagonal (fun i ↦ Complex.exp (-(Complex.I * θ i))) *
        (c⁻¹ • Matrix.of fun i j ↦ corrKernel Q (n * ρ) (w i) (w j)) *
          Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * θ i)) := by
      ext i j
      simp [hN, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h1 : (∏ i, Complex.exp (-(Complex.I * θ i))) * ∏ i, Complex.exp (Complex.I * θ i) =
        1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Matrix.det_smul, Fintype.card_fin, mul_right_comm, h1, one_mul]
  have hclose : dist (G a) N < η := by
    have haR : ∀ i, ‖a i‖ ≤ max R 0 := fun i ↦
      (norm_le_pi_norm a i).trans ((hR a ha).trans (le_max_left _ _))
    refine (dist_pi_lt_iff hη).2 fun i ↦ (dist_pi_lt_iff hη).2 fun j ↦ ?_
    rw [dist_comm, dist_eq_norm]
    exact hn (a i) (a j) (haR i) (haR j)
  have h := hηε hclose (mem_image_of_mem G ha)
  rw [hdetN]
  exact h

end IsAdmissible

end WeightedFekete

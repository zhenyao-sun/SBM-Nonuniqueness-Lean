import SBM.HeatKernelEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set

namespace SBM

/-- Squared spatial kernel increments are integrable at every positive lag. -/
theorem integrable_sq_heatKernel_space_increment {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    Integrable (fun z => (heatKernel r (x - z) - heatKernel r (y - z)) ^ 2) := by
  have hsym (z : ℝ) : heatKernel r (y - z) = heatKernel r (z - y) := by
    rw [show z - y = -(y - z) by ring, heatKernel_neg]
  have hxy : Integrable (fun z => heatKernel r (x - z) * heatKernel r (y - z)) := by
    simp_rw [hsym]
    exact integrable_heatKernel_mul_heatKernel hr hr x y
  have hs (c : ℝ) : Integrable (fun z => heatKernel r (c - z) ^ 2) := by
    simpa only [show ∀ z, heatKernel r (z - c) = heatKernel r (c - z) from
      fun z => by rw [show z - c = -(c - z) by ring, heatKernel_neg], ← pow_two] using
      integrable_heatKernel_mul_heatKernel hr hr c c
  have he (z : ℝ) : (heatKernel r (x - z) - heatKernel r (y - z)) ^ 2 =
      (heatKernel r (x - z) ^ 2 + heatKernel r (y - z) ^ 2) -
        2 * (heatKernel r (x - z) * heatKernel r (y - z)) := by ring
  simp_rw [he]
  exact ((hs x).add (hs y)).sub (hxy.const_mul 2)

/-- The exact squared spatial distance follows by Gaussian convolution. -/
theorem integral_sq_heatKernel_space_increment_eq {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    (∫ z, (heatKernel r (x - z) - heatKernel r (y - z)) ^ 2) =
      2 * (heatKernel (2 * r) 0 - heatKernel (2 * r) (x - y)) := by
  have hsym (c z : ℝ) : heatKernel r (z - c) = heatKernel r (c - z) := by
    rw [show z - c = -(c - z) by ring, heatKernel_neg]
  have hs (c : ℝ) : Integrable (fun z => heatKernel r (c - z) ^ 2) := by
    simpa only [hsym, ← pow_two] using integrable_heatKernel_mul_heatKernel hr hr c c
  have hxy : Integrable (fun z => heatKernel r (x - z) * heatKernel r (y - z)) := by
    simpa only [hsym] using integrable_heatKernel_mul_heatKernel hr hr x y
  have hcross : (∫ z, heatKernel r (x - z) * heatKernel r (y - z)) =
      heatKernel (2 * r) (x - y) := by
    simpa only [hsym, two_mul] using integral_heatKernel_mul_heatKernel hr hr x y
  have hpoint (z : ℝ) : (heatKernel r (x - z) - heatKernel r (y - z)) ^ 2 =
      (heatKernel r (x - z) ^ 2 + heatKernel r (y - z) ^ 2) -
        2 * (heatKernel r (x - z) * heatKernel r (y - z)) := by ring
  simp_rw [hpoint]
  have hi := integral_sub ((hs x).add (hs y)) (hxy.const_mul 2)
  simp only [Pi.add_apply] at hi
  rw [hi, integral_add (hs x) (hs y),
    integral_const_mul, integral_sq_heatKernel_sub hr, integral_sq_heatKernel_sub hr, hcross]
  ring

/-- The exact short-lag and small-displacement regimes for the spatial
squared increment in the tightness argument. -/
theorem integral_sq_heatKernel_space_increment_le {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    (∫ z, (heatKernel r (x - z) - heatKernel r (y - z)) ^ 2) ≤
      (Real.sqrt Real.pi)⁻¹ *
        min ((Real.sqrt r)⁻¹) ((x - y) ^ 2 / (r * Real.sqrt r)) := by
  let b := (x - y) ^ 2 / (4 * r)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have he : heatKernel (2 * r) (x - y) = heatKernel (2 * r) 0 * Real.exp (-b) := by
    simp only [heatKernel, if_pos (show 0 < 2 * r by positivity), zero_pow (by decide : 2 ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one]
    congr 2
    dsimp [b]
    ring
  have hnorm : 2 * heatKernel (2 * r) 0 =
      (Real.sqrt Real.pi)⁻¹ * (Real.sqrt r)⁻¹ := by
    simp only [heatKernel, if_pos (show 0 < 2 * r by positivity), zero_pow (by decide : 2 ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [show 2 * Real.pi * (2 * r) = (2 ^ 2 : ℝ) * (Real.pi * r) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul Real.pi_nonneg, mul_inv_rev, mul_inv_rev]
    ring
  rw [integral_sq_heatKernel_space_increment_eq hr, he]
  rw [show 2 * (heatKernel (2 * r) 0 - heatKernel (2 * r) 0 * Real.exp (-b)) =
    (2 * heatKernel (2 * r) 0) * (1 - Real.exp (-b)) by ring,
    hnorm, mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · refine mul_le_of_le_one_right (by positivity) ?_
    linarith [Real.exp_pos (-b)]
  · calc
      _ ≤ (Real.sqrt Real.pi)⁻¹ * (Real.sqrt r)⁻¹ * b :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-b)]) (by positivity)
      _ ≤ (Real.sqrt Real.pi)⁻¹ * ((x - y) ^ 2 / (r * Real.sqrt r)) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [b]
        calc
          _ ≤ (Real.sqrt r)⁻¹ * ((x - y) ^ 2 / r) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (sq_nonneg (x - y)) hr (by linarith)) (by positivity)
          _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring

private theorem hasDerivAt_inverseSqrtPower {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) r := by
  convert Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hr.ne') using 1
  norm_num

private theorem hasDerivAt_inverseSqrtSlope {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
      ((3 / 4 : ℝ) * r ^ (-(5 / 2 : ℝ))) r := by
  have h := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hr.ne')
  convert h.const_mul (-(1 / 2 : ℝ)) using 1
  norm_num
  ring

private theorem inverseSqrt_secondDifference_le {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) :
    r ^ (-(1 / 2 : ℝ)) + (r + h) ^ (-(1 / 2 : ℝ)) -
        2 * (r + h / 2) ^ (-(1 / 2 : ℝ)) ≤ h ^ 2 * r ^ (-(5 / 2 : ℝ)) := by
  let F (t : ℝ) := t ^ (-(1 / 2 : ℝ))
  let F₁ (t : ℝ) := -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))
  let A := (3 / 4 : ℝ) * r ^ (-(5 / 2 : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hslope (u v : ℝ) (hu : r ≤ u) (huv : u ≤ v) :
      |F₁ v - F₁ u| ≤ A * (v - u) := by
    have hd (t : ℝ) (ht : t ∈ Icc u v) :=
      hasDerivAt_inverseSqrtSlope (hr.trans_le (hu.trans ht.1))
    have hnorm (t : ℝ) (ht : t ∈ Ico u v) :
        ‖(3 / 4 : ℝ) * t ^ (-(5 / 2 : ℝ))‖ ≤ A := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (hr.trans_le (hu.trans ht.1)).le _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr (hu.trans ht.1) (by norm_num)) (by norm_num)
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t ht => (hd t ht).hasDerivWithinAt) hnorm v ⟨huv, le_rfl⟩
  let Q (t : ℝ) := F (r + h / 2 + t) - F (r + t)
  have hQ (t : ℝ) (ht : t ∈ Icc 0 (h / 2)) :
      HasDerivAt Q (F₁ (r + h / 2 + t) - F₁ (r + t)) t := by
    have h₁ := (hasDerivAt_inverseSqrtPower (r := r + h / 2 + t) (by linarith [ht.1])).comp t
      ((hasDerivAt_id t).const_add (r + h / 2))
    have h₂ := (hasDerivAt_inverseSqrtPower (r := r + t) (by linarith [ht.1])).comp t
      ((hasDerivAt_id t).const_add r)
    simpa only [Q, F, F₁, Function.comp_apply, mul_one] using h₁.sub h₂
  have hnorm (t : ℝ) (ht : t ∈ Ico 0 (h / 2)) :
      ‖F₁ (r + h / 2 + t) - F₁ (r + t)‖ ≤ A * (h / 2) := by
    have hh := hslope (r + t) (r + h / 2 + t) (by linarith [ht.1]) (by linarith)
    rw [show r + h / 2 + t - (r + t) = h / 2 by ring] at hh
    simpa only [Real.norm_eq_abs] using hh
  have hbound : |Q (h / 2) - Q 0| ≤ A * (h / 2) * (h / 2) := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := h / 2) (f := Q)
        (fun t ht => (hQ t ht).hasDerivWithinAt) hnorm (h / 2) ⟨by positivity, le_rfl⟩
  have heq : Q (h / 2) - Q 0 =
      r ^ (-(1 / 2 : ℝ)) + (r + h) ^ (-(1 / 2 : ℝ)) -
        2 * (r + h / 2) ^ (-(1 / 2 : ℝ)) := by
    simp only [Q, F, add_zero, show r + h / 2 + h / 2 = r + h by ring]
    ring
  rw [← heq]
  calc
    _ ≤ |Q (h / 2) - Q 0| := le_abs_self _
    _ ≤ A * (h / 2) * (h / 2) := hbound
    _ ≤ h ^ 2 * r ^ (-(5 / 2 : ℝ)) := by
      dsimp [A]
      nlinarith [mul_nonneg (sq_nonneg h) (Real.rpow_nonneg hr.le (-(5 / 2 : ℝ)))]

private theorem heatKernel_two_zero_rpow {r : ℝ} (hr : 0 < r) :
    heatKernel (2 * r) 0 = (2 * Real.sqrt Real.pi)⁻¹ * r ^ (-(1 / 2 : ℝ)) := by
  simp only [heatKernel, if_pos (show 0 < 2 * r by positivity), zero_pow (by decide : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [show 2 * Real.pi * (2 * r) = (2 ^ 2 : ℝ) * (Real.pi * r) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul Real.pi_nonneg, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  rw [← mul_assoc, mul_inv_rev]
  ring

/-- Temporal squared kernel increments have the exact powers used in
the archived tightness proof, including the quadratic small-step bound. -/
theorem integral_sq_heatKernel_time_increment_le {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) (x : ℝ) :
    (∫ z, (heatKernel r (x - z) - heatKernel (r + h) (x - z)) ^ 2) ≤
      (Real.sqrt Real.pi)⁻¹ * min (r ^ (-(1 / 2 : ℝ))) (h ^ 2 * r ^ (-(5 / 2 : ℝ))) := by
  let B := (2 * Real.sqrt Real.pi)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB2 : 2 * B = (Real.sqrt Real.pi)⁻¹ := by dsimp [B]; rw [mul_inv_rev]; ring
  have hMid : 0 < r + h / 2 := by positivity
  rw [integral_sq_sub_heatKernel_sub hr (by positivity),
    show r + (r + h) = 2 * (r + h / 2) by ring,
    heatKernel_two_zero_rpow hr, heatKernel_two_zero_rpow hMid,
    heatKernel_two_zero_rpow (show 0 < r + h by positivity)]
  change B * r ^ (-(1 / 2 : ℝ)) - 2 * (B * (r + h / 2) ^ (-(1 / 2 : ℝ))) +
      B * (r + h) ^ (-(1 / 2 : ℝ)) ≤ _
  rw [← hB2, mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have hneg : 0 ≤ B * (r + h / 2) ^ (-(1 / 2 : ℝ)) := by positivity
    have hmono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr (show r ≤ r + h by linarith) (by norm_num : -(1 / 2 : ℝ) ≤ 0)) hB
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left (inverseSqrt_secondDifference_le hr hh) hB
    have h₂ : 0 ≤ B * (h ^ 2 * r ^ (-(5 / 2 : ℝ))) := by positivity
    linarith

end SBM

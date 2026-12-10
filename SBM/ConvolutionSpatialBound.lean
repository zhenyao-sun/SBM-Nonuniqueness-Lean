import SBM.ConvolutionIncrements
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set

namespace SBM

private theorem integrableOn_invSqrt_Ioo {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun r => (Real.sqrt r)⁻¹) (Ioo 0 t) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (show -1 < (-(1 / 2) : ℝ) by norm_num))
  refine hi.congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
  dsimp only
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hr.1.le]

private theorem integralOn_invSqrt_Ioc {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in Ioc 0 t, (Real.sqrt r)⁻¹) = 2 * Real.sqrt t := by
  rw [integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ r in Ioo 0 t, r ^ (-(1 / 2) : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hr.1.le]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
        integral_rpow (Or.inl (by norm_num : -1 < (-(1 / 2) : ℝ))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
      ring

private theorem invSqrt_div_eq_rpow {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r)⁻¹ / r = r ^ (-(3 / 2) : ℝ) := by
  have hinv : r⁻¹ = r ^ (-1 : ℝ) := by rw [Real.rpow_neg hr.le, Real.rpow_one]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le, div_eq_mul_inv, hinv, ← Real.rpow_add hr]
  norm_num

/-- The integrated Gaussian loss for a spatial shift is bounded by a
constant times the square root of its dimensionless cutoff. -/
private theorem integral_spatialLoss_le {t δ : ℝ} (hδ : 0 < δ) :
    (∫ r in Ioo 0 t, (Real.sqrt r)⁻¹ * (1 - Real.exp (-δ / r))) ≤ 4 * Real.sqrt δ := by
  let near (r : ℝ) := (Ioc 0 δ).indicator (fun r => (Real.sqrt r)⁻¹) r
  let far (r : ℝ) := (Ioi δ).indicator (fun r => δ * r ^ (-(3 / 2) : ℝ)) r
  let loss (r : ℝ) := (Ioo 0 t).indicator (fun r => (Real.sqrt r)⁻¹ * (1 - Real.exp (-δ / r))) r
  have hnear : Integrable near := (integrable_indicator_iff measurableSet_Ioc).mpr (by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_invSqrt_Ioo hδ.le)
  have hfar : Integrable far := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) hδ).const_mul _)
  have hnearn (r : ℝ) : 0 ≤ near r := indicator_nonneg (fun _ _ => by positivity) _
  have hfarn (r : ℝ) : 0 ≤ far r := indicator_nonneg (fun r hr => by
    have hpos : 0 < r := hδ.trans hr
    exact mul_nonneg hδ.le (Real.rpow_nonneg hpos.le _)) _
  have hlossn (r : ℝ) : 0 ≤ loss r := indicator_nonneg (fun r hr => by
    have hexp : Real.exp (-δ / r) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hr.1.le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hexp)) _
  have hbound (r : ℝ) : loss r ≤ near r + far r := by
    by_cases hr : r ∈ Ioo 0 t
    · simp only [loss, indicator_of_mem hr]
      by_cases hrd : r ≤ δ
      · simp only [near, indicator_of_mem (show r ∈ Ioc 0 δ from ⟨hr.1, hrd⟩)]
        have hx : 1 - Real.exp (-δ / r) ≤ 1 := by linarith [Real.exp_pos (-δ / r)]
        exact ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (mul_one _)).trans
          (le_add_of_nonneg_right (hfarn r))
      · have hlt : δ < r := lt_of_not_ge hrd
        simp only [far, indicator_of_mem (show r ∈ Ioi δ from hlt)]
        have hx : 1 - Real.exp (-δ / r) ≤ δ / r := by
          have h := Real.add_one_le_exp (-(δ / r))
          have he : 1 - δ / r ≤ Real.exp (-(δ / r)) := by
            convert h using 1; ring
          rw [neg_div]
          exact sub_le_comm.mp he
        calc
          _ ≤ (Real.sqrt r)⁻¹ * (δ / r) := mul_le_mul_of_nonneg_left hx (by positivity)
          _ = δ * r ^ (-(3 / 2) : ℝ) := by rw [← invSqrt_div_eq_rpow hr.1]; ring
          _ ≤ _ := le_add_of_nonneg_left (hnearn r)
    · simp only [loss, indicator_of_notMem hr]
      exact add_nonneg (hnearn r) (hfarn r)
  have hL : Integrable loss := (hnear.add hfar).mono'
    ((Measurable.indicator (by fun_prop) measurableSet_Ioo).aestronglyMeasurable)
    (ae_of_all _ (fun r => by rw [Real.norm_of_nonneg (hlossn r)]; exact hbound r))
  have hN : (∫ r, near r) = 2 * Real.sqrt δ := by
    simp only [near, integral_indicator measurableSet_Ioc, integralOn_invSqrt_Ioc hδ.le]
  have hF : (∫ r, far r) = 2 * Real.sqrt δ := by
    simp only [far, integral_indicator measurableSet_Ioi]
    rw [integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) hδ,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hδ.le, ← Real.sqrt_eq_rpow]
    have hsq := Real.sq_sqrt hδ.le
    field_simp [Real.sqrt_ne_zero'.mpr hδ]
    nlinarith
  calc
    _ = ∫ r, loss r := (integral_indicator measurableSet_Ioo).symm
    _ ≤ ∫ r, (near r + far r) := integral_mono hL (hnear.add hfar) hbound
    _ = _ := by rw [integral_add hnear hfar, hN, hF]; ring

private theorem spatial_sq_heatKernel_difference {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    (∫ z, (heatKernel r (x - z) - heatKernel r (y - z)) ^ 2) =
      2 * (heatKernel (r + r) 0 - heatKernel (r + r) (x - y)) := by
  have hsym (a z : ℝ) : heatKernel r (a - z) = heatKernel r (z - a) := by
    rw [show z - a = -(a - z) by ring, heatKernel_neg]
  have hi (a b : ℝ) : Integrable (fun z => heatKernel r (a - z) * heatKernel r (b - z)) := by
    simpa only [hsym b] using integrable_heatKernel_mul_heatKernel hr hr a b
  have hx : Integrable (fun z => heatKernel r (x - z) ^ 2) := by simpa only [pow_two] using hi x x
  have hy : Integrable (fun z => heatKernel r (y - z) ^ 2) := by simpa only [pow_two] using hi y y
  have hcross : (∫ z, heatKernel r (x - z) * heatKernel r (y - z)) =
      heatKernel (r + r) (x - y) := by
    simp_rw [hsym y]
    exact integral_heatKernel_mul_heatKernel hr hr x y
  have hpoint (z : ℝ) :
      (heatKernel r (x - z) - heatKernel r (y - z)) ^ 2 =
        (heatKernel r (x - z) ^ 2 + heatKernel r (y - z) ^ 2) -
          2 * (heatKernel r (x - z) * heatKernel r (y - z)) := by ring
  simp_rw [hpoint]
  have hsplit := integral_sub (hx.add hy) ((hi x y).const_mul 2)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add hx hy, integral_const_mul, hcross, integral_sq_heatKernel_sub hr,
    integral_sq_heatKernel_sub hr, two_mul r]
  ring

private theorem heatKernel_spatialLoss {r : ℝ} (hr : 0 < r) (d : ℝ) :
    2 * (heatKernel (r + r) 0 - heatKernel (r + r) d) =
      (Real.sqrt Real.pi)⁻¹ * ((Real.sqrt r)⁻¹ * (1 - Real.exp (-(d ^ 2 / 4) / r))) := by
  have hp : 0 < r + r := add_pos hr hr
  simp only [heatKernel, if_pos hp, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, Real.exp_zero, mul_one]
  rw [show 2 * Real.pi * (r + r) = (4 * Real.pi) * r by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by
      convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1; norm_num,
    mul_inv_rev, mul_inv_rev,
    show -(d ^ 2) / (2 * (r + r)) = -(d ^ 2 / 4) / r by field_simp [hr.ne']; ring]
  ring

private theorem integral_sq_convolutionKernel_space_slice {t x y s : ℝ} :
    (∫ z, (convolutionKernel t x (s, z) - convolutionKernel t y (s, z)) ^ 2) =
      (Ioo 0 t).indicator (fun s =>
        2 * (heatKernel (t - s + (t - s)) 0 - heatKernel (t - s + (t - s)) (x - y))) s := by
  by_cases hs : s ∈ Ioo 0 t
  · simp only [convolutionKernel, if_pos (show 0 < s ∧ s < t from hs), indicator_of_mem hs]
    exact spatial_sq_heatKernel_difference (sub_pos.mpr hs.2) x y
  · simp [convolutionKernel, show ¬(0 < s ∧ s < t) from hs]

/-- The squared space-time distance between heat kernels based at a common
time is bounded linearly in their spatial separation. -/
theorem integral_sq_sub_convolutionKernel_space_le {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    (∫ p, (convolutionKernel t x p - convolutionKernel t y p) ^ 2 ∂intensity) ≤
      2 * |x - y| / Real.sqrt Real.pi := by
  by_cases hxy : x = y
  · simp [hxy]
  have hi := integrable_sq_sub_convolutionKernel ht ht x y
  rw [intensity_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_sq_convolutionKernel_space_slice]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo 0 t ⊆ Ioi 0 from fun _ h => h.1)]
  let F (r : ℝ) := 2 * (heatKernel (r + r) 0 - heatKernel (r + r) (x - y))
  change (∫ s in Ioo 0 t, F (t - s)) ≤ _
  have hflip : (∫ s in Ioo 0 t, F (t - s)) = ∫ r in Ioo 0 t, F r := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left F, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  rw [hflip]
  let δ := (x - y) ^ 2 / 4
  have hδ : 0 < δ := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)) (by norm_num)
  have hF : (∫ r in Ioo 0 t, F r) =
      (Real.sqrt Real.pi)⁻¹ * ∫ r in Ioo 0 t, (Real.sqrt r)⁻¹ * (1 - Real.exp (-δ / r)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => heatKernel_spatialLoss hr.1 (x - y))
  rw [hF]
  refine (mul_le_mul_of_nonneg_left (integral_spatialLoss_le hδ) (by positivity)).trans_eq ?_
  unfold δ
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs,
    show Real.sqrt 4 = 2 by convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1; norm_num]
  ring

end SBM

import SBM.SelectionSourceRescale
import SBM.HeatKernelEstimates

open MeasureTheory Set

namespace SBM.SelectionScreenedHeat

/-- Affine Lebesgue change of variables in the space coordinate. -/
theorem spatial_affine_integral (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ y, f (x + a * y)) = a⁻¹ * ∫ z, f z := by
  rw [Measure.integral_comp_mul_left (fun y : ℝ => f (x + y)),
    integral_add_left_eq_self f x, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]

/-- The selected interval mass rescales by exactly (m^{-1}). -/
theorem rescaled_screen_mass {m : ℝ} (hm : 0 < m) (x : ℝ) (u : ℝ → ℝ) :
    (∫ y in Icc (-1 : ℝ) 1, u (x + Real.sqrt m * y) / Real.sqrt m) =
      m⁻¹ * ∫ z in Icc (x - Real.sqrt m) (x + Real.sqrt m), u z := by
  let a := Real.sqrt m
  have ha : 0 < a := Real.sqrt_pos.mpr hm
  let B := Icc (x - a) (x + a)
  have hmem (y : ℝ) : x + a * y ∈ B ↔ y ∈ Icc (-1 : ℝ) 1 := by
    change x - a ≤ x + a * y ∧ x + a * y ≤ x + a ↔ -1 ≤ y ∧ y ≤ 1
    constructor
    · intro hy
      exact ⟨le_of_mul_le_mul_left (by linarith [hy.1]) ha,
        le_of_mul_le_mul_left (by linarith [hy.2]) ha⟩
    · intro hy
      constructor
      · linarith [mul_le_mul_of_nonneg_left hy.1 ha.le]
      · linarith [mul_le_mul_of_nonneg_left hy.2 ha.le]
  have hfun : (fun y => B.indicator u (x + a * y)) =
      (Icc (-1 : ℝ) 1).indicator (fun y => u (x + a * y)) := by
    ext y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem ((hmem y).2 hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (fun h => hy ((hmem y).1 h)), indicator_of_notMem hy]
  have hJ := spatial_affine_integral (B.indicator u) ha x
  rw [hfun, integral_indicator measurableSet_Icc, integral_indicator (show MeasurableSet B from measurableSet_Icc)] at hJ
  change (∫ y in Icc (-1 : ℝ) 1, u (x + a * y) / a) = m⁻¹ * ∫ z in B, u z
  rw [integral_div, hJ, show m = a ^ 2 from (Real.sq_sqrt hm.le).symm]
  field_simp [ha.ne']

/-- The finest Gaussian screen is exactly the rescaled weighted
initial mass. -/
theorem rescaled_screen_gaussian {m : ℝ} (hm : 0 < m) (x b : ℝ) (u : ℝ → ℝ) :
    (∫ y, Real.exp (-b * y ^ 2) * (u (x + Real.sqrt m * y) / Real.sqrt m)) =
      m⁻¹ * ∫ z, Real.exp (-b * (z - x) ^ 2 / m) * u z := by
  let a := Real.sqrt m
  have ha : 0 < a := Real.sqrt_pos.mpr hm
  have hs : a ^ 2 = m := Real.sq_sqrt hm.le
  let f := fun z => Real.exp (-b * (z - x) ^ 2 / m) * u z
  have hpoint (y : ℝ) : f (x + a * y) = Real.exp (-b * y ^ 2) * u (x + a * y) := by
    unfold f
    rw [add_sub_cancel_left, mul_pow, ← hs]
    congr 2
    field_simp [ha.ne']
  have hJ := spatial_affine_integral f ha x
  simp_rw [hpoint] at hJ
  change (∫ y, Real.exp (-b * y ^ 2) * (u (x + a * y) / a)) = m⁻¹ * ∫ z, f z
  simp_rw [← mul_div_assoc]
  rw [integral_div, hJ, ← hs]
  field_simp [ha.ne']

/-- A uniform positive lower heat-kernel bound on the occupation
rectangle. -/
theorem heatKernel_occupation_lower {r d : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1)
    (hd : |d| ≤ 2) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4) ≤ SBM.heatKernel r d := by
  have hr₀ : 0 < r := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1
  rw [SBM.heatKernel, if_pos hr₀]
  apply mul_le_mul
  · apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) hr.2)
  · apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hr₀)).2
    have hd2 : d ^ 2 ≤ 4 := by
      calc
        _ = |d| ^ 2 := (sq_abs d).symm
        _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hd 2
        _ = _ := by norm_num
    linarith [hr.1]
  · exact (Real.exp_pos _).le
  · positivity

/-- The compact lower heat bound turns the initial screen into the
uniform first-moment lower constant. -/
theorem heatFlow_occupation_lower {u : ℝ → ℝ} (hu : Integrable u) (hu₀ : ∀ x, 0 ≤ u x)
    {c r y : ℝ} (hlocal : c ≤ ∫ z in Icc (-1 : ℝ) 1, u z)
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)) * c ≤ SBM.heatFlow u r y := by
  let κ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)
  have hr₀ : 0 < r := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hi : Integrable (fun z => SBM.heatKernel r (y - z) * u z) := by
    apply (hu.const_mul (SBM.heatKernel r 0)).mono'
    · have hk : Measurable (fun z => SBM.heatKernel r (y - z)) :=
        (SBM.continuous_heatKernel hr₀).measurable.comp (measurable_const.sub measurable_id)
      exact hk.aestronglyMeasurable.mul hu.aestronglyMeasurable
    · exact ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (SBM.heatKernel_nonneg _ _) (hu₀ z))]
        exact mul_le_mul_of_nonneg_right (SBM.heatKernel_le_at_zero hr₀ _) (hu₀ z)
  rw [SBM.heatFlow, if_pos hr₀]
  calc
    _ ≤ κ * ∫ z in Icc (-1 : ℝ) 1, u z := mul_le_mul_of_nonneg_left hlocal hκ
    _ = ∫ z in Icc (-1 : ℝ) 1, κ * u z := (integral_const_mul κ _).symm
    _ ≤ ∫ z in Icc (-1 : ℝ) 1, SBM.heatKernel r (y - z) * u z :=
      setIntegral_mono_on (hu.const_mul κ).integrableOn hi.integrableOn measurableSet_Icc
        (fun z hz => mul_le_mul_of_nonneg_right
          (heatKernel_occupation_lower hr (abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩))
          (hu₀ z))
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun z => mul_nonneg (SBM.heatKernel_nonneg _ _) (hu₀ z)) hi

/-- Gaussian domination at the archived screen exponent. The
displacement estimate is uniform on the full spatial support of the bump. -/
theorem heatKernel_screen_upper {b r y z : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hy : |y| ≤ 2) :
    SBM.heatKernel r (y - z) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * b)) * r ^ (-(1 / 2 : ℝ)) *
        Real.exp (-b * z ^ 2) := by
  have h1 : z ^ 2 ≤ 2 * (y - z) ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (z - 2 * y)]
  have h2 : y ^ 2 ≤ 4 := by
    rw [← sq_abs y, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have h3 : 2 * b ≤ (2 * r)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hr.1)).2
    calc
      _ ≤ (2 * b) * 2 := mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)
      _ ≤ _ := by linarith
  have he : -((y - z) ^ 2) / (2 * r) ≤ 8 * b + -b * z ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left h1 hb₀
    have h₂ := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * b by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h3 (sq_nonneg (y - z))
    rw [div_eq_mul_inv]
    nlinarith only [h₁, h₂, h₃]
  rw [SBM.heatKernel, if_pos hr.1, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    mul_inv_rev, Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ (Real.sqrt r)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (8 * b + -b * z ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- The Gaussian screen gives the upper mean envelope on the entire
unit-time source box. -/
theorem heatFlow_screen_upper {u : ℝ → ℝ} (hu : Integrable u) (hu₀ : ∀ z, 0 ≤ u z)
    {b C r y : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hy : |y| ≤ 2) (hscreen : (∫ z, Real.exp (-b * z ^ 2) * u z) ≤ C) :
    SBM.heatFlow u r y ≤
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * b)) * C) * r ^ (-(1 / 2 : ℝ)) := by
  let A := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * b)) * r ^ (-(1 / 2 : ℝ))
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _)
  have hg : Integrable (fun z => Real.exp (-b * z ^ 2) * u z) := by
    refine hu.mono' ((Real.continuous_exp.comp (by fun_prop :
      Continuous (fun z : ℝ => -b * z ^ 2))).measurable.aestronglyMeasurable.mul
      hu.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu₀ z))]
    exact mul_le_of_le_one_left (hu₀ z) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb₀) (sq_nonneg _)))
  have hpoint (z : ℝ) : SBM.heatKernel r (y - z) * u z ≤ A * (Real.exp (-b * z ^ 2) * u z) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (heatKernel_screen_upper hb₀ hb hr hy) (hu₀ z)
  have hi : Integrable (fun z => SBM.heatKernel r (y - z) * u z) := by
    have hk : Measurable (fun z => SBM.heatKernel r (y - z)) :=
      (SBM.continuous_heatKernel hr.1).measurable.comp (measurable_const.sub measurable_id)
    refine (hg.const_mul A).mono' (hk.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (SBM.heatKernel_nonneg _ _) (hu₀ z))]
    exact hpoint z
  rw [SBM.heatFlow, if_pos hr.1]
  calc
    _ ≤ ∫ z, A * (Real.exp (-b * z ^ 2) * u z) := integral_mono hi (hg.const_mul A) hpoint
    _ ≤ A * C := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hscreen hA
    _ = _ := by dsimp [A]; ring

end SBM.SelectionScreenedHeat

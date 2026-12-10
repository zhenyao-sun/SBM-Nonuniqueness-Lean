import SBM.HeatKernelEstimates
import SBM.PredictableDuhamel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter
open scoped ENNReal Interval

namespace SBM

/-- The L¹ distance between two translated heat densities is controlled
by the integrable spatial derivative. -/
theorem integral_abs_sub_heatKernel_shift_le {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (∫ y, |heatKernel r (a - y) - heatKernel r (b - y)|) ≤
      |a - b| * (Real.sqrt 2 / Real.sqrt r) := by
  let ν := (volume : Measure ℝ).restrict (uIoc b a)
  let D (p : ℝ × ℝ) := |deriv (heatKernel r) (p.1 - p.2)|
  have hC : Continuous D := by
    simp only [D, deriv_heatKernel hr]
    exact (((continuous_fst.sub continuous_snd).div_const r).neg.mul
      ((continuous_heatKernel hr).comp (continuous_fst.sub continuous_snd))).abs
  have hI : Integrable D (ν.prod volume) := by
    refine (integrable_prod_iff hC.aestronglyMeasurable).2
      ⟨ae_of_all _ fun x => (integrable_deriv_heatKernel_sub hr x).abs, ?_⟩
    letI : IsFiniteMeasure ν := ⟨by simp [ν, uIoc, Real.volume_Ioc]⟩
    refine (integrable_const (Real.sqrt 2 / Real.sqrt r)).mono'
      hC.norm.aestronglyMeasurable.integral_prod_right' ?_
    exact ae_of_all _ fun x => by
      simp only [D, Real.norm_eq_abs, abs_abs,
        abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact integral_abs_deriv_heatKernel_sub_le hr x
  have hPoint (y : ℝ) :
      |heatKernel r (a - y) - heatKernel r (b - y)| ≤ ∫ x, D (x, y) ∂ν := by
    have Hd (x : ℝ) : HasDerivAt (fun q => heatKernel r (q - y))
        (deriv (heatKernel r) (x - y)) x := by
      simpa only [id, mul_one, Function.comp_def] using
        ((hasDerivAt_heatKernel hr (x - y)).congr_deriv
          (deriv_heatKernel hr (x - y)).symm).comp x ((hasDerivAt_id x).sub_const y)
    have hDI : IntervalIntegrable (fun x => deriv (heatKernel r) (x - y)) volume b a := by
      simp only [deriv_heatKernel hr]
      exact ((((continuous_id.sub continuous_const).div_const r).neg).mul
        ((continuous_heatKernel hr).comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Hd x) hDI,
      ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq (by
      simp only [D, ν, Real.norm_eq_abs])
  calc
    _ ≤ ∫ y, ∫ x, D (x, y) ∂ν :=
      integral_mono ((integrable_heatKernel_sub hr a).sub (integrable_heatKernel_sub hr b)).abs
        hI.integral_prod_right hPoint
    _ = ∫ x, (∫ y, D (x, y) ∂volume) ∂ν := (integral_integral_swap (f := fun x y => D (x, y)) hI).symm
    _ ≤ ∫ _ : ℝ, Real.sqrt 2 / Real.sqrt r ∂ν := by
      letI : IsFiniteMeasure ν := ⟨by simp [ν, uIoc, Real.volume_Ioc]⟩
      exact integral_mono hI.integral_prod_left (integrable_const _)
        (integral_abs_deriv_heatKernel_sub_le hr)
    _ = _ := by
      change (∫ _ : ℝ in uIoc b a, Real.sqrt 2 / Real.sqrt r) = _
      rw [setIntegral_const, smul_eq_mul, Measure.real, uIoc, Real.volume_Ioc,
        max_sub_min_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The causal convolution row is spatially Lipschitz in integrated
absolute error on each finite observation horizon. -/
theorem integral_abs_sub_convolutionKernel_shift_le {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    (∫ p, |convolutionKernel t a p - convolutionKernel t b p| ∂intensity) ≤
      |a - b| * (2 * Real.sqrt 2 * Real.sqrt t) := by
  let A : Set SpaceTime := Ioo 0 t ×ˢ univ
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  let F (p : SpaceTime) := |heatKernel (t - p.1) (a - p.2) - heatKernel (t - p.1) (b - p.2)|
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hμ : intensity.restrict A = ν.prod volume := by
    rw [intensity, Measure.restrict_restrict_of_subset
      (show A ⊆ Ioi (0 : ℝ) ×ˢ univ from fun p hp => ⟨hp.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hEq (p : SpaceTime) :
      |convolutionKernel t a p - convolutionKernel t b p| = A.indicator F p := by
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · have h : p ∈ A := ⟨hp, mem_univ _⟩
      rw [convolutionKernel, if_pos hp, convolutionKernel, if_pos hp, indicator_of_mem h]
    · have h : p ∉ A := fun h => hp h.1
      rw [convolutionKernel, if_neg hp, convolutionKernel, if_neg hp, indicator_of_notMem h,
        sub_self, abs_zero]
  have hI : Integrable (fun p => |convolutionKernel t a p - convolutionKernel t b p|) intensity :=
    ((integrable_convolutionKernel t a).sub (integrable_convolutionKernel t b)).abs
  simp_rw [hEq] at hI ⊢
  rw [integrable_indicator_iff hA] at hI
  rw [integral_indicator hA]
  have hFi : Integrable F (ν.prod volume) := by
    rw [← hμ]
    exact hI
  change (∫ p, F p ∂intensity.restrict A) ≤ _
  rw [hμ, integral_prod F hFi]
  let G (s : ℝ) := |a - b| * (Real.sqrt 2 * (t - s) ^ (-(1 / 2) : ℝ))
  have hGii : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hGI : Integrable G ν := by
    change IntegrableOn G (Ioo 0 t) volume
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    have hc := (hGii.comp_sub_left t).symm.const_mul (|a - b| * Real.sqrt 2)
    simpa only [G, sub_zero, sub_self, mul_assoc] using hc
  have hBound : (∫ s, (∫ y, F (s, y)) ∂ν) ≤ ∫ s, G s ∂ν := by
    refine integral_mono_ae hFi.integral_prod_left hGI ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    have hl := sub_pos.mpr hs.2
    have hRewrite : (t - s) ^ (-(1 / 2) : ℝ) = (Real.sqrt (t - s))⁻¹ := by
      rw [Real.rpow_neg hl.le, Real.sqrt_eq_rpow]
    change (∫ y, F (s, y)) ≤ |a - b| * (Real.sqrt 2 * (t - s) ^ (-(1 / 2) : ℝ))
    rw [hRewrite]
    simpa only [F, div_eq_mul_inv] using integral_abs_sub_heatKernel_shift_le hl a b
  refine hBound.trans_eq ?_
  change (∫ s in Ioo 0 t, G s) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  simp only [G, ← mul_assoc, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) t,
    sub_self, sub_zero, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  norm_num [Real.sqrt_eq_rpow]
  ring

end SBM

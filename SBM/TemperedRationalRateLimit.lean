import SBM.TemperedLimitTestedNoiseCross
import SBM.TemperedPositiveCompensators

open MeasureTheory Set

namespace SBM

/-- The uniform coefficient approximation to the square root controls
the field–noise cross compensator on a finite spatial interval. -/
theorem testedPathRationalRate_regularization_error
    {φ : ℝ → ℝ} (hφ : Continuous φ) {K : ℝ} (hK : ∀ x, |φ x| ≤ K)
    (k : ℕ) {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) (u : TemperedPathSpace) :
    let a : ℝ := (rationalSpatialEndpoints k).1
    let b : ℝ := (rationalSpatialEndpoints k).2
    |testedPathTimeIntegral Real.sqrt (rationalSpatialTest k φ) t u -
      testedPathTimeIntegral (regularizedCoeff η) (rationalSpatialTest k φ) t u| ≤
      t * (max (b - a) 0 * (K * Real.sqrt η)) := by
  intro a b
  let χ := rationalSpatialTest k φ
  have hσ : Continuous (regularizedCoeff η) :=
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub continuous_const
  have hPair {θ : ℝ → ℝ} (hθ : Continuous θ) :
      Continuous (testedPathPairing θ χ u) := by
    have h := (continuous_testedPathPairing_indicator_Ioc hθ hφ a b).comp
      (show Continuous (fun r : ℝ => (u, r)) from continuous_const.prodMk continuous_id)
    exact h
  have hEq (θ : ℝ → ℝ) (r : ℝ) : testedPathPairing θ χ u r =
      ∫ x in Icc a b, φ x * θ (u.testedValue r x) := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (Ioc a b).indicator φ x * θ (u.testedValue r x) =
        (Ioc a b).indicator (fun y => φ y * θ (u.testedValue r y)) x
      exact (indicator_mul_left (i := x) (Ioc a b) φ (fun y : ℝ => θ (u.testedValue r y))).symm
  let f (r : ℝ) := testedPathPairing Real.sqrt χ u r
  let g (r : ℝ) := testedPathPairing (regularizedCoeff η) χ u r
  have hImp (r : ℝ) : |f r - g r| ≤ max (b - a) 0 * (K * Real.sqrt η) := by
    change |testedPathPairing Real.sqrt χ u r - testedPathPairing (regularizedCoeff η) χ u r| ≤ _
    rw [hEq, hEq]
    have hV : Continuous (fun x : ℝ => u.testedValue r x) := by
      have h := TemperedPathSpace.continuous_testedValue.comp
        (show Continuous (fun x : ℝ => (u, r, x)) from continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact h
    have hA : IntegrableOn (fun x => φ x * Real.sqrt (u.testedValue r x)) (Icc a b) volume :=
      (hφ.mul (Real.continuous_sqrt.comp hV)).integrableOn_Icc (μ := volume) (a := a) (b := b)
    have hB : IntegrableOn (fun x => φ x * regularizedCoeff η (u.testedValue r x)) (Icc a b) volume :=
      (hφ.mul (hσ.comp hV)).integrableOn_Icc (μ := volume) (a := a) (b := b)
    rw [← integral_sub hA hB, ← Real.norm_eq_abs]
    have hI : Integrable (fun _ : ℝ => K * Real.sqrt η) (volume.restrict (Icc a b)) :=
      integrable_const _
    have h := norm_integral_le_of_norm_le
      (f := fun x => φ x * Real.sqrt (u.testedValue r x) - φ x * regularizedCoeff η (u.testedValue r x)) hI (ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs, ← mul_sub, abs_mul]
      obtain ⟨hpos, hbd⟩ := sqrt_sub_regularizedCoeff_bounds_real (z := u.testedValue r x) hη
      rw [abs_of_nonneg hpos]
      exact mul_le_mul (hK x) hbd hpos ((abs_nonneg _).trans (hK 0)))
    simpa [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal', mul_comm] using h
  have hFt := (hPair Real.continuous_sqrt).integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := t)
  have hGt := (hPair hσ).integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := t)
  change |(∫ r in Icc 0 t, f r) - ∫ r in Icc 0 t, g r| ≤ _
  rw [← integral_sub hFt hGt, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (f := fun r => f r - g r)
    (integrable_const (μ := volume.restrict (Icc 0 t)) (max (b - a) 0 * (K * Real.sqrt η)))
    (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using hImp r)
  simpa [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal', max_eq_left ht, mul_comm] using h

end SBM

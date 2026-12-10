import SBM.CriticalWeightedEntropyTest

open MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- The initial gap density with bounded normalized second moment
supplies the positive heat pairing used by the entropy lower test. -/
theorem criticalWeightedTest_heat_density_lower
    {φ g : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) (hgI : Integrable g)
    {t R z : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) (hR : 0 < R) (hz : 0 < z)
    (hgMass : (∫ x, g x) = z) (hgMom : Integrable (fun x => x ^ 2 * g x))
    (hMoment : (∫ x, x ^ 2 * g x) ≤ R * z) :
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2 ≤
      (∫ x, heatFlow φ t x * g x) / z := by
  let d (x : ℝ) := ENNReal.ofReal (g x)
  let ν := volume.withDensity d
  have hd : Measurable d := hg.ennreal_ofReal
  have hdtop : ∀ᵐ x ∂volume, d x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hm : ν univ = ENNReal.ofReal z := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg₀), hgMass]
  haveI : IsFiniteMeasure ν := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  have hmR : ν.real univ = z := by rw [measureReal_def, hm, ENNReal.toReal_ofReal hz.le]
  have hPair (f : ℝ → ℝ) : (∫ x, f x ∂ν) = ∫ x, f x * g x := by
    rw [integral_withDensity_eq_integral_toReal_smul hd hdtop]
    congr 1
    funext x
    simp [d, ENNReal.toReal_ofReal (hg₀ x), smul_eq_mul, mul_comm]
  have hI : Integrable (fun x : ℝ => x ^ 2) ν :=
    (integrable_withDensity_iff_integrable_smul' hd hdtop).2 (by
      simpa [d, ENNReal.toReal_ofReal (hg₀ _), smul_eq_mul, mul_comm] using hgMom)
  have hLower := criticalWeightedTest_normalized_heatFlow_lower ν hφ hφ₀ hcore ht hR
    (hmR.symm ▸ hz) hI (by rw [hPair, hmR]; exact hMoment)
  simpa only [hPair, hmR] using hLower

end SBM

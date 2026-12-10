import SBM.TemperedCoordinateVersions
import SBM.TemperedTwelfthLawTightness

open MeasureTheory
open scoped ENNReal

namespace SBM

open private lintegral_abs_twelfth_le_of_sq_eLpNorm from SBM.TemperedTwelfthLawTightness

/-- Squared twelfth norms in the heat scaling give a measurable tempered
version of the original coordinate observations. The input coordinates
can be merely almost-everywhere measurable, as for representatives of
individual Walsh integrals. -/
theorem exists_measurable_temperedPath_version_of_twelfthNorms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : TemperedSurfaceDomain → Ω → ℝ}
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    (hX : ∀ z, AEMeasurable (X z) P)
    (hm : ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      (∀ z : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N →
        eLpNorm (X z) 12 P ^ 2 ≤ ENNReal.ofReal K) ∧
      (∀ z w : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N → (w.1 : ℝ) ≤ N →
        eLpNorm (X z - X w) 12 P ^ 2 ≤
          ENNReal.ofReal (K * (|z.2 - w.2| + Real.sqrt |(z.1 : ℝ) - (w.1 : ℝ)|)))) :
    ∃ Z : Ω → TemperedPathSpace, Measurable Z ∧
      (∀ z, (fun ω ↦ (Z ω).eval z) =ᵐ[P] X z) ∧
      ∀ᵐ ω ∂P, ∀ n, (Z ω).eval (temperedObservationPoint n) = X (temperedObservationPoint n) ω := by
  let Y (z : TemperedSurfaceDomain) := (hX z).mk (X z)
  have hYe (z : TemperedSurfaceDomain) : Y z =ᵐ[P] X z := (hX z).ae_eq_mk.symm
  have hM : TemperedCoordinateRectangleMoments P Y 12 := by
    intro N
    obtain ⟨K, hK, hpoint, hinc⟩ := hm N
    refine ⟨K ^ 6, by positivity, fun z hz ↦ ?_, fun z w hz hw ↦ ?_⟩
    · exact lintegral_abs_twelfth_le_of_sq_eLpNorm hK
        (by rw [eLpNorm_congr_ae (hYe z)]; exact hpoint z hz)
    · let a := |z.2 - w.2| ^ (1 / 2 : ℝ)
      let b := |(z.1 : ℝ) - (w.1 : ℝ)| ^ (1 / 4 : ℝ)
      have ha : a ^ 2 = |z.2 - w.2| := by
        rw [show a = Real.sqrt |z.2 - w.2| from (Real.sqrt_eq_rpow _).symm,
          Real.sq_sqrt (abs_nonneg _)]
      have hb : b ^ 2 = Real.sqrt |(z.1 : ℝ) - (w.1 : ℝ)| := by
        rw [Real.sqrt_eq_rpow]
        dsimp [b]
        rw [← Real.rpow_mul_natCast (abs_nonneg _)]
        norm_num
      have hab : |z.2 - w.2| + Real.sqrt |(z.1 : ℝ) - (w.1 : ℝ)| ≤ (a + b) ^ 2 := by
        rw [← ha, ← hb]
        nlinarith [mul_nonneg (show 0 ≤ a from Real.rpow_nonneg (abs_nonneg _) _)
          (show 0 ≤ b from Real.rpow_nonneg (abs_nonneg _) _)]
      have he : Y z - Y w =ᵐ[P] X z - X w := (hYe z).sub (hYe w)
      have hn : eLpNorm (Y z - Y w) 12 P ^ 2 ≤ ENNReal.ofReal (K * (a + b) ^ 2) := by
        rw [eLpNorm_congr_ae he]
        exact (hinc z w hz hw).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hab hK))
      refine (lintegral_abs_twelfth_le_of_sq_eLpNorm (by positivity) hn).trans_eq ?_
      congr 1
      change (K * (a + b) ^ 2) ^ 6 = K ^ 6 * (a + b) ^ (12 : ℝ)
      rw [Real.rpow_ofNat, mul_pow, ← pow_mul]
  obtain ⟨Z, hZ, he⟩ := exists_measurable_temperedPath_version
    (fun z ↦ (hX z).measurable_mk) (by norm_num : 8 < (12 : ℝ)) hM
  have hz (z : TemperedSurfaceDomain) : (fun ω ↦ (Z ω).eval z) =ᵐ[P] X z :=
    (he z).trans (hYe z)
  exact ⟨Z, hZ, hz, ae_all_iff.mpr fun n ↦ hz (temperedObservationPoint n)⟩

end SBM

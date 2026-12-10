import SBM.TemperedLimitIntegrand
import SBM.TemperedLimitTestedNoiseCross
import SBM.TemperedPositiveCompensators
import SBM.WalshCrossRate

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- The predictable square-root integrand has the exact tested square
and rational cross rates on a finite initial time slab. -/
theorem exists_temperedLimit_testedWalshIntegrand
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (j : Fin 2) (H : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (hPoint : ∀ r ∈ Icc 0 (H : ℝ), ∀ x,
      Integrable (fun q => (temperedJointField j q).testedValue r x ^ 4) μ ∧
        (∫ q, (temperedJointField j q).testedValue r x ^ 4 ∂μ) ≤ M)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ₂ : Integrable (fun x => φ x ^ 2)) :
    ∃ g : PredictableL2 (temperedLimitBasis μ),
      (∀ z, g.val z = if z.2.1 ∈ Ioc 0 (H : ℝ) then
        φ z.2.2 * Real.sqrt ((temperedJointField j z.1).testedValue z.2.1 z.2.2) else 0) ∧
      (g.crossEnergy g H =ᵐ[μ.completion] fun q =>
        testedPathPositiveSquareCompensator φ H (temperedJointField j q)) ∧
      ∀ k (u : ℝ≥0), u ≤ H → ∀ q : TemperedLimitSample μ,
        (∫ r in 0..(u : ℝ), ∫ x, g.val (q, r, x) *
          (Ioc ((rationalSpatialEndpoints k).1 : ℝ) ((rationalSpatialEndpoints k).2 : ℝ)).indicator
            (fun _ => (1 : ℝ)) x) =
          testedPathTimeIntegral Real.sqrt (rationalSpatialTest k φ) u (temperedJointField j q) := by
  obtain ⟨c, hc, hEq, hi, hb⟩ := exists_temperedLimit_squareRootIntegrands μ j hM hPoint
  letI : IsProbabilityMeasure μ.completion :=
    ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let g := PredictableL2.ofDirectSpatialTest φ hφ.measurable hφ₂ ((H : ℝ) + 1) c hc hi hb
  have hg (z : TemperedLimitSample μ × SpaceTime) :
      g.val z = if z.2.1 ∈ Ioc 0 (H : ℝ) then
        φ z.2.2 * Real.sqrt ((temperedJointField j z.1).testedValue z.2.1 z.2.2) else 0 := by
    change (if 0 < z.2.1 ∧ z.2.1 < (H : ℝ) + 1 then φ z.2.2 else 0) * c z = _
    rw [hEq]
    by_cases hz : z.2.1 ∈ Ioc 0 (H : ℝ)
    · simp only [if_pos hz, if_pos (show 0 < z.2.1 ∧ z.2.1 < (H : ℝ) + 1 from
        ⟨hz.1, hz.2.trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩)]
    · simp only [if_neg hz, mul_zero]
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [g.crossEnergy_ae_eq_integral_crossRate g H.coe_nonneg] with q hq
    rw [hq, testedPathPositiveSquareCompensator,
      testedPathTimeIntegral_eq_intervalIntegral _ _ H.coe_nonneg,
      intervalIntegral.integral_of_le H.coe_nonneg, intervalIntegral.integral_of_le H.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    unfold PredictableL2.crossRate testedPathPairing
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [hg, if_pos hr, ← sq, mul_pow, Real.sq_sqrt']
  · intro k u hu q
    rw [testedPathTimeIntegral_eq_intervalIntegral _ _ u.coe_nonneg,
      intervalIntegral.integral_of_le u.coe_nonneg, intervalIntegral.integral_of_le u.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change g.val (q, r, x) *
        (Ioc ((rationalSpatialEndpoints k).1 : ℝ) ((rationalSpatialEndpoints k).2 : ℝ)).indicator
          (fun _ => (1 : ℝ)) x =
        rationalSpatialTest k φ x * Real.sqrt ((temperedJointField j q).testedValue r x)
      rw [hg, if_pos (show r ∈ Ioc 0 (H : ℝ) from ⟨hr.1, hr.2.trans hu⟩)]
      unfold rationalSpatialTest
      by_cases h : x ∈ Ioc ((rationalSpatialEndpoints k).1 : ℝ) ((rationalSpatialEndpoints k).2 : ℝ)
      · simp only [indicator_of_mem h, mul_one]
      · simp only [indicator_of_notMem h, mul_zero, zero_mul]

end SBM

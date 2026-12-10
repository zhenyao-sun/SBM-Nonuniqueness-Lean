import SBM.CanonicalSeparationParameters
import SBM.TemperedLimitPathMoments

open Filter Set MeasureTheory ProbabilityTheory Topology
open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- Two nonnegative solutions from the tent initial profile, on a
single filtered space with one white noise and one Walsh integral. -/
theorem nonuniqueness : Nonuniqueness := by
  obtain ⟨η,hη,hη₀,D,hD,p,β,K,hMesh,w,Lw,B,hw,hSupp,hunit,hB,hwB,hw₀,lower,d,hd,hEventually,hLower⟩ :=
    exists_separated_tentDyadic_parameters
  obtain ⟨laws,μ,σ,hσ,hWeak,hSep,hFourth,hSolution⟩ :=
    exists_tentDyadicTemperedSolutionLimit η hη hη₀ hD p β K hMesh hw (by norm_num : (0 : ℝ) ≤ 2)
      hSupp hunit hB hwB hw₀ lower hLower
  obtain ⟨j₀,hTail⟩ := eventually_atTop.mp (hσ.tendsto_atTop.eventually hEventually)
  let P (n : ℕ) := laws (σ (j₀+n))
  have hP : Tendsto P atTop (𝓝 μ) := hWeak.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat j₀)
  have hDistance (n : ℕ) : d ≤ ∫ q, observationDistance observationMeasure (temperedJointObservation q)
      ∂(P n : Measure TemperedJointLawSpace) :=
    (hTail (j₀+n) (Nat.le_add_right _ _)).trans (hSep _)
  have hMoment (j : Fin 2) (n : ℕ) (x : observationRectangle) :
      Integrable (fun q => (temperedJointField j q).testedValue x.val.1 x.val.2 ^ 4)
        (P n : Measure TemperedJointLawSpace) ∧
      (∫ q, (temperedJointField j q).testedValue x.val.1 x.val.2 ^ 4 ∂(P n : Measure TemperedJointLawSpace)) ≤
        regularizedTwelfthMomentBound 3 ^ 4 := by
    obtain ⟨hI,hBound⟩ := hFourth (σ (j₀+n)) j x.val.1 (zero_le_one.trans x.property.1.1) x.val.2
    have hn : 0 ≤ regularizedTwelfthMomentBound x.val.1 :=
      (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_regularizedTwelfthMomentBound _)
    exact ⟨hI,hBound.trans (pow_le_pow_left₀ hn (monotone_regularizedTwelfthMomentBound x.property.1.2) _)⟩
  obtain ⟨cap,hCap,hTest⟩ := temperedJoint_positive_test_of_expected_separation hP hd
    (show 0 ≤ regularizedTwelfthMomentBound 3 ^ 4 by positivity) hDistance
    (fun n x => by simpa only [observeTemperedPath_apply, temperedJointField, if_pos rfl] using hMoment 0 n x)
    (fun n x => by
      simpa only [observeTemperedPath_apply,temperedJointField,if_neg (by decide : (1 : Fin 2) ≠ 0)] using hMoment 1 n x)
  let ν : Measure TemperedJointLawSpace := μ
  letI : IsProbabilityMeasure ν.completion := ⟨show ν univ = 1 from measure_univ⟩
  obtain ⟨W,hFields⟩ := hSolution
  exact ⟨TemperedLimitSample ν, inferInstance, ν.completion, inferInstance,
    temperedLimitBasis ν, W, W.walshIntegral, tentLimitField ν 0, tentLimitField ν 1,
    hFields 0,hFields 1,not_indistinguishable_tentLimitField_of_positive_test ν hCap.le
      ((half_pos hd).trans_le hTest)⟩

end SBM

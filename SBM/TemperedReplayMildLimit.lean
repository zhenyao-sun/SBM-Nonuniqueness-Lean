import SBM.TemperedLimitWeakToMild

open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

open MeasureTheory Set Filter Topology
open scoped NNReal
open SBM.SelectionSampler

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The pointwise mild Walsh identities for both real tempered limit
fields, with the coefficient extended by the positive part. -/
noncomputable def HasTentPointwiseMildEquations
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (W : WhiteNoise (temperedLimitBasis μ)) : Prop :=
  letI : IsProbabilityMeasure μ.completion :=
    ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  ∀ (j : Fin 2) t, 0 < t → ∀ x,
    let U (q : TemperedLimitSample μ) (r y : ℝ) := (temperedJointField j q).testedValue r y
    ∃ g : PredictableL2 (temperedLimitBasis μ),
      g.val = convolutionIntegrand U t x ∧
      (fun q => U q t x) =ᵐ[μ.completion] fun q => heatFlow tent t x + W.walshIntegral.integral g q

set_option maxHeartbeats 1200000 in
/-- The actual dyadic replay construction gives a common-noise limit
satisfying both the tested and pointwise mild Walsh identities, with
exact tent initial data. -/
theorem exists_tentDyadicTemperedMildLimit
    (η : ℕ → ℝ) (hη : ∀ N, 0 < η N) (hη₀ : Tendsto η atTop (𝓝 0))
    {D radius Rw : ℝ} (hD : 0 < D)
    (p : ℕ → ProposalParameters) (β K : ℝ)
    (hMesh : ∀ N, (p N).mesh = SelectionPacking.dyadicRadius N)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hw : LipschitzWith Lw w) (hR : 0 ≤ radius)
    (hw₀ : ∀ y, radius < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) (hwNonneg : ∀ x, 0 ≤ w x)
    (lower : ℕ → ℝ := fun _ => 0)
    (hLower : ∀ N, CanonicalReplayRectangleLower (D := D) (hη N) N (p N) β K w
      hw.continuous.measurable hunit (lower N) := by
        intro N
        exact canonicalReplayRectangleLower_zero (hη N) N (p N) β K w hw.continuous.measurable hunit) :
    ∃ (laws : ℕ → ProbabilityMeasure TemperedJointLawSpace)
      (μ : ProbabilityMeasure TemperedJointLawSpace) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (laws ∘ σ) atTop (𝓝 μ) ∧
      (∀ N j, Measure.map (temperedJointField j) (laws N : Measure TemperedJointLawSpace) =
        gaussianNoiseMeasure.map (canonicalTemperedReference (hη N))) ∧
      (∀ j, ∀ᵐ q ∂(μ : Measure TemperedJointLawSpace),
        ∀ x, (temperedJointField j q).testedValue 0 x = tent x) ∧
      (∀ N, lower N ≤ ∫ q, observationDistance observationMeasure (temperedJointObservation q)
        ∂(laws N : Measure TemperedJointLawSpace)) ∧
      (∀ N j t, 0 ≤ t → ∀ x,
        Integrable (fun q => (temperedJointField j q).testedValue t x ^ 4) (laws N : Measure TemperedJointLawSpace) ∧
        (∫ q, (temperedJointField j q).testedValue t x ^ 4 ∂(laws N : Measure TemperedJointLawSpace)) ≤
          regularizedTwelfthMomentBound t ^ 4) ∧
      ∃ W : WhiteNoise (temperedLimitBasis (μ : Measure TemperedJointLawSpace)),
        HasTentTestedWalshEquations (μ : Measure TemperedJointLawSpace) W ∧
        HasTentPointwiseMildEquations (μ : Measure TemperedJointLawSpace) W := by
  obtain ⟨laws, μ, σ, hσ, hWeak, hCanonical, hInit, hPoints, hSep, hPrePoints, W, hEq⟩ :=
    exists_tentDyadicTemperedWalshWeakLimit η hη hη₀ hD p β K hMesh hw hR hw₀ hunit hRw hwb hwNonneg lower hLower
  refine ⟨laws, μ, σ, hσ, hWeak, hCanonical, hInit, hSep, hPrePoints, W, hEq, ?_⟩
  intro j t ht x
  let H : ℝ≥0 := ⟨t, ht.le⟩
  exact exists_temperedLimit_pointwiseMild (μ : Measure TemperedJointLawSpace) W hEq j H
    (M := regularizedTwelfthMomentBound t ^ 4) (by positivity)
    (fun r hr y => ⟨(hPoints j r hr.1 y).1, (hPoints j r hr.1 y).2.trans
      (pow_le_pow_left₀ (by linarith [two_le_regularizedTwelfthMomentBound r])
        (monotone_regularizedTwelfthMomentBound hr.2) 4)⟩)
    (hInit j) t ⟨ht, le_rfl⟩ x

end SBM

import SBM.TemperedReplayLaw
import SBM.TemperedLimitWalshEquation
import SBM.TemperedLimitRationalPaths
import SBM.CompactSmoothTest

open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

open MeasureTheory Set Filter Topology
open scoped NNReal
open SBM.SelectionSampler

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- A pair of real tempered fields solving the compactly tested Walsh
equation on one common-noise basis. -/
noncomputable def HasTentTestedWalshEquations
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (W : WhiteNoise (temperedLimitBasis μ)) : Prop :=
  letI : IsProbabilityMeasure μ.completion :=
    ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  ∀ (j : Fin 2) (H : ℝ≥0) (φ : ℝ → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∃ g : PredictableL2 (temperedLimitBasis μ),
      (∀ z, g.val z = if z.2.1 ∈ Ioc 0 (H : ℝ) then
        φ z.2.2 * Real.sqrt ((temperedJointField j z.1).testedValue z.2.1 z.2.2) else 0) ∧
      (fun q : TemperedLimitSample μ =>
        testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) H (temperedJointField j q)) =ᵐ[μ.completion]
        (W.walshIntegral.integral g : TemperedLimitSample μ → ℝ)

set_option maxHeartbeats 1200000 in
/-- The actual dyadic replay limit satisfies the compactly tested
square-root Walsh equation for both fields with one reconstructed
white noise, and has exactly the tent initial field. -/
theorem exists_tentDyadicTemperedWalshWeakLimit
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
      (∀ j t, 0 ≤ t → ∀ x,
        Integrable (fun q => (temperedJointField j q).testedValue t x ^ 4)
          (μ : Measure TemperedJointLawSpace) ∧
        (∫ q, (temperedJointField j q).testedValue t x ^ 4 ∂(μ : Measure TemperedJointLawSpace)) ≤
          regularizedTwelfthMomentBound t ^ 4) ∧
      (∀ N, lower N ≤ ∫ q, observationDistance observationMeasure (temperedJointObservation q)
        ∂(laws N : Measure TemperedJointLawSpace)) ∧
      (∀ N j t, 0 ≤ t → ∀ x,
        Integrable (fun q => (temperedJointField j q).testedValue t x ^ 4) (laws N : Measure TemperedJointLawSpace) ∧
        (∫ q, (temperedJointField j q).testedValue t x ^ 4 ∂(laws N : Measure TemperedJointLawSpace)) ≤
          regularizedTwelfthMomentBound t ^ 4) ∧
      ∃ W : WhiteNoise (temperedLimitBasis (μ : Measure TemperedJointLawSpace)),
        HasTentTestedWalshEquations (μ : Measure TemperedJointLawSpace) W := by
  obtain ⟨V, A, B, laws, hB, hA, hVersion, hAdapted, hSupport, hMom, hSource, hLaws, hOriginalNoise, hCanonical, hPrePoints, hSep,
    μ, σ, hσ, hWeak, hNoise, hInit, hPoints, hMart, W, hInc⟩ :=
    exists_tentDyadicTemperedReplaySubsequence η hη hD p β K hMesh hw hR hw₀ hunit hRw hwb lower hLower
  obtain ⟨Z, hZ, hZv⟩ := exists_temperedLimit_rationalNoisePaths
    (μ : Measure TemperedJointLawSpace) B hB hNoise W hInc
  refine ⟨laws, μ, σ, hσ, hWeak, hCanonical, hInit, hPoints, hSep, hPrePoints, W, ?_⟩
  intro j H φ hφ hφc
  obtain ⟨hψ, hψc, hφ₁, hφ₂, hΔ, R, B₀, D₀, E, hR₀, hφs, hψs, hB₀, hD₀, hE⟩ :=
    exists_compactSmoothTest_bounds hφ hφc
  obtain ⟨hX, hXC⟩ := hMart hwNonneg j φ hφ hφc hφ₁ hφ₂ hΔ R hR₀ B₀ D₀ E hφs hψs hB₀ hD₀ hE
  obtain ⟨hSq, hCross⟩ := hXC hη₀
  apply exists_temperedLimit_testedWalshEquation (μ : Measure TemperedJointLawSpace)
    W Z hZ hZv j H hφ.continuous hψ hφc hψc hφ₂ hR₀ hφs hψs hB₀ hE ?_ _ ?_ hX hSq hCross
  · intro T hT
    refine ⟨regularizedTwelfthMomentBound T ^ 4, by positivity, ?_⟩
    intro r hr x
    obtain ⟨hI, hB⟩ := hPoints j r hr.1 x
    exact ⟨hI, hB.trans (pow_le_pow_left₀ (by linarith [two_le_regularizedTwelfthMomentBound r])
      (monotone_regularizedTwelfthMomentBound hr.2) 4)⟩
  · filter_upwards [hInit j] with q hq
    unfold testedPathPairing
    exact integral_congr_ae (ae_of_all _ fun x => by
      change φ x * (temperedJointField j q).testedValue 0 x = φ x * tent x
      rw [hq x])

end SBM

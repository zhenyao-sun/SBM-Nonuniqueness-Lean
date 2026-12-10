import SBM.TemperedPathBorel
import SBM.RationalNoisePaths
import SBM.TemperedTestFunctionals
import SBM.SelectionObservationPath
import SBM.SelectionSeparationLawBridge

open MeasureTheory Set Filter Topology
open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- Restrict a tempered path to the fixed archived observation rectangle. -/
noncomputable def observeTemperedPath : C(TemperedPathSpace, C(observationRectangle, ℝ)) := by
  let F (p : TemperedPathSpace × observationRectangle) := p.1.testedValue p.2.val.1 p.2.val.2
  have hArg : Continuous (fun p : TemperedPathSpace × observationRectangle => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h := TemperedPathSpace.continuous_testedValue.comp hArg
  change Continuous F at h
  exact (⟨F, h⟩ : C(TemperedPathSpace × observationRectangle, ℝ)).curry

@[simp] theorem observeTemperedPath_apply (u : TemperedPathSpace) (p : observationRectangle) :
    observeTemperedPath u p = u.testedValue p.val.1 p.val.2 := rfl

/-- Drop the noise coordinate and retain the observations of the two fields. -/
noncomputable def temperedJointObservation :
    C(TemperedJointLawSpace, C(observationRectangle, ℝ) × C(observationRectangle, ℝ)) :=
  ⟨fun q => (observeTemperedPath q.1, observeTemperedPath q.2.1),
    (observeTemperedPath.continuous.comp continuous_fst).prodMk
      (observeTemperedPath.continuous.comp (continuous_fst.comp continuous_snd))⟩

/-- A fixed strictly positive expected rectangle distance, supported
by uniform pointwise fourth moments, yields a positive bounded test
for the actual joint field and noise topology. -/
theorem temperedJoint_positive_test_of_expected_separation
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {μ : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 μ)) {d L : ℝ} (hd : 0 < d) (hL : 0 ≤ L)
    (hSep : ∀ n, d ≤ ∫ q, observationDistance observationMeasure (temperedJointObservation q)
      ∂(P n : Measure TemperedJointLawSpace))
    (h₁ : ∀ n x, Integrable (fun q => observeTemperedPath q.1 x ^ 4)
        (P n : Measure TemperedJointLawSpace) ∧
      (∫ q, observeTemperedPath q.1 x ^ 4 ∂(P n : Measure TemperedJointLawSpace)) ≤ L)
    (h₂ : ∀ n x, Integrable (fun q => observeTemperedPath q.2.1 x ^ 4)
        (P n : Measure TemperedJointLawSpace) ∧
      (∫ q, observeTemperedPath q.2.1 x ^ 4 ∂(P n : Measure TemperedJointLawSpace)) ≤ L) :
    ∃ K : ℝ, ∃ hK : 0 < K,
      d / 2 ≤ ∫ q, boundedObservationTest observationMeasure K hK.le (temperedJointObservation q)
        ∂(μ : Measure TemperedJointLawSpace) := by
  let U (q : TemperedJointLawSpace) := observeTemperedPath q.1
  let V (q : TemperedJointLawSpace) := observeTemperedPath q.2.1
  have heval : Continuous (fun p : C(observationRectangle, ℝ) × observationRectangle => p.1 p.2) :=
    continuous_eval
  have hU : Continuous (fun p : TemperedJointLawSpace × observationRectangle => U p.1 p.2) :=
    heval.comp (((observeTemperedPath.continuous.comp continuous_fst).comp continuous_fst).prodMk continuous_snd)
  have hV : Continuous (fun p : TemperedJointLawSpace × observationRectangle => V p.1 p.2) :=
    heval.comp (((observeTemperedPath.continuous.comp (continuous_fst.comp continuous_snd)).comp
      continuous_fst).prodMk continuous_snd)
  have hi (n : ℕ) := moment_of_marginal_fourth observationMeasure
    (P := (P n : Measure TemperedJointLawSpace)) (U := U) (V := V)
    ((hU.sub hV).pow 4).measurable (h₁ n) (h₂ n)
  obtain ⟨K, hK, test, htest, _, hlim⟩ := uniform_bounded_observation_test observationMeasure
    temperedJointObservation (P := P) hd
    (show 0 ≤ 16 * observationMeasure.real univ ^ 2 * L by positivity)
    (fun n => (hi n).1) (fun n => (hi n).2.1) hSep (fun n => (hi n).2.2)
  refine ⟨K, hK, (hlim μ hWeak).trans_eq ?_⟩
  apply integral_congr_ae
  exact ae_of_all _ htest

end SBM

namespace SBM

open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- Positivity of the bounded rectangle test rules out
indistinguishability of the two fields under the joint law. -/
theorem not_indistinguishable_of_temperedJoint_positive_test
    (μ : Measure TemperedJointLawSpace) {K : ℝ} (hK : 0 ≤ K)
    (hPos : 0 < ∫ q, boundedObservationTest observationMeasure K hK (temperedJointObservation q) ∂μ) :
    ¬ Indistinguishable μ
      (fun q t x => q.1.testedValue t x)
      (fun q t x => q.2.1.testedValue t x) := by
  intro hEq
  have hz : (fun q => boundedObservationTest observationMeasure K hK (temperedJointObservation q))
      =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hEq] with q he
    have hObs : observeTemperedPath q.1 = observeTemperedPath q.2.1 := by
      ext p
      exact he p.val.1 (zero_le_one.trans p.property.1.1) p.val.2
    change min (observationDistance observationMeasure (observeTemperedPath q.1, observeTemperedPath q.2.1)) K = 0
    simp only [observationDistance, hObs, sub_self, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), min_eq_left hK]
  rw [integral_congr_ae hz, integral_zero] at hPos
  exact (lt_irrefl 0) hPos

end SBM

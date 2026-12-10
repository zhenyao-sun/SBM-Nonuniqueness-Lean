import SBM.TemperedLimitTestedDrift
import SBM.TemperedLimitMomentMartingale
import SBM.TemperedPositiveCompensators

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace SBM
local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

attribute [local irreducible] TemperedPathSpace.testedValue testedPathDrift

/-- The square of the exact tested field drift, compensated by the
spatial square-test integral of the positive part of the field. -/
noncomputable def testedJointSquare (j : Fin 2) (φ ψ : ℝ → ℝ) (initial t : ℝ)
    (q : TemperedJointLawSpace) : ℝ :=
  testedPathDrift φ ψ initial t (temperedJointField j q) ^ 2 -
    testedPathPositiveSquareCompensator φ t (temperedJointField j q)

theorem continuous_testedJointSquare (j : Fin 2) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (initial t : ℝ) : Continuous (testedJointSquare j φ ψ initial t) :=
  (((continuous_testedPathDrift hφ hφc hψ hψc initial t).comp (continuous_temperedJointField j)).pow 2).sub
    ((continuous_testedPathPositiveSquareCompensator hφ hφc t).comp (continuous_temperedJointField j))

noncomputable def testedSquareMartingale (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) (φ ψ : ℝ → ℝ) (initial : ℝ) : Prop :=
  Martingale (fun (t : Ici (0 : ℝ)) (q : TemperedLimitSample μ) =>
    testedJointSquare j φ ψ initial t q) (temperedLimitFiltration μ) μ.completion

/-- Exact-form square compensations pass to the limit using continuous
observations of the field on compact time–space slabs. -/
theorem testedJointSquare_martingale_at_weak_limit
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {μ : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 μ)) (j : Fin 2) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (initial : ℝ)
    (hMom : ∀ T ≥ 0, ∃ C, 0 ≤ C ∧ ∀ n t, t ∈ Icc 0 T →
      Integrable (fun q => testedJointSquare j φ ψ initial t q ^ 2) (P n : Measure TemperedJointLawSpace) ∧
        (∫ q, testedJointSquare j φ ψ initial t q ^ 2 ∂(P n : Measure TemperedJointLawSpace)) ≤ C)
    (hCyl : ∀ s > 0, ∀ t > s, ∀ (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      Tendsto (fun n => ∫ q, G (J.restrict (jointPastObservations s q)) *
        (testedJointSquare j φ ψ initial t q -
          testedJointSquare j φ ψ initial s q) ∂(P n : Measure TemperedJointLawSpace))
        atTop (𝓝 0)) :
    testedSquareMartingale (μ : Measure TemperedJointLawSpace) j φ ψ initial := by
  have hSquare : HasCompactSupport (fun x => φ x ^ 2) :=
    by simpa only [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ))
  unfold testedSquareMartingale
  apply temperedLimit_martingale_of_weak_moments hWeak (testedJointSquare j φ ψ initial)
    (fun t _ => continuous_testedJointSquare j hφ hψ hφc hψc initial t) ?_ ?_ hMom hCyl
  · intro t ht
    refine ((measurable_temperedLimit_testedDrift (μ : Measure TemperedJointLawSpace) j φ ψ
      hφ.measurable hψ.measurable initial t ht).pow_const 2).sub ?_
    exact measurable_temperedLimit_timeIntegral (μ : Measure TemperedJointLawSpace) j
      (fun z => max z 0) (fun x => φ x ^ 2) (measurable_id.max measurable_const)
      (hφ.measurable.pow_const 2) t ht
  · intro q
    refine (continuousOn_testedPathDrift_time hφ hφc hψ hψc initial (temperedJointField j q)).pow 2 |>.sub ?_
    exact continuousOn_testedPathTimeIntegral_time (continuous_id.max continuous_const)
      (hφ.pow 2) hSquare (temperedJointField j q)

end SBM

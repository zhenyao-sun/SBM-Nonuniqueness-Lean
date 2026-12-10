import SBM.TemperedLimitTestedDrift
import SBM.TemperedLimitMomentMartingale

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] testedPathDrift

noncomputable def rationalSpatialTest (k : ℕ) (φ : ℝ → ℝ) : ℝ → ℝ :=
  (Ioc ((rationalSpatialEndpoints k).1 : ℝ) ((rationalSpatialEndpoints k).2 : ℝ)).indicator φ

theorem continuous_testedPathTimeIntegral_rationalTest {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (k : ℕ) (t : ℝ) :
    Continuous (testedPathTimeIntegral θ (rationalSpatialTest k φ) t) :=
  continuous_testedPathTimeIntegral_indicator_Ioc hθ hφ _ _ t

/-- The limiting field–noise product compensated by its square-root
pairing with a rational spatial coordinate of the same white noise. -/
noncomputable def testedJointNoiseCross (j : Fin 2) (φ ψ : ℝ → ℝ) (initial : ℝ) (k : ℕ)
    (t : ℝ) (q : TemperedJointLawSpace) : ℝ :=
  testedPathDrift φ ψ initial t (temperedJointField j q) * testedJointCoordinate k t q -
    testedPathTimeIntegral Real.sqrt (rationalSpatialTest k φ) t (temperedJointField j q)

theorem continuous_testedJointNoiseCross (j : Fin 2) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (initial : ℝ) (k : ℕ) (t : ℝ) : Continuous (testedJointNoiseCross j φ ψ initial k t) :=
  (((continuous_testedPathDrift hφ hφc hψ hψc initial t).comp
    (continuous_temperedJointField j)).mul (continuous_testedJointCoordinate k t)).sub
    ((continuous_testedPathTimeIntegral_rationalTest Real.continuous_sqrt hφ k t).comp
      (continuous_temperedJointField j))

noncomputable def testedNoiseCrossMartingale (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) (φ ψ : ℝ → ℝ) (initial : ℝ) (k : ℕ) : Prop :=
  Martingale (fun (t : Ici (0 : ℝ)) (q : TemperedLimitSample μ) =>
    testedJointNoiseCross j φ ψ initial k t q) (temperedLimitFiltration μ) μ.completion

/-- The continuous compensated field–noise product passes to a
martingale on the completed joint limit from its prelimit cylinder identities. -/
theorem testedJointNoiseCross_martingale_at_weak_limit
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {μ : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 μ)) (j : Fin 2) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (initial : ℝ) (k : ℕ)
    (hMom : ∀ T ≥ 0, ∃ C, 0 ≤ C ∧ ∀ n t, t ∈ Icc 0 T →
      Integrable (fun q => testedJointNoiseCross j φ ψ initial k t q ^ 2)
        (P n : Measure TemperedJointLawSpace) ∧
        (∫ q, testedJointNoiseCross j φ ψ initial k t q ^ 2 ∂(P n : Measure TemperedJointLawSpace)) ≤ C)
    (hCyl : ∀ s > 0, ∀ t > s, ∀ (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      Tendsto (fun n => ∫ q, G (J.restrict (jointPastObservations s q)) *
        (testedJointNoiseCross j φ ψ initial k t q -
          testedJointNoiseCross j φ ψ initial k s q) ∂(P n : Measure TemperedJointLawSpace))
        atTop (𝓝 0)) :
    testedNoiseCrossMartingale (μ : Measure TemperedJointLawSpace) j φ ψ initial k := by
  unfold testedNoiseCrossMartingale
  apply temperedLimit_martingale_of_weak_moments hWeak (testedJointNoiseCross j φ ψ initial k)
    (fun t _ => continuous_testedJointNoiseCross j hφ hψ hφc hψc initial k t) ?_ ?_ hMom hCyl
  · intro t ht
    have hB : Measurable[(temperedLimitBasis (μ : Measure TemperedJointLawSpace)).filtration t]
        (testedJointCoordinate k t : TemperedLimitSample (μ : Measure TemperedJointLawSpace) → ℝ) := by
      have hh := measurable_temperedLimit_observations (μ : Measure TemperedJointLawSpace) t
        (.inr (k, ⟨t, ht, le_rfl⟩))
      have he : (testedJointCoordinate k t : TemperedLimitSample (μ : Measure TemperedJointLawSpace) → ℝ) =
          fun q => q.2.2 k ⟨t, ht⟩ := by
        funext q
        unfold testedJointCoordinate
        congr 1
        exact Subtype.ext (max_eq_left ht)
      rw [he]
      exact hh
    refine ((measurable_temperedLimit_testedDrift (μ : Measure TemperedJointLawSpace) j φ ψ
      hφ.measurable hψ.measurable initial t ht).mul hB).sub ?_
    exact measurable_temperedLimit_timeIntegral (μ : Measure TemperedJointLawSpace) j
      Real.sqrt (rationalSpatialTest k φ) Real.continuous_sqrt.measurable
      (hφ.measurable.indicator measurableSet_Ioc) t ht
  · intro q
    refine ((continuousOn_testedPathDrift_time hφ hφc hψ hψc initial (temperedJointField j q)).mul
      (continuous_testedJointCoordinate_time k q).continuousOn).sub ?_
    exact continuousOn_testedPathTimeIntegral_indicator_Ioc_time Real.continuous_sqrt hφ _ _ (temperedJointField j q)

end SBM

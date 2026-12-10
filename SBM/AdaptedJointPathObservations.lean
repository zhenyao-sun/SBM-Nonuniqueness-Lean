import SBM.RationalNoisePaths
import SBM.TemperedJointRawPast

open MeasureTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

/-- Pulling back a joint past cylinder to the actual filtered basis
gives a start-measurable test if both fields and the shared noise
coordinates are adapted. -/
theorem measurable_jointPast_of_adapted
    (L R : Ω → TemperedPathSpace) (B : Ω → BrownianCoordinatePathSpace)
    (hL : ∀ t ≥ 0, ∀ x, Measurable[F.filtration t] (fun ω => (L ω).testedValue t x))
    (hR : ∀ t ≥ 0, ∀ x, Measurable[F.filtration t] (fun ω => (R ω).testedValue t x))
    (hB : ∀ k (t : Ici (0 : ℝ)), Measurable[F.filtration t] (fun ω => B ω k t))
    (s : ℝ) :
    Measurable[F.filtration s] (fun ω => jointPastObservations s (L ω, R ω, B ω)) := by
  have h (j : JointPastIndex s) :
      Measurable[F.filtration s] (fun ω => jointPastObservations s (L ω, R ω, B ω) j) := by
    rcases j with ⟨j, t, x⟩ | ⟨k, t⟩
    · fin_cases j
      · exact (hL t t.property.1 x).mono (F.filtration.mono t.property.2) le_rfl
      · exact (hR t t.property.1 x).mono (F.filtration.mono t.property.2) le_rfl
    · exact (hB k ⟨t, t.property.1⟩).mono (F.filtration.mono t.property.2) le_rfl
  letI : MeasurableSpace Ω := F.filtration s
  exact measurable_pi_lambda _ h

/-- Bounded continuous functions of finitely many joint past
observations are measurable in the original filtration. -/
theorem measurable_jointCylinder_of_adapted
    (L R : Ω → TemperedPathSpace) (B : Ω → BrownianCoordinatePathSpace)
    (hL : ∀ t ≥ 0, ∀ x, Measurable[F.filtration t] (fun ω => (L ω).testedValue t x))
    (hR : ∀ t ≥ 0, ∀ x, Measurable[F.filtration t] (fun ω => (R ω).testedValue t x))
    (hB : ∀ k (t : Ici (0 : ℝ)), Measurable[F.filtration t] (fun ω => B ω k t))
    (s : ℝ) (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ) :
    Measurable[F.filtration s] (fun ω => G (J.restrict (jointPastObservations s (L ω, R ω, B ω)))) := by
  have h := measurable_jointPast_of_adapted L R B hL hR hB s
  letI : MeasurableSpace Ω := F.filtration s
  exact G.continuous.measurable.comp (measurable_pi_lambda _ fun j => measurable_pi_iff.mp h j)

end SBM

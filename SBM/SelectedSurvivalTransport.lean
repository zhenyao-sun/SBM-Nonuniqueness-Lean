import SBM.FrozenSurvivalReadout
import Mathlib.Probability.ConditionalProbability

open Filter Set MeasureTheory ProbabilityTheory

namespace SBM

theorem cond_congr_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E G : Set Ω}
    (h : E =ᵐ[P] G) : P[|E] = P[|G] := by
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,measure_congr h,Measure.restrict_congr_set h]

namespace FrozenSelectedGrowthStop

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {a T m κ c low high : ℝ} {j Z : Field Ω}

/-- The prefix readout has exactly the conditional law and test
integrals of the stopping event on a selected cell. -/
theorem survival_readout_cond_ae (S : FrozenSelectedGrowthStop W a T m κ c low high j Z)
    (hm : 0 < m) {t : ℝ} (ht : t ∈ Ico a T) {mass : Ω → ℝ → ℝ}
    (hMass : ∀ r ∈ Icc a T, (fun ω => mass ω r) =ᵐ[P] S.M r)
    {E : Set Ω} (hE : S.event =ᵐ[P] E) :
    {ω | t < S.τ ω} =ᵐ[P[|E]] {ω | frozenSurvivalReadout mass a m c κ ω t} := by
  rw [← cond_congr_event hE]
  have hOn := ae_cond_mem (μ := P) (F.filtration.le a _ S.event_measurable)
  filter_upwards [cond_absolutelyContinuous.ae_le (S.survival_ae_eq_readout hm ht hMass),hOn] with ω hw he
  exact propext (hw he)

end FrozenSelectedGrowthStop
end SBM

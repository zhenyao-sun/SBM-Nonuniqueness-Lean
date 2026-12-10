import SBM.DiscreteSeedWhiteNoise
import SBM.WalshPullback

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω Seed : Type} [MeasurableSpace Ω] [MeasurableSpace Seed]
variable [Countable Seed] [MeasurableSingletonClass Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Seed} [IsProbabilityMeasure ν]
variable {F : StochasticBasis Ω P}

private def seedProjection (p : (Ω × Seed) × SpaceTime) : Ω × SpaceTime := (p.1.1, p.2)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
theorem StochasticBasis.measurable_seedFst
    (hν : ∀ e, ν {e} ≠ 0) (t : ℝ) (_ : 0 ≤ t) :
    Measurable[(F.withDiscreteSeeds hν).filtration t, F.filtration t] Prod.fst :=
  measurable_fst

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
theorem StochasticBasis.measurable_seedProjection (hν : ∀ e, ν {e} ≠ 0) :
    Measurable[(F.withDiscreteSeeds hν).predictable, F.predictable]
      (seedProjection (Ω := Ω) (Seed := Seed)) :=
  StochasticBasis.measurable_predictableSample (F.measurable_seedFst hν)

/-- The original integrand lifted to a filtration with independent
discrete seeds remains predictable and square-integrable. -/
noncomputable def PredictableL2.withDiscreteSeeds (g : PredictableL2 F) (hν : ∀ e, ν {e} ≠ 0) :
    PredictableL2 (F.withDiscreteSeeds hν) :=
  g.pullback (measurePreserving_fst (μ := P) (ν := ν)) (F.measurable_seedFst hν)

/-- Pulling back the noise and the integrand gives the same Walsh
integral on the space with independent discrete seeds. -/
theorem WhiteNoise.walshIntegral_withDiscreteSeeds_ae_eq (W : WhiteNoise F)
    (hν : ∀ e, ν {e} ≠ 0) (g : PredictableL2 F) :
    ((W.withDiscreteSeeds hν).walshIntegral.integral (g.withDiscreteSeeds hν) : Ω × Seed → ℝ)
      =ᵐ[P.prod ν] fun p => W.walshIntegral.integral g p.1 :=
  W.walshIntegral_pullback_ae_eq (W.withDiscreteSeeds hν)
    (measurePreserving_fst (μ := P) (ν := ν)) (F.measurable_seedFst hν) (fun _ => ae_eq_refl _) g

end SBM

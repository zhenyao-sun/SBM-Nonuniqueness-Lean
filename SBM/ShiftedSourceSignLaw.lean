import SBM.SourceSignChoice
import SBM.CanonicalNoiseRealization

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {F : StochasticBasis Ω P}

/-- If the two sign-dependent changes of measure give white noise,
their joint sign and shifted-noise record is the fair coin product
with the canonical noise law. -/
theorem sourceSignChoice_map_shiftedNoise {plus minus : Ω → ℝ}
    (hp : Measurable plus) (hm : Measurable minus)
    (hp₀ : ∀ᵐ ω ∂P, 0 < plus ω) (hm₀ : ∀ᵐ ω ∂P, 0 < minus ω)
    [IsProbabilityMeasure (likelihoodMeasure P plus)] [IsProbabilityMeasure (likelihoodMeasure P minus)]
    (Wplus : WhiteNoise (F.ofLikelihood hp hp₀)) (Wminus : WhiteNoise (F.ofLikelihood hm hm₀)) :
    (sourceSignChoice P plus minus).map
      (fun p : Bool × Ω => (p.1, if p.1 then Wplus.canonicalSample p.2 else Wminus.canonicalSample p.2)) =
    ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)).prod gaussianNoiseMeasure := by
  have hmapPlus := Wplus.measurePreserving_canonicalSample
  have hmapMinus := Wminus.measurePreserving_canonicalSample
  let Z (p : Bool × Ω) := (p.1, if p.1 then Wplus.canonicalSample p.2 else Wminus.canonicalSample p.2)
  have hZ : Measurable Z := by
    refine measurable_fst.prodMk ?_
    have htrue : MeasurableSet {p : Bool × Ω | p.1 = true} :=
      measurable_fst (measurableSet_singleton true)
    exact Measurable.ite htrue
      (hmapPlus.measurable.comp measurable_snd) (hmapMinus.measurable.comp measurable_snd)
  have hpair (e : Bool) : Measurable (Prod.mk e : Ω → Bool × Ω) :=
    measurable_const.prodMk measurable_id
  change (sourceSignChoice P plus minus).map Z = _
  rw [sourceSignChoice, Measure.map_smul, Measure.map_add _ _ hZ,
    Measure.map_map hZ (hpair true), Measure.map_map hZ (hpair false)]
  have hplus : Z ∘ (Prod.mk true : Ω → Bool × Ω) = Prod.mk true ∘ Wplus.canonicalSample := by
    funext ω
    simp [Z]
  have hminus : Z ∘ (Prod.mk false : Ω → Bool × Ω) = Prod.mk false ∘ Wminus.canonicalSample := by
    funext ω
    simp [Z]
  have hpC (e : Bool) : Measurable (Prod.mk e : GaussianNoiseSample → Bool × GaussianNoiseSample) :=
    measurable_const.prodMk measurable_id
  rw [hplus, hminus, ← Measure.map_map (hpC true) hmapPlus.measurable,
    ← Measure.map_map (hpC false) hmapMinus.measurable,
    hmapPlus.map_eq, hmapMinus.map_eq, Measure.prod_smul_left, Measure.add_prod, Measure.dirac_prod,
    Measure.dirac_prod]

end SBM

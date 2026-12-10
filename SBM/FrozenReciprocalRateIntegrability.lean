import SBM.FrozenGapTestCompensation
import SBM.FrozenInitialConditioning

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The reciprocal cross rate is integrable in space-time after
conditioning the terminal likelihood on a selected freeze event. -/
theorem PredictableL2.integrable_selected_reciprocal_crossRate
    {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (k g : PredictableL2 F)
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {B : ℝ} (hdB : ∀ ω, ‖d ω‖ ≤ B)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ ω, 0 ≤ D T ω) (hMean : (∫ ω, D T ω ∂P) = 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    {δ : ℝ} (hδ : 0 < δ)
    (hCut : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)),
      d z.1 * k.crossRate g z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1)
    {E : Set Ω} (hEQ : likelihoodMeasure P (D T) E ≠ 0) :
    let Q := likelihoodMeasure P (D T)
    Integrable (fun z : Ω × ℝ => d z.1 * k.crossRate g z.1 z.2 / D z.2 z.1)
      ((Q[|E]).prod (volume.restrict (Ioc a T))) := by
  intro Q
  let ν : Measure ℝ := volume.restrict (Ioc a T)
  let γ (ω : Ω) (r : ℝ) := d ω * k.crossRate g ω r
  have hγI : Integrable (uncurry γ) (P.prod ν) := (k.integrable_crossRate g ha).bdd_mul
    ((hd.mono (F.filtration.le a)).measurable.comp measurable_fst).aestronglyMeasurable ⟨B, fun z => hdB z.1⟩
  have hγM (t : ℝ) (ht : t ∈ Icc a T) : Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then γ z.1 z.2 else 0) :=
    k.measurable_history_scaled_crossRate g ha ht.1 hd
  have he := SelectionReciprocalPrimitive.reciprocal_primitive_inputs_on F.filtration haT hδ
    ((hD.adapted T).mono (F.filtration.le T)).measurable (hD.integrable T) hD₀ hMean D γ
    (fun t ht => (hD.condExp_ae_eq ht.2).symm) hDm hγM hγI hCut
  exact integrable_cond_initial_event_prod ν hEQ he.2.2.1

end SBM

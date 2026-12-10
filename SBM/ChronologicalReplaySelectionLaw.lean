import SBM.ChronologicalReplayObservationLaw

open MeasureTheory Filter Set
open SBM.SelectionSignLaw SBM.SelectionSignProjection

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} {μ : Measure Base} [SFinite μ]

/-- Exact event probabilities survive the fixed-sign likelihood
transport and averaging over the fair sign array. -/
theorem chronologicalSignChoice_replay_event_probability
    {n : ℕ} (L : Signs n → Ω → ℝ)
    (hfin : ∀ e, IsFiniteMeasure (likelihoodMeasure P (L e)))
    (base : Signs n → Ω → Base)
    (hBase : ∀ e, MeasurePreserving (base e) (likelihoodMeasure P (L e)) μ)
    (chosen : Signs n → Set Base) (hChosen : ∀ e, MeasurableSet (chosen e))
    (original : Set Ω) (hOriginal : MeasurableSet original)
    (hMarginal : (chronologicalSignChoice P L).map Prod.snd = P)
    (hMatch : ∀ e, (base e ⁻¹' chosen e : Set Ω) =ᵐ[likelihoodMeasure P (L e)] original) :
    ((fairSigns n).prod μ) {a : Signs n × Base | a.2 ∈ chosen a.1} = P original := by
  let f (a : Signs n × Base) := (chosen a.1).indicator (fun _ => (1 : ℝ)) a.2
  let g (ω : Ω) := original.indicator (fun _ => (1 : ℝ)) ω
  have hf : Measurable f :=
    measurable_from_prod_countable_right fun e => measurable_const.indicator (hChosen e)
  have hg : Measurable g := measurable_const.indicator hOriginal
  have he (e : Signs n) : (fun ω => f (e, base e ω)) =ᵐ[likelihoodMeasure P (L e)] g := by
    filter_upwards [hMatch e] with ω hω
    change (ω ∈ base e ⁻¹' chosen e) = (ω ∈ original) at hω
    simp only [mem_preimage] at hω
    by_cases h : ω ∈ original
    · have h' : base e ω ∈ chosen e := hω.symm ▸ h
      simp only [f, g, indicator_of_mem h, indicator_of_mem h']
    · have h' : base e ω ∉ chosen e := fun hi => h (hω ▸ hi)
      simp only [f, g, indicator_of_notMem h, indicator_of_notMem h']
  have hL := chronologicalSignChoice_replay_observation_law L hfin base hBase f hf g hg hMarginal he
  have hA : f ⁻¹' ({1} : Set ℝ) = {a : Signs n × Base | a.2 ∈ chosen a.1} := by
    ext a
    by_cases h : a.2 ∈ chosen a.1 <;> simp [f, h]
  have hB : g ⁻¹' ({1} : Set ℝ) = original := by
    ext a
    by_cases h : a ∈ original <;> simp [g, h]
  have h : (((fairSigns n).prod μ).map f) {1} = (P.map g) {1} :=
    congrArg (fun d : Measure ℝ => d {1}) hL
  rw [Measure.map_apply hf (measurableSet_singleton _), Measure.map_apply hg (measurableSet_singleton _), hA, hB] at h
  exact h

end SBM

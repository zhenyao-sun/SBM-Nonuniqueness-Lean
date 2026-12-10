import SBM.CriticalTiltedLogLimit
import SBM.ConditionalHeatInitialEvent

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

/-- The lower-tail and conditional mean bounds for the upper-clipped
gap log increment survive conditioning on a selected past event. -/
theorem condExp_tilted_log_bounds_on_initial_event
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (hD₀ : ∀ r ω, 0 ≤ D r ω) (hDT : (∫ ω, D T ω ∂P) = 1) {K : ℝ} (hK : 0 ≤ K)
    {E : Set Ω} (hE : MeasurableSet[F s] E) (hEQ : likelihoodMeasure P (D T) E ≠ 0) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let L (ω : Ω) := min K (Real.log (D t ω / D s ω))
    Integrable L Q₀ ∧ ((fun _ : Ω => (-1 : ℝ)) ≤ᵐ[Q₀] Q₀[L | F s]) ∧
      (∀ u : ℝ, 0 ≤ u →
        Q₀[({ω | L ω < -u} : Set Ω).indicator (fun _ => (1 : ℝ)) | F s]
          ≤ᵐ[Q₀] fun _ => Real.exp (-u)) := by
  intro Q Q₀ L
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  have hAc : Q₀ ≪ Q := cond_absolutelyContinuous
  obtain ⟨hI, hMean, hTail⟩ := condExp_tilted_log_bounds F hD hst htT hD₀ hDT hK
  have hLm : Measurable L := measurable_const.min (Real.measurable_log.comp
    (((hD.adapted t).mono (F.le t)).measurable.div ((hD.adapted s).mono (F.le s)).measurable))
  have hCE (X : Ω → ℝ) (hX : Integrable X Q) :
      Q₀[X | F s] =ᵐ[Q₀] Q[X | F s] :=
    condExp_cond_event_of_condExp (F.le s) hE hEQ hX integrable_condExp
      stronglyMeasurable_condExp EventuallyEq.rfl
  refine ⟨integrable_cond_initial_event hEQ hI, ?_, ?_⟩
  · filter_upwards [hAc.ae_le hMean, hCE L hI] with ω h he
    rw [he]
    exact h
  · intro u hu
    let X := ({ω | L ω < -u} : Set Ω).indicator (fun _ => (1 : ℝ))
    have hi : Integrable X Q := (integrable_const _).indicator (measurableSet_lt hLm measurable_const)
    exact (hCE X hi).le.trans (hAc.ae_le (hTail u hu))

end SBM

import SBM.ChronologicalReplayObservationLaw

open MeasureTheory Set Filter Function
open SBM.SelectionSignLaw SBM.SelectionSignProjection

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {μ : Measure Base} [IsProbabilityMeasure μ]

/-- A bounded reference observation gives the same bound on its
canonical copy under the common base and fair-sign law. -/
theorem fairSign_ae_bound_of_fixedSign {n : ℕ} (Q : Signs n → Measure Ω)
    (base : Signs n → Ω → Base) (hBase : ∀ e, MeasurePreserving (base e) (Q e) μ)
    (read : Signs n → Base → ℝ) (hRead : ∀ e, Measurable (read e))
    (X : Signs n → Ω → ℝ) (hEq : ∀ e, read e ∘ base e =ᵐ[Q e] X e)
    {C : ℝ} (hX : ∀ e, ∀ᵐ ω ∂Q e, |X e ω| ≤ C) :
    ∀ᵐ p ∂(fairSigns n).prod μ, |read p.1 p.2| ≤ C := by
  have hReadM : Measurable (fun p : Signs n × Base => read p.1 p.2) :=
    measurable_from_prod_countable_right fun e => hRead e
  have hM : MeasurableSet {p : Signs n × Base | |read p.1 p.2| ≤ C} := by
    simp only [abs_le]
    exact (measurableSet_le measurable_const hReadM).inter (measurableSet_le hReadM measurable_const)
  apply (Measure.ae_prod_iff_ae_ae hM).2
  apply ae_of_all
  intro e
  rw [← (hBase e).map_eq]
  have hm : MeasurableSet {a : Base | |read e a| ≤ C} := by
    simp only [abs_le]
    exact (measurableSet_le measurable_const (hRead e)).inter (measurableSet_le (hRead e) measurable_const)
  apply (ae_map_iff (hBase e).measurable.aemeasurable hm).2
  filter_upwards [hX e, hEq e] with ω hω he
  change read e (base e ω) = X e ω at he
  rwa [he]

/-- The expectation of a bounded canonical observation equals the
fair mean of its expectations in the fixed-sign reference laws. -/
theorem fairSign_integral_of_fixedSign {n : ℕ} (Q : Signs n → Measure Ω)
    (base : Signs n → Ω → Base) (hBase : ∀ e, MeasurePreserving (base e) (Q e) μ)
    (read : Signs n → Base → ℝ) (hRead : ∀ e, Measurable (read e))
    (X : Signs n → Ω → ℝ) (hEq : ∀ e, read e ∘ base e =ᵐ[Q e] X e)
    {C : ℝ} (hX : ∀ e, ∀ᵐ ω ∂Q e, |X e ω| ≤ C) :
    (∫ p, read p.1 p.2 ∂(fairSigns n).prod μ) = signMean (fun e => ∫ ω, X e ω ∂Q e) := by
  have hM : Measurable (fun p : Signs n × Base => read p.1 p.2) :=
    measurable_from_prod_countable_right fun e => hRead e
  have hi := Integrable.of_bound hM.aestronglyMeasurable C
    ((fairSign_ae_bound_of_fixedSign Q base hBase read hRead X hEq hX).mono fun p hp =>
      by simpa only [Real.norm_eq_abs] using hp)
  rw [integral_prod _ hi, integral_fairSigns]
  congr 1
  funext e
  rw [← (hBase e).map_eq, integral_map (hBase e).measurable.aemeasurable (hRead e).aestronglyMeasurable]
  exact integral_congr_ae (hEq e)

end SBM

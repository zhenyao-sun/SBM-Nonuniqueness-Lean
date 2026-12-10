import SBM.RegularizedReplayComparison

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Continue the actual regularized replay without additional forcing
after a deterministic cut. Its history agrees with the original replay
through the cut, on the original white noise. -/
theorem RegularizedReplayState.exists_freeze
    {η : ℝ} (hη : 0 < η) {d : BoundedPredictableField F}
    (U : RegularizedReplayState W η d) {s : ℝ} (hs : 0 ≤ s) :
    ∃ V : RegularizedReplayState W η d,
      V.control = stopControl (fun _ => s) U.control ∧
      (∀ ω x, V.field ω 0 x = d.val ω 0 x) ∧
      ∀ t > 0, t ≤ s → ∀ x, ∀ᵐ ω ∂P, U.field ω t x = V.field ω t x := by
  let τ : Ω → ℝ := fun _ => s
  have hτ := isStoppingTime_const F.filtration s
  obtain ⟨v, hv, hv₀, hMom, hMild⟩ := W.exists_global_stopped_controlled_regularized hη d
    (τ := τ) hτ (fun _ => hs) U.control U.control_predictable U.bound_nonneg U.control_bound
  let V : RegularizedReplayState W η d :=
    { control := stopControl τ U.control
      field := v
      bound := U.bound
      bound_nonneg := U.bound_nonneg
      control_bound := fun ω t x => by
        unfold stopControl
        split
        · exact U.control_bound ω t x
        · simpa only [abs_zero] using U.bound_nonneg
      control_predictable :=
        F.predictable_stopControl hτ (fun _ => hs) U.control U.control_predictable
      field_predictable := hv
      moments := hMom
      mild := hMild }
  obtain ⟨_, _, hU⟩ := U.moments s
  obtain ⟨_, _, hV⟩ := V.moments s
  have hEq := W.regularized_ae_agrees_throughStoppingTime hτ (fun _ => hs) hη d
    U.control V.control U.field V.field (fun ω t x ht => by
      change U.control ω t x = if t ≤ s then U.control ω t x else 0
      rw [if_pos ht]) V.control_predictable V.bound_nonneg V.control_bound
    U.field_predictable V.field_predictable hs hU hV
    (fun t ht _ x => U.mild t ht x) (fun t ht _ x => V.mild t ht x)
  exact ⟨V, rfl, fun ω x => hv₀ ω 0 x le_rfl,
    fun t ht htS x => (hEq t ht htS x).mono fun ω he => he htS⟩

end SBM

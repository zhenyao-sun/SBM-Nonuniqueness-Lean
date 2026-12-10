import SBM.RegularizedReplayState

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- A replay state can use its specified initial field at nonpositive
times. The positive-time field, its source and its Walsh equation agree
exactly with the original replay. -/
theorem RegularizedReplayState.exists_initial_version
    {η : ℝ} {d : BoundedPredictableField F} (U : RegularizedReplayState W η d) :
    ∃ V : RegularizedReplayState W η d, V.control = U.control ∧
      (∀ ω t x, t ≤ 0 → V.field ω t x = d.val ω t x) ∧
      ∀ ω t x, 0 < t → V.field ω t x = U.field ω t x := by
  let v : Field Ω := fun ω t x => if t ≤ 0 then d.val ω t x else U.field ω t x
  have hv (ω : Ω) (t x : ℝ) (ht : 0 < t) : v ω t x = U.field ω t x := if_neg ht.not_ge
  have hvPred : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) :=
    Measurable.ite (F.predictable_throughStoppingTime (isStoppingTime_const F.filtration (0 : ℝ))
      (fun _ => le_rfl)) d.predictable U.field_predictable
  have hMom (T : ℝ) : ∃ M ≥ (0 : ℝ), ∀ p : SpaceTime, p.1 ≤ T →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M := by
    obtain ⟨B, hB, hU⟩ := U.moments T
    obtain ⟨M, hM, hd⟩ := d.exists_integral_sq_bound
    refine ⟨max B M, hB.trans (le_max_left _ _), fun p hp => ?_⟩
    by_cases ht : p.1 ≤ 0
    · exact ⟨by simpa only [v, if_pos ht] using (d.squareIntegrable p).integrable_sq,
        by simpa only [v, if_pos ht] using (hd p).trans (le_max_right B M)⟩
    · exact ⟨by simpa only [v, if_neg ht] using (hU p hp).1,
        by simpa only [v, if_neg ht] using (hU p hp).2.trans (le_max_left B M)⟩
  have hMild (t : ℝ) (ht : 0 < t) (x : ℝ) : ControlledMildAt W η d U.control v t x := by
    obtain ⟨g, hg, hEq⟩ := U.mild t ht x
    have hG : g.val = regularizedConvolutionIntegrand η v t x := by
      rw [hg]
      funext p
      change convolutionKernel t x p.2 * regularizedCoeff η (U.field p.1 p.2.1 p.2.2) =
        convolutionKernel t x p.2 * regularizedCoeff η (v p.1 p.2.1 p.2.2)
      by_cases hp : 0 < p.2.1 ∧ p.2.1 < t
      · rw [hv _ _ _ hp.1]
      · simp [convolutionKernel, hp]
    refine ⟨g, hG, ?_⟩
    filter_upwards [hEq] with ω he
    have hD : driftConvolution (regularizedDriftSource η U.control v) ω t x =
        driftConvolution (regularizedDriftSource η U.control U.field) ω t x := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        by_cases hp : 0 < p.1 ∧ p.1 < t
        · simp [regularizedDriftSource, hv _ _ _ hp.1]
        · simp [convolutionKernel, hp]
    rwa [hv _ _ _ ht, hD]
  let V : RegularizedReplayState W η d :=
    { control := U.control
      field := v
      bound := U.bound
      bound_nonneg := U.bound_nonneg
      control_bound := U.control_bound
      control_predictable := U.control_predictable
      field_predictable := hvPred
      moments := hMom
      mild := hMild }
  exact ⟨V, rfl, fun ω t x ht => if_pos ht, hv⟩

end SBM

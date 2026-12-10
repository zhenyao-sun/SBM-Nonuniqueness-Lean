import SBM.RegularizedControlledGlobal

open MeasureTheory Set

namespace SBM

open private BoundedPredictableField.add BoundedPredictableField.exists_drift_field
  from SBM.RegularizedControlled

/-- Solve the regularized equation on the supplied white noise with a
prescribed predictable additive source. A uniform source second moment
is enough on a fixed time horizon. -/
theorem WhiteNoise.exists_regularized_prescribed_forcing
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    (d : BoundedPredictableField F) (S : Field Ω)
    (hS : Measurable[F.predictable] (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2))
    {M : ℝ} (hi : ∀ p : SpaceTime, Integrable (fun ω => S ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, S ω p.1 p.2 ^ 2 ∂P) ≤ M) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ B : ℝ, ∃ R ≥ (0 : ℝ), ∀ p : SpaceTime, p.1 ≤ B →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ R) ∧
      ∀ t ∈ Ioc 0 T, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω +
          driftConvolution S ω t x := by
  obtain ⟨D, hD⟩ := BoundedPredictableField.exists_drift_field S hS hi hb (a := 0) le_rfl hT
  obtain ⟨u, hu, hu₀, hUm, hMild⟩ :=
    W.exists_global_controlled_regularized hη (BoundedPredictableField.add d D) (fun _ _ _ => 0)
      measurable_const (B := 0) le_rfl (by simp)
  have hVal (ω : Ω) (t x : ℝ) :
      (BoundedPredictableField.add d D).val ω t x = d.val ω t x + (if t ∈ Ioc 0 T then driftConvolution S ω t x else 0) := by
    change d.val ω t x + D.val ω t x = _
    rw [hD]
  refine ⟨u, hu, fun ω t x ht => ?_, hUm, fun t ht x => ?_⟩
  · rw [hu₀ ω t x ht, hVal, if_neg (fun h => (not_lt_of_ge ht) h.1), add_zero]
  · obtain ⟨g, hg, hEq⟩ := hMild t ht.1 x
    refine ⟨g, hg, hEq.mono fun ω hw => ?_⟩
    have hZero : driftConvolution (regularizedDriftSource η (fun _ _ _ => 0) u) ω t x = 0 := by
      simp [driftConvolution, regularizedDriftSource]
    rw [hVal, if_pos ht, hZero, add_zero] at hw
    exact hw.trans (add_right_comm _ _ _)

end SBM

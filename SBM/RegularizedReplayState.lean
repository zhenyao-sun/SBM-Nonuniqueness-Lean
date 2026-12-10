import SBM.RandomSourceReplay
import SBM.RegularizedAgreementAE

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical
open SBM.SelectionSourceBudget SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- A predictable bounded source control and its globally defined
regularized mild solution on a fixed noise and initial term. -/
structure RegularizedReplayState (W : WhiteNoise F) (η : ℝ) (d : BoundedPredictableField F) where
  control : Field Ω
  field : Field Ω
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  control_bound : ∀ ω t y, |control ω t y| ≤ bound
  control_predictable : Measurable[F.predictable] (fun z : Ω × SpaceTime => control z.1 z.2.1 z.2.2)
  field_predictable : Measurable[F.predictable] (fun z : Ω × SpaceTime => field z.1 z.2.1 z.2.2)
  moments : ∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
    Integrable (fun ω => field ω p.1 p.2 ^ 2) P ∧ (∫ ω, field ω p.1 p.2 ^ 2 ∂P) ≤ M
  mild : ∀ t > 0, ∀ y, ControlledMildAt W η d control field t y

/-- The chronological replay starts from the uncontrolled evolution. -/
theorem WhiteNoise.exists_regularizedReplayStart (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    (d : BoundedPredictableField F) :
    ∃ U : RegularizedReplayState W η d, U.control = fun _ _ _ => 0 := by
  obtain ⟨u, hum, _, hU, hM⟩ := W.exists_global_controlled_regularized hη d (fun _ _ _ => 0)
    measurable_const le_rfl (fun _ _ _ => by simp)
  exact ⟨⟨fun _ _ _ => 0, u, 0, le_rfl, fun _ _ _ => by simp, measurable_const, hum, hU, hM⟩, rfl⟩

set_option maxHeartbeats 850000 in
/-- One chronological step adds the selected stopped control to the
supplied history. The actual field through the start time remains
the same, and the new stop is recovered from the new field. -/
theorem RegularizedReplayState.exists_selected_step
    {W : WhiteNoise F} {η : ℝ} (hη : 0 < η) {d : BoundedPredictableField F}
    (U : RegularizedReplayState W η d) {s m D a R Rw RX : ℝ} (hs : 0 ≤ s) (hm : 0 < m)
    {A : Set Ω} (hA : MeasurableSet[F.filtration s] A)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hXb : ∀ ω, |X ω| ≤ RX)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hL : LipschitzWith Lw w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) :
    ∃ (V : RegularizedReplayState W η d) (b : Field Ω) (τ : Ω → ℝ)
      (B C : ℝ → Ω → ℝ) (H : Ω → ℝ → ℝ),
      (∀ ω t y, V.control ω t y = U.control ω t y + b ω t y) ∧
      (∀ t > 0, t ≤ s → ∀ y, ∀ᵐ ω ∂P, U.field ω t y = V.field ω t y) ∧
      IsStoppingTime F.filtration τ ∧ (∀ ω, τ ω ∈ Icc s (s + m)) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ t, B t =ᵐ[P] W.walshProcess
        (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right hm.le) hm hX
          hL.continuous.measurable hunit) t) ∧
      (∀ ω, ContinuousOn (fun t => C t ω) (Icc s (s + m))) ∧
      (∀ ω t, t ∈ Icc s (s + m) →
        C t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C r ω)) ∧
      (∀ ω, IntervalIntegrable (H ω) volume s (s + m)) ∧
      (∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, sourceBump m (X ω) w y * regularizedCoeff η (V.field ω r y)) ∧
      (∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C t ω) (H ω)) ∧
      (∀ ω t y, b ω t y = if ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω then
        clippedTiltDrift a (C t ω) * sourceBump m (X ω) w y else 0) := by
  obtain ⟨B, C, C', _, v, b, _, H, τ, hBc, _, hBe, hCc, hCe, hHi, hτH,
    _, hτ, hτb, _, _, hCC, hH, hb, hbm, hv, hV, _, hVm⟩ :=
    W.exists_selectedCenter_stoppedReplay (a := a) (D := D) hη hs hm d U.control
      U.control_predictable U.bound_nonneg U.control_bound hA hX hXb hL hR hw₀ hunit hRw hwb
  let β := (2 * |a|) * (m ^ (-(1 / 4 : ℝ)) * Rw)
  have hβ : 0 ≤ β := by unfold β; positivity
  have hbf (ω : Ω) (t y : ℝ) : b ω t y =
      if ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω then
        clippedTiltDrift a (C t ω) * sourceBump m (X ω) w y else 0 := by
    rw [hb]
    by_cases h : ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω
    · rw [if_pos h, if_pos h, hCC ω t ⟨h.2.1.1.le, h.2.2⟩]
    · rw [if_neg h, if_neg h]
  have hbb (ω : Ω) (t y : ℝ) : |b ω t y| ≤ β := by
    rw [hbf]
    by_cases h : ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω
    · rw [if_pos h, abs_mul, sourceBump, abs_mul, abs_of_nonneg (Real.rpow_nonneg hm.le _)]
      exact mul_le_mul (abs_clippedTiltDrift_le a _)
        (mul_le_mul_of_nonneg_left (hwb _) (Real.rpow_nonneg hm.le _))
        (mul_nonneg (Real.rpow_nonneg hm.le _) (abs_nonneg _)) (by positivity)
    · simpa only [if_neg h, abs_zero] using hβ
  let V : RegularizedReplayState W η d :=
    { control := fun ω t y => U.control ω t y + b ω t y
      field := v
      bound := U.bound + β
      bound_nonneg := add_nonneg U.bound_nonneg hβ
      control_bound := fun ω t y => (abs_add_le _ _).trans
        (add_le_add (U.control_bound ω t y) (hbb ω t y))
      control_predictable := U.control_predictable.add hbm
      field_predictable := hv
      moments := hV
      mild := hVm }
  have hbefore (ω : Ω) (t y : ℝ) (ht : t ≤ s) : U.control ω t y = V.control ω t y := by
    have hn : ¬(ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω) := fun h => ht.not_gt h.2.1.1
    change _ = U.control ω t y + b ω t y
    rw [hbf, if_neg hn, add_zero]
  obtain ⟨_, _, hU⟩ := U.moments s
  obtain ⟨_, _, hV'⟩ := V.moments s
  have hfield := W.regularized_ae_agrees_throughStoppingTime (isStoppingTime_const F.filtration s)
    (fun _ => hs) hη d U.control V.control U.field V.field hbefore V.control_predictable
    V.bound_nonneg V.control_bound U.field_predictable V.field_predictable hs hU hV'
    (fun t ht _ y => U.mild t ht y) (fun t ht _ y => V.mild t ht y)
  exact ⟨V, b, τ, B, C, H, fun _ _ _ => rfl,
    fun t ht hts y => (hfield t ht hts y).mono fun _ h => h hts, hτ, hτb, hBc, hBe, hCc, hCe,
    hHi, hH, hτH, hbf⟩

/-- Agreement of accumulated controls on one conull event identifies
the reference field at every positive fixed observation, including
times beyond the last source slot. -/
theorem RegularizedReplayState.ae_field_eq_of_control {W : WhiteNoise F} {η : ℝ}
    (hη : 0 < η) {d : BoundedPredictableField F} (U : RegularizedReplayState W η d)
    {b v : Field Ω}
    (hb : ∀ᵐ ω ∂P, ∀ r y, 0 < r → b ω r y = U.control ω r y)
    (hV : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (hM : ∀ T : ℝ, ∃ M : ℝ, ∀ p : SpaceTime, p.1 ≤ T →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hv : ∀ t > 0, ∀ x, ControlledMildAt W η d b v t x) :
    ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, v ω t x = U.field ω t x := by
  intro t ht x
  obtain ⟨_, hM⟩ := hM t
  obtain ⟨_, _, hU⟩ := U.moments t
  have he := W.regularized_ae_agrees_throughStoppingTime_of_ae (isStoppingTime_const F.filtration t)
    (fun _ => ht.le) hη d b U.control v U.field (hb.mono fun _ h r y hr _ => h r y hr)
    U.control_predictable U.bound_nonneg U.control_bound hV U.field_predictable ht.le hM hU
    (fun t ht _ => hv t ht) (fun t ht _ => U.mild t ht)
  exact (he t ht le_rfl x).mono fun _ h => h le_rfl

end SBM

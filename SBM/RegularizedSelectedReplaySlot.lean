import SBM.RegularizedReplayUniqueness
import SBM.ControlledMildPullback
import SBM.PredictableContinuousControl

open MeasureTheory Filter Set
open scoped Classical
open SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The source multiplier on one selected slot. -/
noncomputable def selectedReplayControl {Ω : Type} (A : Set Ω) (s m a : ℝ)
    (w : Ω → ℝ → ℝ) (C : ℝ → Ω → ℝ) (τ : Ω → ℝ) : Field Ω :=
  fun ω r y => if ω ∈ A ∧ r ∈ Ioc s (s + m) ∧ r ≤ τ ω then
    clippedTiltDrift a (C r ω) * w ω y else 0

omit [IsProbabilityMeasure P] in
/-- The clipped source is predictable for a predictable slot weight,
a start-measurable selection event and a continuous adapted coordinate. -/
theorem StochasticBasis.predictable_selectedReplayControl
    (F : StochasticBasis Ω P) {s m a : ℝ} (hs : 0 ≤ s)
    {A : Set Ω} (hA : MeasurableSet[F.filtration s] A)
    (w : Ω → ℝ → ℝ) (g : PredictableL2 F)
    (hg : g.val = fun z => spatialWeightIntegrand (w z.1) s (s + m) z.2)
    (C : ℝ → Ω → ℝ) (hCm : ∀ t ∈ Icc s (s + m), Measurable[F.filtration t] (C t))
    (hCc : ∀ ω, ContinuousOn (fun t => C t ω) (Icc s (s + m)))
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime =>
      selectedReplayControl A s m a w C τ z.1 z.2.1 z.2.2) := by
  let T := s + m
  let gA := g.restrict (futureEvent A s) (F.predictable_futureEvent A s hs hA)
  let b (ω : Ω) (r y : ℝ) := clippedTiltControl s T a C (fun _ => 1) ω r y * gA.val (ω, r, y)
  have hC := F.predictable_continuousControl (T := T) hs (fun t ω => clippedTiltDrift a (C t ω))
    (fun _ => (1 : ℝ))
    (fun t ht => (lipschitz_clippedTiltDrift a).continuous.measurable.comp (hCm t ht))
    (fun ω => (lipschitz_clippedTiltDrift a).continuous.comp_continuousOn (hCc ω)) measurable_const
  have hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) :=
    hC.mul gA.predictable
  have he : selectedReplayControl A s m a w C τ = stopControl τ b := by
    funext ω r y
    have hgA : gA.val (ω, r, y) = (futureEvent A s).indicator
        (fun z => spatialWeightIntegrand (w z.1) s T z.2) (ω, r, y) := by
      change (futureEvent A s).indicator g.val (ω, r, y) = _
      rw [hg]
    by_cases hτr : r ≤ τ ω
    · by_cases hr : r ∈ Ioc s T
      · by_cases ha : ω ∈ A
        · have hFut : (ω, r, y) ∈ futureEvent A s := ⟨ha, hr.1, mem_univ _⟩
          have hOn : ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω := ⟨ha, hr, hτr⟩
          rw [selectedReplayControl, if_pos hOn]
          simp only [stopControl, b, clippedTiltControl, if_pos hτr, if_pos hr,
            hgA, indicator_of_mem hFut, spatialWeightIntegrand, indicator_of_mem hr, mul_one]
        · have hFut : (ω, r, y) ∉ futureEvent A s := fun h => ha h.1
          have hOff : ¬(ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω) := fun h => ha h.1
          rw [selectedReplayControl, if_neg hOff]
          simp only [stopControl, b, if_pos hτr, hgA,
            indicator_of_notMem hFut, mul_zero]
      · have hOff : ¬(ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω) := fun h => hr h.2.1
        rw [selectedReplayControl, if_neg hOff]
        simp only [stopControl, b, clippedTiltControl, if_pos hτr, if_neg hr, zero_mul]
    · have hOff : ¬(ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω) := fun h => hτr h.2.2
      rw [selectedReplayControl, if_neg hOff, stopControl, if_neg hτr]
  rw [he]
  exact F.predictable_stopControl hτ hτ₀ b hb

/-- The actual local trace used to identify a selected regularized
source by its noise, its earlier control and the selection data. -/
structure RegularizedSelectedReplaySlot (W : WhiteNoise F) (η s m D a : ℝ)
    (d : BoundedPredictableField F) (prior : Field Ω) (A : Set Ω)
    (w : Ω → ℝ → ℝ) (B : ℝ → Ω → ℝ) where
  coordinate : ℝ → Ω → ℝ
  field : Field Ω
  rate : Ω → ℝ → ℝ
  stopping : Ω → ℝ
  stopping_time : IsStoppingTime F.filtration stopping
  stopping_mem : ∀ ω, stopping ω ∈ Icc s (s + m)
  stopping_spec : ∀ᵐ ω ∂P, stopping ω = sourceStopTime m s D (fun t => coordinate t ω) (rate ω)
  coordinate_continuous : ∀ ω, ContinuousOn (fun t => coordinate t ω) (Icc s (s + m))
  coordinate_equation : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ∈ Icc s (stopping ω),
    coordinate t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (coordinate r ω)
  rate_integrable : ∀ ω, IntervalIntegrable (rate ω) volume s (s + m)
  rate_formula : ∀ᵐ ω ∂P, ∀ r, rate ω r = ∫ y, w ω y * regularizedCoeff η (field ω r y)
  control_predictable : Measurable[F.predictable] (fun z : Ω × SpaceTime =>
    prior z.1 z.2.1 z.2.2 + selectedReplayControl A s m a w coordinate stopping z.1 z.2.1 z.2.2)
  field_predictable : Measurable[F.predictable] (fun z : Ω × SpaceTime => field z.1 z.2.1 z.2.2)
  moment_bound : ∃ M : ℝ, ∀ p : SpaceTime, p.1 ≤ s + m →
    Integrable (fun ω => field ω p.1 p.2 ^ 2) P ∧ (∫ ω, field ω p.1 p.2 ^ 2 ∂P) ≤ M
  mild : ∀ t > 0, t ≤ s + m → ∀ x,
    ControlledMildAt W η d
      (fun ω r y => prior ω r y + selectedReplayControl A s m a w coordinate stopping ω r y) field t x

namespace RegularizedSelectedReplaySlot

/-- Two stopped traces of a selected slot agree at fixed sites and
have the same multiplier. The stops agree on the selection event. -/
theorem ae_eq {W : WhiteNoise F} {η s m D a : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hm : 0 < m)
    {d : BoundedPredictableField F} {prior : Field Ω} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hprior : ∀ ω t y, |prior ω t y| ≤ R₀)
    {A : Set Ω} {w : Ω → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ ω y, |w ω y| ≤ R)
    {B B' : ℝ → Ω → ℝ}
    (U : RegularizedSelectedReplaySlot W η s m D a d prior A w B)
    (V : RegularizedSelectedReplaySlot W η s m D a d prior A w B')
    (hBB' : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ∈ Icc s (s + m), B t ω = B' t ω) :
    (∀ᵐ ω ∂P, ω ∈ A → U.stopping ω = V.stopping ω) ∧
      (∀ t > 0, t ≤ s + m → ∀ y, ∀ᵐ ω ∂P, U.field ω t y = V.field ω t y) ∧
      (∀ᵐ ω ∂P, ∀ r y, selectedReplayControl A s m a w U.coordinate U.stopping ω r y =
        selectedReplayControl A s m a w V.coordinate V.stopping ω r y) := by
  obtain ⟨Mu, hMu⟩ := U.moment_bound
  obtain ⟨Mv, hMv⟩ := V.moment_bound
  have hV : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ∈ Icc s (V.stopping ω),
      V.coordinate t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (V.coordinate r ω) := by
    filter_upwards [V.coordinate_equation, hBB'] with ω he hb hA t ht
    rw [he hA t ht, hb hA t ⟨ht.1, ht.2.trans (V.stopping_mem ω).2⟩]
  obtain ⟨hStop, hField, hControl⟩ :=
    W.regularized_selectedWeight_replay_ae_eq hη hs hm D a d prior A hR₀ hprior hR hbound
      U.coordinate_continuous V.coordinate_continuous U.rate_integrable V.rate_integrable
      U.rate_formula V.rate_formula U.stopping_mem V.stopping_mem U.stopping_spec V.stopping_spec
      U.stopping_time V.stopping_time U.coordinate_equation hV V.control_predictable
      U.field_predictable V.field_predictable hMu hMv U.mild V.mild
  exact ⟨hStop, hField, hControl.mono fun _ he r y => add_left_cancel (he r y)⟩

/-- Almost-sure agreement of the prior multiplier, proposal, and
driving coordinate is enough to identify the stopped traces. -/
theorem ae_eq_of_inputs {W : WhiteNoise F} {η s m D a : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hm : 0 < m)
    {d : BoundedPredictableField F} {prior prior' : Field Ω} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hprior' : ∀ ω t y, |prior' ω t y| ≤ R₀)
    {A A' : Set Ω} {w w' : Ω → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ ω y, |w' ω y| ≤ R)
    {B B' : ℝ → Ω → ℝ}
    (U : RegularizedSelectedReplaySlot W η s m D a d prior A w B)
    (V : RegularizedSelectedReplaySlot W η s m D a d prior' A' w' B')
    (hprior : ∀ᵐ ω ∂P, ∀ t y, prior ω t y = prior' ω t y)
    (hA : A =ᵐ[P] A') (hw : w =ᵐ[P] w')
    (hBB' : ∀ᵐ ω ∂P, ω ∈ A' → ∀ t ∈ Icc s (s + m), B t ω = B' t ω) :
    (∀ᵐ ω ∂P, ω ∈ A' → U.stopping ω = V.stopping ω) ∧
      (∀ t > 0, t ≤ s + m → ∀ y, ∀ᵐ ω ∂P, U.field ω t y = V.field ω t y) ∧
      (∀ᵐ ω ∂P, ∀ r y, selectedReplayControl A s m a w U.coordinate U.stopping ω r y =
        selectedReplayControl A' s m a w' V.coordinate V.stopping ω r y) := by
  obtain ⟨Mu, hMu⟩ := U.moment_bound
  obtain ⟨Mv, hMv⟩ := V.moment_bound
  have hGate : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ A' := hA.mono fun _ h => iff_of_eq h
  have hU : ∀ᵐ ω ∂P, ω ∈ A' → ∀ t ∈ Icc s (U.stopping ω),
      U.coordinate t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (U.coordinate r ω) := by
    filter_upwards [U.coordinate_equation, hGate] with ω he hg ha
    exact he (hg.mpr ha)
  have hV : ∀ᵐ ω ∂P, ω ∈ A' → ∀ t ∈ Icc s (V.stopping ω),
      V.coordinate t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (V.coordinate r ω) := by
    filter_upwards [V.coordinate_equation, hBB'] with ω he hb ha t ht
    rw [he ha t ht, hb ha t ⟨ht.1, ht.2.trans (V.stopping_mem ω).2⟩]
  have hUrate : ∀ᵐ ω ∂P, ∀ r, U.rate ω r = ∫ y, w' ω y * regularizedCoeff η (U.field ω r y) := by
    filter_upwards [U.rate_formula, hw] with ω he hwω r
    rw [he r, hwω]
  have hUcontrol : ∀ᵐ ω ∂P, ∀ r y, selectedReplayControl A s m a w U.coordinate U.stopping ω r y =
      selectedReplayControl A' s m a w' U.coordinate U.stopping ω r y := by
    filter_upwards [hGate, hw] with ω hg hwω r y
    unfold selectedReplayControl
    rw [hg, hwω]
  have hMild (t : ℝ) (ht : 0 < t) (htT : t ≤ s + m) (y : ℝ) :
      ControlledMildAt W η d
        (fun ω r z => prior' ω r z + selectedReplayControl A' s m a w' U.coordinate U.stopping ω r z)
        U.field t y := by
    apply (U.mild t ht htT y).congr_control_sample_ae
    filter_upwards [hprior, hUcontrol] with ω hp hc r z _
    rw [hp r z, hc r z]
  obtain ⟨hStop, hField, hControl⟩ :=
    W.regularized_selectedWeight_replay_ae_eq hη hs hm D a d prior' A' hR₀ hprior' hR hbound
      U.coordinate_continuous V.coordinate_continuous U.rate_integrable V.rate_integrable
      hUrate V.rate_formula U.stopping_mem V.stopping_mem U.stopping_spec V.stopping_spec
      U.stopping_time V.stopping_time hU hV V.control_predictable
      U.field_predictable V.field_predictable hMu hMv hMild V.mild
  refine ⟨hStop, hField, ?_⟩
  filter_upwards [hUcontrol, hControl] with ω h₁ h₂ r y
  exact (h₁ r y).trans (add_left_cancel (h₂ r y))

/-- The slot trace transports with the noise, selection event, and
sample-dependent spatial weight. -/
noncomputable def pullback
    {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {F' : StochasticBasis Ξ Q} {W : WhiteNoise F} {W' : WhiteNoise F'}
    {η s m D a : ℝ} (hs : 0 ≤ s) {d : BoundedPredictableField F} {d' : BoundedPredictableField F'}
    {prior : Field Ω} {A : Set Ω} {w : Ω → ℝ → ℝ} {B : ℝ → Ω → ℝ}
    (U : RegularizedSelectedReplaySlot W η s m D a d prior A w B)
    {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hW : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ) (hd : d'.val = d.val ∘ ψ) :
    RegularizedSelectedReplaySlot W' η s m D a d' (prior ∘ ψ) (ψ ⁻¹' A) (w ∘ ψ) (fun t => B t ∘ ψ) where
  coordinate t := U.coordinate t ∘ ψ
  field := U.field ∘ ψ
  rate := U.rate ∘ ψ
  stopping := U.stopping ∘ ψ
  stopping_time := by
    intro t
    by_cases ht : 0 ≤ t
    · exact hF t ht (U.stopping_time t)
    · rw [show {ω : Ξ | (U.stopping ∘ ψ) ω ≤ t} = ∅ from
          eq_empty_iff_forall_notMem.mpr fun ω h =>
            ht (hs.trans ((U.stopping_mem (ψ ω)).1.trans h))]
      exact @MeasurableSet.empty Ξ (F'.filtration t)
  stopping_mem ω := U.stopping_mem (ψ ω)
  stopping_spec := Tendsto.eventually hψ.quasiMeasurePreserving.tendsto_ae U.stopping_spec
  coordinate_continuous ω := U.coordinate_continuous (ψ ω)
  coordinate_equation := Tendsto.eventually hψ.quasiMeasurePreserving.tendsto_ae U.coordinate_equation
  rate_integrable ω := U.rate_integrable (ψ ω)
  rate_formula := Tendsto.eventually hψ.quasiMeasurePreserving.tendsto_ae U.rate_formula
  control_predictable := U.control_predictable.comp (StochasticBasis.measurable_predictableSample hF)
  field_predictable := U.field_predictable.comp (StochasticBasis.measurable_predictableSample hF)
  moment_bound := by
    obtain ⟨M, hM⟩ := U.moment_bound
    refine ⟨M, fun p hp => ?_⟩
    have hi := (hM p hp).1
    refine ⟨hψ.integrable_comp_of_integrable hi, ?_⟩
    have hmeas : AEStronglyMeasurable (fun ω => U.field ω p.1 p.2 ^ 2) (Q.map ψ) :=
      hψ.map_eq.symm ▸ hi.aestronglyMeasurable
    have he := integral_map hψ.measurable.aemeasurable hmeas
    rw [hψ.map_eq] at he
    exact he.ge.trans (hM p hp).2
  mild t ht htT y := (U.mild t ht htT y).pullback hψ hF hW hd

end RegularizedSelectedReplaySlot
end SBM

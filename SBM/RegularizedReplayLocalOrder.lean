import SBM.RegularizedReplaySourceOrder
import SBM.RegularizedReplayFourFields
import SBM.RegularizedSelectedReplaySlot

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Two regularized replays with the same source history are ordered when
their later controls have opposite signs. The argument uses the actual
realized additive sources, including their dependence on the fields. -/
theorem RegularizedReplayState.compare_opposite_controls
    {η T s : ℝ} (hη : 0 < η) (hT : 0 < T)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf))
    (hU₀ : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hV₀ : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hHistory : ∀ r > 0, r ≤ s → ∀ x, (fun ω => U.source ω r x) =ᵐ[P] fun ω => V.source ω r x)
    (hSigns : ∀ ω r x, s < r → 0 ≤ U.control ω r x ∧ V.control ω r x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x, (fun ω => V.field ω t x) ≤ᵐ[P] fun ω => U.field ω t x := by
  have hb := predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable
  have hc := predictable_regularizedDriftSource η V.control V.field V.control_predictable V.field_predictable
  have hU' : Measurable (fun z : Ω × SpaceTime => U.source z.1 z.2.1 z.2.2) := hb.mono F.predictable_le le_rfl
  have hV' : Measurable (fun z : Ω × SpaceTime => V.source z.1 z.2.1 z.2.2) := hc.mono F.predictable_le le_rfl
  have hMeas := measurableSet_le hV' hU'
  have hOrder : ∀ᵐ z ∂noiseProductMeasure P, V.source z.1 z.2.1 z.2.2 ≤ U.source z.1 z.2.1 z.2.2 := by
    apply (Measure.ae_prod_iff_ae_ae hMeas).2
    apply (Measure.ae_ae_comm hMeas).2
    have hPositive : ∀ᵐ p ∂intensity, 0 < p.1 := by
      unfold intensity
      exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun _ hp => hp.1
    filter_upwards [hPositive] with p hp
    rcases le_or_gt p.1 s with h | h
    · exact (hHistory p.1 hp h p.2).mono fun _ hω => hω.ge
    · exact ae_of_all _ fun ω => (mul_nonpos_of_nonpos_of_nonneg
        (hSigns ω p.1 p.2 h).2 (regularizedCoeff_nonneg _ _)).trans
          (mul_nonneg (hSigns ω p.1 p.2 h).1 (regularizedCoeff_nonneg _ _))
  obtain ⟨B, hB, h4B⟩ := U.source_fourth_moments hη.le T
  obtain ⟨C, hC, h4C⟩ := V.source_fourth_moments hη.le T
  exact (U.prescribedMildOn hf.continuous.measurable hBf hU₀).compare_sources_ae
    hη hT hf hf hBf hBf (fun _ => le_rfl) (V.prescribedMildOn hf.continuous.measurable hBf hV₀)
    hb hc hB hC (fun p hp => h4B p hp.2) (fun p hp => h4C p hp.2) hOrder


omit [MeasurableSpace Ω] in
/-- Opposite selected signs give oppositely signed stopped controls. -/
theorem selectedReplayControl_nonneg
    {A : Set Ω} {s m a : ℝ} (ha : 0 ≤ a) {w : Ω → ℝ → ℝ}
    (hw : ∀ ω x, 0 ≤ w ω x) (C : ℝ → Ω → ℝ) (τ : Ω → ℝ) :
    ∀ ω r x, 0 ≤ selectedReplayControl A s m a w C τ ω r x := by
  classical
  intro ω r x
  unfold selectedReplayControl
  split
  · exact mul_nonneg (div_nonneg ha ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _))) (hw ω x)
  · exact le_rfl

omit [MeasurableSpace Ω] in
theorem selectedReplayControl_nonpos
    {A : Set Ω} {s m a : ℝ} (ha : a ≤ 0) {w : Ω → ℝ → ℝ}
    (hw : ∀ ω x, 0 ≤ w ω x) (C : ℝ → Ω → ℝ) (τ : Ω → ℝ) :
    ∀ ω r x, selectedReplayControl A s m a w C τ ω r x ≤ 0 := by
  classical
  intro ω r x
  unfold selectedReplayControl
  split
  · exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg ha ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _))) (hw ω x)
  · exact le_rfl

/-- The two signs of an actual replay slot order the two corresponding
fields when the common earlier control has ended. -/
theorem RegularizedReplayState.compare_selected_slot_signs
    {η T s m a : ℝ} (hη : 0 < η) (hT : 0 < T) (ha : 0 ≤ a)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf))
    (hU₀ : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hV₀ : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hPast : ∀ r > 0, r ≤ s → ∀ x, (fun ω => U.field ω r x) =ᵐ[P] fun ω => V.field ω r x)
    (prior : Field Ω) (hPrior : ∀ ω r x, s < r → prior ω r x = 0)
    {A : Set Ω} {w : Ω → ℝ → ℝ} (hw : ∀ ω x, 0 ≤ w ω x)
    {C D : ℝ → Ω → ℝ} {σ τ : Ω → ℝ}
    (hU : ∀ ω r x, U.control ω r x = prior ω r x + selectedReplayControl A s m a w C σ ω r x)
    (hV : ∀ ω r x, V.control ω r x = prior ω r x + selectedReplayControl A s m (-a) w D τ ω r x) :
    ∀ t ∈ Icc 0 T, ∀ x, (fun ω => V.field ω t x) ≤ᵐ[P] fun ω => U.field ω t x := by
  classical
  apply U.compare_opposite_controls hη hT hf hBf V hU₀ hV₀
  · intro r hr hrs x
    filter_upwards [hPast r hr hrs x] with ω he
    change U.control ω r x * regularizedCoeff η (U.field ω r x) =
      V.control ω r x * regularizedCoeff η (V.field ω r x)
    have hSlot : r ∉ Ioc s (s + m) := fun h => hrs.not_gt h.1
    simp [hU, hV, he, selectedReplayControl, hSlot]
  · intro ω r x hr
    rw [hU, hV, hPrior ω r x hr, zero_add, zero_add]
    exact ⟨selectedReplayControl_nonneg (A := A) (s := s) (m := m) ha hw C σ ω r x,
      selectedReplayControl_nonpos (A := A) (s := s) (m := m) (neg_nonpos.mpr ha) hw D τ ω r x⟩

end SBM

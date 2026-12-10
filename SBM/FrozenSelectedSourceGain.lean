import SBM.FrozenSourceRange
import SBM.SelectedGapSourceMean
import SBM.FrozenSelectedObservation
import SBM.ReferenceSourceIntegrability

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

set_option maxHeartbeats 2400000 in
/-- The two opposite terminal signed gains add on the common
selection gate of the actual frozen pair. -/
theorem frozen_selected_source_gain
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (VPlus VMinus : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
    (i : Fin n)
    (hField : ∀ t > 0, ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      VPlus.field z t x = (H.state (forceSign (auxiliarySnd z) i true) (i.val + 1)).field (auxiliaryFst z) t x ∧
      VMinus.field z t x = (H.state (forceSign (auxiliarySnd z) i false) (i.val + 1)).field (auxiliaryFst z) t x)
    (hControl : ∀ z t x, 0 < t →
      VPlus.control z t x = (H.state (forceSign (auxiliarySnd z) i true) (i.val + 1)).control (auxiliaryFst z) t x ∧
      VMinus.control z t x = (H.state (forceSign (auxiliarySnd z) i false) (i.val + 1)).control (auxiliaryFst z) t x)
    (hIPlus : Integrable (fun z => VPlus.source z.1 z.2.1 z.2.2)
      ((auxiliaryMeasure P (fairSigns n)).prod intensity))
    (hIMinus : Integrable (fun z => VMinus.source z.1 z.2.1 z.2.2)
      ((auxiliaryMeasure P (fairSigns n)).prod intensity))
    {c : ℝ} :
    let s := sourceGridClock m i
    let t := s + m
    let μ := (fairSigns n).prod P
    let Q := auxiliaryMeasure P (fairSigns n)
    let Ω' := AuxiliarySample P (fairSigns n)
    let q (e : Signs n) := proposal i (H.state e i)
    let E := {z : Ω' | auxiliaryFst z ∈ (q (auxiliarySnd z)).selected}
    let gate (b : Bool) := {z : Signs n × Ω | z.2 ∈ (q (forceSign z.1 i b)).selected}
    Q E ≠ 0 →
    (∀ b : Bool, c * m * μ.real (gate b) ≤
      signValue b * ∫ z in gate b, (∫ r in s..t, ∫ x, (U (forceSign z.1 i b)).source z.2 r x) ∂μ) →
    (2*c)*m ≤ ∫ ω, (∫ r in s..t, ∫ x, VPlus.source ω r x - VMinus.source ω r x) ∂Q[|E] := by
  intro s t μ Q Ω' q E gate hEP hGain
  let F' := F.withAuxiliary (fairSigns n)
  let swap (z : Ω') := (auxiliarySnd z, auxiliaryFst z)
  have hSwap : MeasurePreserving swap Q μ := measurePreserving_auxiliary_signFirst n
  have hGate (b : Bool) : MeasurableSet (gate b) := by
    have he : gate b = ⋃ e : Signs n, ({e} : Set (Signs n)) ×ˢ (q (forceSign e i b)).selected := by
      ext z
      simp [gate]
    rw [he]
    exact MeasurableSet.iUnion fun e =>
      (measurableSet_singleton e).prod (F.filtration.le _ _ (q (forceSign e i b)).selected_measurable)
  have hPre (b : Bool) : E = swap ⁻¹' gate b := by
    ext z
    change auxiliaryFst z ∈ (q (auxiliarySnd z)).selected ↔
      auxiliaryFst z ∈ (q (forceSign (auxiliarySnd z) i b)).selected
    rw [show q (forceSign (auxiliarySnd z) i b) = q (auxiliarySnd z) from H.forced_proposal_eq_current _ i b]
  have hE : MeasurableSet E := hPre true ▸ hSwap.measurable (hGate true)
  have hQ (b : Bool) : Q.real E = μ.real (gate b) :=
    congrArg ENNReal.toReal ((hPre b) ▸ hSwap.measure_preimage (hGate b).nullMeasurableSet)
  have hs : 0 ≤ s := by
    dsimp [s]
    induction i.val with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  have hst : s ≤ t := le_add_of_nonneg_right hm.le
  have ht : t ∈ Icc (sourceGridClock m i) (sourceGridClock m (i.val + 1)) := ⟨hst,le_rfl⟩
  let Y (V : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d') (ω : Ω') :=
    ∫ r in s..t, ∫ x, V.source ω r x
  let Z (b : Bool) (z : Signs n × Ω) := ∫ r in s..t, ∫ x, (U (forceSign z.1 i b)).source z.2 r x
  have hZ (b : Bool) : Measurable (Z b) := by
    refine measurable_from_prod_countable_right fun e => ?_
    have he := (F.measurable_testedSourcePrimitive (hs.trans hst) hst _
      (predictable_regularizedDriftSource η _ _ (U (forceSign e i b)).control_predictable
        (U (forceSign e i b)).field_predictable) (φ := fun _ => 1) measurable_const).mono
      (F.filtration.le t) le_rfl
    simpa only [Z, one_mul] using he
  have hI (V : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
      (hIV : Integrable (fun z => V.source z.1 z.2.1 z.2.2) (Q.prod intensity)) :
      Integrable (Y V) Q := by
    have hPred := (predictable_regularizedDriftSource η _ _ V.control_predictable V.field_predictable).mono
      F'.predictable_le le_rfl
    have hRate := integrable_testedSourceRate_mul (t := t) hs V.source hPred hIV
      (A := fun _ => 1) (φ := fun _ => 1) (B := 1) measurable_const measurable_const zero_le_one
      (ae_of_all _ fun _ => by simp) (fun _ => by simp)
    simpa only [Y, intervalIntegral.integral_of_le hst, one_mul] using hRate.swap.integral_prod_left
  have hObs (b : Bool) (V : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
      (hAE : Y V =ᵐ[Q] Z b ∘ swap) :
      (∫ ω in E, Y V ω ∂Q) = ∫ z in gate b, Z b z ∂μ := by
    rw [integral_congr_ae (ae_restrict_of_ae hAE), hPre b]
    have hMap : (Q.restrict (swap ⁻¹' gate b)).map swap = μ.restrict (gate b) := by
      rw [← Measure.restrict_map hSwap.measurable (hGate b),hSwap.map_eq]
    have hEq := integral_map (μ := Q.restrict (swap ⁻¹' gate b)) hSwap.measurable.aemeasurable
      (f := Z b) (hZ b).aestronglyMeasurable
    rw [hMap] at hEq
    exact hEq.symm
  have hEp : Y VPlus =ᵐ[Q] Z true ∘ swap := by
    simpa only [Y, Z, swap, Function.comp_apply, one_mul] using
      H.frozen_source_primitive_eq_terminal VPlus i true (fun r hr x => (hField r hr x).mono fun _ h => h.1)
        (fun z r x hr => (hControl z r x hr).1) ht (fun _ => 1)
  have hEn : Y VMinus =ᵐ[Q] Z false ∘ swap := by
    simpa only [Y, Z, swap, Function.comp_apply, one_mul] using
      H.frozen_source_primitive_eq_terminal VMinus i false (fun r hr x => (hField r hr x).mono fun _ h => h.2)
        (fun z r x hr => (hControl z r x hr).2) ht (fun _ => 1)
  have hPlus : (c*m)*Q.real E ≤ ∫ ω in E, Y VPlus ω ∂Q := by
    rw [hQ true, hObs true VPlus hEp]
    simpa only [signValue, if_true, one_mul] using hGain true
  have hMinus : (c*m)*Q.real E ≤ -∫ ω in E, Y VMinus ω ∂Q := by
    rw [hQ false, hObs false VMinus hEn]
    simpa only [signValue, Bool.false_eq_true, if_false, neg_one_mul] using hGain false
  have hEq := ae_restrict_of_ae (s := E)
    (source_difference_primitive_ae hs hst VPlus.source VMinus.source hIPlus hIMinus)
  have h := selected_gap_source_mean hEP (hI VPlus hIPlus).integrableOn (hI VMinus hIMinus).integrableOn
    hEq hPlus hMinus
  exact (by ring : (2*c)*m = 2*(c*m)) ▸ h

end SBM.RegularizedFiniteReplayHistory

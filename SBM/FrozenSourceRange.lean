import SBM.FrozenForcedSelection
import SBM.CanonicalTerminalSlotBudget

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

/-- For integrable space-time sources, the spatially integrated
difference is the difference of the two tested source primitives. -/
theorem source_difference_primitive_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (u v : Field Ω)
    (hu : Integrable (fun z => u z.1 z.2.1 z.2.2) (P.prod intensity))
    (hv : Integrable (fun z => v z.1 z.2.1 z.2.2) (P.prod intensity)) :
    (fun ω => ∫ r in s..t, ∫ x, u ω r x - v ω r x) =ᵐ[P]
      fun ω => (∫ r in s..t, ∫ x, u ω r x) - ∫ r in s..t, ∫ x, v ω r x := by
  let Λ := (volume.restrict (Ioc s t)).prod (volume : Measure ℝ)
  have hΛ : Λ ≤ intensity := slabIntensity_le hs
  filter_upwards [hu.prod_right_ae, hv.prod_right_ae] with ω hU hV
  have hU' := hU.mono_measure hΛ
  have hV' := hV.mono_measure hΛ
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le hst, ← integral_sub hU'.integral_prod_left hV'.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [hU'.prod_right_ae, hV'.prod_right_ae] with r hrU hrV
  exact integral_sub hrU hrV

end SBM

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

set_option maxHeartbeats 1900000 in
/-- The initial gap of the two actual frozen branches has its signed
primitive in `[0, 2m]` at every deterministic partial slot time. -/
theorem frozen_gap_source_range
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
    (hIPlus : Integrable (fun z => VPlus.source z.1 z.2.1 z.2.2) ((auxiliaryMeasure P (fairSigns n)).prod intensity))
    (hIMinus : Integrable (fun z => VMinus.source z.1 z.2.1 z.2.2) ((auxiliaryMeasure P (fairSigns n)).prod intensity))
    {t : ℝ} (ht : t ∈ Icc (sourceGridClock m i) (sourceGridClock m (i.val + 1)))
    (hBound : ∀ e : Signs n, ∀ᵐ ω ∂P,
      signValue (e i) * (∫ r in sourceGridClock m i..t, ∫ x, (U e).source ω r x) ∈ Icc (0 : ℝ) m) :
    let s := sourceGridClock m i
    let Q := auxiliaryMeasure P (fairSigns n)
    ∀ᵐ z ∂Q, (∫ r in s..t, ∫ x, VPlus.source z r x - VMinus.source z r x) ∈ Icc (0 : ℝ) (2*m) := by
  intro s Q
  have hs : 0 ≤ s := by
    dsimp [s]
    induction i.val with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  have hPlus := H.frozen_source_primitive_eq_terminal VPlus i true
    (fun r hr x => (hField r hr x).mono fun _ h => h.1)
    (fun z r x hr => (hControl z r x hr).1) ht (fun _ => 1)
  have hMinus := H.frozen_source_primitive_eq_terminal VMinus i false
    (fun r hr x => (hField r hr x).mono fun _ h => h.2)
    (fun z r x hr => (hControl z r x hr).2) ht (fun _ => 1)
  simp only [one_mul] at hPlus hMinus
  have hLift : ∀ᵐ z ∂Q, ∀ e : Signs n, signValue (e i) *
      (∫ r in s..t, ∫ x, (U e).source (auxiliaryFst z) r x) ∈ Icc (0 : ℝ) m :=
    (measurePreserving_auxiliary_fst (P := P) (ν := fairSigns n)).quasiMeasurePreserving.ae
      (ae_all_iff.2 hBound)
  filter_upwards [source_difference_primitive_ae hs ht.1 VPlus.source VMinus.source hIPlus hIMinus,
    hPlus, hMinus,hLift] with z hz hp hn h
  have hP := h (forceSign (auxiliarySnd z) i true)
  have hN := h (forceSign (auxiliarySnd z) i false)
  simp only [forceSign, Function.update_self, signValue, if_true, Bool.false_eq_true, if_false,
    one_mul, neg_one_mul] at hP hN
  rw [hz,hp,hn]
  simp only [forceSign]
  exact ⟨sub_nonneg.mpr ((neg_nonneg.mp hN.1).trans hP.1),
    (by linarith only [add_le_add hP.2 hN.2])⟩

end SBM.RegularizedFiniteReplayHistory

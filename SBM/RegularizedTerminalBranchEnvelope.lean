import SBM.RegularizedReplayResponseEnvelope
import SBM.RegularizedTerminalControlSupport

open MeasureTheory Set Filter
open scoped NNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)

local notation "d" => BoundedPredictableField.freeHeat f hf.continuous.measurable hB
local notation "F'" => F.withAuxiliary (fairSigns n)
local notation "W'" => W.withAuxiliary (fairSigns n)
local notation "Q" => auxiliaryMeasure P (fairSigns n)
local notation "Ω'" => AuxiliarySample P (fairSigns n)
local notation "d'" => BoundedPredictableField.freeHeat (F := F') f hf.continuous.measurable hB

/-- Realize the terminal forced branch with the specified initial data,
and construct its comparison envelope against the prescribed frozen
version. All three equations use the same lifted white noise. -/
theorem exists_terminal_branch_envelope
    {proposal : ∀ j, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m j) RX}
    {U : Signs n → RegularizedReplayState W η d}
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (hη : 0 < η) (i : Fin n) (b : Bool) {a T : ℝ}
    (ha : 0 < a) (haT : a ≤ T) (haEq : a = sourceGridClock m (i.val+1))
    (V : RegularizedReplayState W' η d')
    (hV₀ : ∀ z x, V.field z 0 x = f x)
    (hV : ∀ r > 0, ∀ x, ∀ᵐ z ∂Q,
      V.field z r x = (H.state (forceSign (z.2) i b) (i.val+1)).field (z.1) r x)
    (hVc : ∀ z r x, 0 < r →
      V.control z r x = (H.state (forceSign (z.2) i b) (i.val+1)).control (z.1) r x) :
    ∃ (Vt : RegularizedReplayState W' η d') (Vh : Field Ω'),
      (∀ z r x, 0 < r →
        Vt.field z r x = (U (forceSign (z.2) i b)).field (z.1) r x ∧
        Vt.control z r x = (U (forceSign (z.2) i b)).control (z.1) r x) ∧
      (∀ z x, Vt.field z 0 x = f x) ∧
      PrescribedRegularizedMildOn W' η T f (fun z r x => max (Vt.source z r x) (V.source z r x)) Vh ∧
      (∀ r ∈ Icc 0 T, ∀ x, ∀ᵐ z ∂Q, Vt.field z r x ≤ Vh z r x ∧ V.field z r x ≤ Vh z r x) ∧
      (∀ r ∈ Icc 0 a, ∀ x, ∀ᵐ z ∂Q, Vh z r x = Vt.field z r x ∧ Vh z r x = V.field z r x) := by
  let X : RegularizedReplayState W' η d' := H.forceBranch d' rfl i b n
  obtain ⟨Vt, hCt, hSt, hXt⟩ := X.exists_initial_version (P := Q)
  have hTerm (z : Ω') (r x : ℝ) (hr : 0 < r) :
      Vt.field z r x = (U (forceSign z.2 i b)).field z.1 r x ∧
      Vt.control z r x = (U (forceSign z.2 i b)).control z.1 r x := by
    have h := H.forceBranch_eval d' rfl i b n z hr x
    simp only [auxiliaryFst, auxiliarySnd] at h
    rw [H.terminal (forceSign z.2 i b)] at h
    exact ⟨(hXt z r x hr).trans h.1, (congrFun (congrFun (congrFun hCt z) r) x).trans h.2⟩
  have hInit (z : Ω') (x : ℝ) : Vt.field z 0 x = f x := by
    simpa [BoundedPredictableField.freeHeat, heatFlow] using hSt z 0 x le_rfl
  have hField (r : ℝ) (hr : r ∈ Ioc 0 a) (x : ℝ) :
      (fun z => Vt.field z r x) =ᵐ[Q] fun z => V.field z r x := by
    have hAll : ∀ᵐ ω ∂P, ∀ e : Signs n,
        (H.state e (i.val+1)).field ω r x = (U e).field ω r x :=
      ae_all_iff.2 fun e => H.field_ae_eq_through_terminal e i.isLt hr.1 (haEq ▸ hr.2) x
    have hLift := (measurePreserving_auxiliary_fst (P := P) (ν := fairSigns n)).quasiMeasurePreserving.ae hAll
    filter_upwards [hLift, hV r hr.1 x] with z hz hv
    exact (hTerm z r x hr.1).1.trans ((hz (forceSign (z.2) i b)).symm.trans hv.symm)
  have hControl (z : Ω') (r x : ℝ) (hr : r ∈ Ioc 0 a) : Vt.control z r x = V.control z r x := by
    rw [(hTerm z r x hr.1).2, hVc z r x hr.1, ← H.terminal (forceSign z.2 i b)]
    exact H.control_eq_through_prefix _ i.isLt le_rfl _ (haEq ▸ hr.2) x
  obtain ⟨Vh, hM, hOrd, hEq⟩ := Vt.exists_source_envelope_of_prefix hη ha haT hf hB V
    (fun x => ae_of_all _ fun z => hInit z x) (fun x => ae_of_all _ fun z => hV₀ z x) hField hControl
  exact ⟨Vt, Vh, hTerm, hInit, hM, hOrd, hEq⟩

end SBM.RegularizedFiniteReplayHistory

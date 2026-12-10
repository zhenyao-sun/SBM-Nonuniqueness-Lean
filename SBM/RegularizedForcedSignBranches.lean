import SBM.RegularizedFiniteReplayOrder
import SBM.RegularizedReplayPair

open MeasureTheory Filter Set
open scoped NNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {N : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs N → RegularizedReplayState W η d}

/-- A prefix of the replay with sign `i` forced on the actual fair-sign
space. Both choices use the same lifted white noise and the same
remaining sign array. -/
noncomputable def forceBranch
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U)
    (d' : BoundedPredictableField (F.withAuxiliary (fairSigns N)))
    (hd' : d'.val = d.val ∘ auxiliaryFst)
    (i : Fin N) (b : Bool) (j : ℕ) : RegularizedReplayState (W.withAuxiliary (fairSigns N)) η d' :=
  let V (e : Signs N) := (H.state e j).pullback measurePreserving_auxiliary_fst
    (fun t _ => F.measurable_auxiliary_fst_filtration (ν := fairSigns N) t)
    (fun _ => EventuallyEq.rfl) hd'
  RegularizedReplayState.initialBranch (fun _ => false)
    (fun z => forceSign (auxiliarySnd z) i b)
    ((measurable_of_countable (fun e : Signs N => forceSign e i b)).comp
      (F.measurable_auxiliary_seed (ν := fairSigns N))) V

/-- Positive-time values and controls of the lifted branch are the
actual forced-sign history, on the specified common base sample. -/
theorem forceBranch_eval
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U)
    (d' : BoundedPredictableField (F.withAuxiliary (fairSigns N)))
    (hd' : d'.val = d.val ∘ auxiliaryFst)
    (i : Fin N) (b : Bool) (j : ℕ)
    (z : AuxiliarySample P (fairSigns N)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (H.forceBranch d' hd' i b j).field z t x =
      (H.state (forceSign (auxiliarySnd z) i b) j).field (auxiliaryFst z) t x ∧
    (H.forceBranch d' hd' i b j).control z t x =
      (H.state (forceSign (auxiliarySnd z) i b) j).control (auxiliaryFst z) t x := by
  simp only [forceBranch, RegularizedReplayState.initialBranch, initialBranchField, if_pos ht,
    RegularizedReplayState.pullback, Function.comp_apply, and_self]

/-- The two forced branches create no control after their freeze;
their states therefore give the actual unforced continuation whose
growth determines the gate before later signs are read. -/
theorem forceBranch_control_zero_after
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U)
    (d' : BoundedPredictableField (F.withAuxiliary (fairSigns N)))
    (hd' : d'.val = d.val ∘ auxiliaryFst)
    (i : Fin N) (b : Bool) (j : ℕ) (hj : j ≤ N) :
    ∀ z t x, sourceGridClock m j < t → (H.forceBranch d' hd' i b j).control z t x = 0 := by
  have hClock : ∀ k, 0 ≤ sourceGridClock m k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  intro z t x ht
  rw [(H.forceBranch_eval d' hd' i b j z ((hClock j).trans_lt ht) x).2]
  exact H.control_zero_after (forceSign (auxiliarySnd z) i b) j hj _ _ _ ht

/-- Opposite forced signs have equal incoming fields on the same
augmented noise space through the start of the selected slot. -/
theorem forceBranch_ae_eq_through_start
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U)
    (d' : BoundedPredictableField (F.withAuxiliary (fairSigns N)))
    (hd' : d'.val = d.val ∘ auxiliaryFst) (i : Fin N)
    {r : ℝ} (hr : 0 < r) (hrs : r ≤ sourceGridClock m i) (x : ℝ) :
    (fun z => (H.forceBranch d' hd' i true (i.val + 1)).field z r x) =ᵐ[
      auxiliaryMeasure P (fairSigns N)]
      fun z => (H.forceBranch d' hd' i false (i.val + 1)).field z r x := by
  have hBase (e : Signs N) :
      (fun ω => (H.state (forceSign e i true) (i.val + 1)).field ω r x) =ᵐ[P]
        fun ω => (H.state (forceSign e i false) (i.val + 1)).field ω r x := by
    obtain ⟨_, _, _, _, _, _, hPos⟩ := H.slot (forceSign e i true) i
    obtain ⟨_, _, _, _, _, _, hNeg⟩ := H.slot (forceSign e i false) i
    have he : H.state (forceSign e i true) i = H.state (forceSign e i false) i :=
      H.agrees_before _ _ i fun k hk => by
        have hki : k ≠ i := fun h => hk.ne (congrArg Fin.val h)
        simp only [forceSign, Function.update_of_ne hki]
    have h := (hPos r hr hrs x).symm
    rw [he] at h
    exact h.trans (hNeg r hr hrs x)
  have hAll : ∀ᵐ ω ∂P, ∀ e : Signs N,
      (H.state (forceSign e i true) (i.val + 1)).field ω r x =
        (H.state (forceSign e i false) (i.val + 1)).field ω r x :=
    ae_all_iff.mpr hBase
  have h := (measurePreserving_auxiliary_fst (P := P) (ν := fairSigns N)).quasiMeasurePreserving.ae hAll
  filter_upwards [h] with z hz
  change (H.forceBranch d' hd' i true (i.val + 1)).field z r x =
    (H.forceBranch d' hd' i false (i.val + 1)).field z r x
  rw [(H.forceBranch_eval d' hd' i true (i.val + 1) z hr x).1,
      (H.forceBranch_eval d' hd' i false (i.val + 1) z hr x).1]
  exact hz (auxiliarySnd z)

end SBM.RegularizedFiniteReplayHistory

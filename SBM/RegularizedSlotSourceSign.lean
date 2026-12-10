import SBM.RegularizedReplaySlotSupport
import SBM.FrozenForcedSelection

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionSourceBudget SBM.SelectionSignedSourceMass

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

/-- The constructed terminal control on the current slot has the
actual sign of that slot, regardless of the preceding history. -/
theorem terminal_control_sign_on_slot
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (hD : 0 < D) (hw₀ : ∀ x, 0 ≤ w x) (e : Signs n) (i : Fin n)
    (ω : Ω) {r : ℝ} (hr : r ∈ Ioc (sourceGridClock m i) (sourceGridClock m (i.val + 1)))
    (x : ℝ) : 0 ≤ signValue (e i) * (U e).control ω r x := by
  obtain ⟨_, _, _, Q, _, hControl, _⟩ := H.slot e i
  have hC : (U e).control ω r x = (H.state e (i.val + 1)).control ω r x := by
    rw [← H.terminal e]
    exact H.control_eq_through_prefix e i.isLt le_rfl ω hr.2 x
  rw [hC, hControl, H.control_zero_after e i i.isLt.le ω r x hr.1, zero_add]
  unfold selectedReplayControl
  split_ifs
  · rw [← mul_assoc]
    apply mul_nonneg _ (mul_nonneg (Real.rpow_nonneg hm.le _) (hw₀ _))
    unfold clippedTiltDrift
    rw [← mul_div_assoc, ← mul_div_assoc]
    have hs : signValue (e i) * signValue (e i) = 1 := by cases e i <;> norm_num [signValue]
    set coordinateValue : ℝ := Q.coordinate r ω
    rw [show extendSigns e i = e i by simp [extendSigns, i.isLt], ← mul_assoc, hs, one_mul]
    have hd : 0 ≤ max (1 / 2 : ℝ) (1 + signValue (e i) * tilt D / Real.sqrt m * coordinateValue) := by
      apply le_trans (by norm_num : 0 ≤ (1 / 2 : ℝ))
      exact le_max_left _ _
    exact div_nonneg (div_nonneg (by unfold tilt; positivity) (Real.sqrt_nonneg _)) hd
  · simp

/-- On the slot, the two frozen inputs have a nonnegative source
difference and it is supported in their common start-measurable bump. -/
theorem frozen_source_difference_nonneg_and_support
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (hD : 0 < D) (hw₀ : ∀ x, 0 ≤ w x)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (VPlus VMinus : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
    (i : Fin n)
    (hControl : ∀ z t x, 0 < t →
      VPlus.control z t x = (H.state (forceSign (auxiliarySnd z) i true) (i.val + 1)).control (auxiliaryFst z) t x ∧
      VMinus.control z t x = (H.state (forceSign (auxiliarySnd z) i false) (i.val + 1)).control (auxiliaryFst z) t x)
    {R : ℝ} (hwR : ∀ x, R < |x| → w x = 0)
    (z : AuxiliarySample P (fairSigns n)) {t : ℝ}
    (ht : t ∈ Ioc (sourceGridClock m i) (sourceGridClock m (i.val + 1))) (x : ℝ) :
    let q := proposal i (H.state (auxiliarySnd z) i)
    0 ≤ VPlus.source z t x - VMinus.source z t x ∧
    (R * Real.sqrt m < |x - q.center (auxiliaryFst z)| → VPlus.source z t x - VMinus.source z t x = 0) := by
  intro q
  have hs : 0 ≤ sourceGridClock m i := by
    induction i.val with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  have ht₀ := hs.trans_lt ht.1
  let ep := forceSign (auxiliarySnd z) i true
  let en := forceSign (auxiliarySnd z) i false
  have hc (e : Signs n) : (H.state e (i.val+1)).control (auxiliaryFst z) t x =
      (U e).control (auxiliaryFst z) t x := by
    rw [← H.terminal e]
    exact (H.control_eq_through_prefix e i.isLt le_rfl _ ht.2 x).symm
  have hCPlus := (hControl z t x ht₀).1.trans (hc ep)
  have hCMinus := (hControl z t x ht₀).2.trans (hc en)
  have hp := H.terminal_control_sign_on_slot hD hw₀ ep i (auxiliaryFst z) ht x
  have hn := H.terminal_control_sign_on_slot hD hw₀ en i (auxiliaryFst z) ht x
  simp only [ep, en, forceSign, Function.update_self, signValue, if_true, Bool.false_eq_true,
    if_false, one_mul, neg_one_mul] at hp hn
  change 0 ≤ VPlus.control z t x * regularizedCoeff η (VPlus.field z t x) -
      VMinus.control z t x * regularizedCoeff η (VMinus.field z t x) ∧ _
  rw [hCPlus,hCMinus]
  have hN : (U en).control (auxiliaryFst z) t x ≤ 0 := neg_nonneg.mp hn
  refine ⟨sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hN (regularizedCoeff_nonneg _ _)).trans
    (mul_nonneg hp (regularizedCoeff_nonneg _ _))), ?_⟩
  intro hFar
  have hOff (b : Bool) :
      R * Real.sqrt m < |x - (proposal i (H.state (forceSign (auxiliarySnd z) i b) i)).center (auxiliaryFst z)| := by
    have he : H.state (forceSign (auxiliarySnd z) i b) i = H.state (auxiliarySnd z) i := by
      apply H.agrees_before _ _ i
      intro j hj
      have hji : j ≠ i := fun h => hj.ne (congrArg Fin.val h)
      simp only [forceSign, Function.update_of_ne hji]
    rw [he]
    exact hFar
  have hZero (b : Bool) : (U (forceSign (auxiliarySnd z) i b)).control (auxiliaryFst z) t x = 0 := by
    let e := forceSign (auxiliarySnd z) i b
    obtain ⟨_, _, _, Pτ, _, hC, _⟩ := H.slot e i
    rw [← hc e, hC, H.control_zero_after e i i.isLt.le _ _ _ ht.1, zero_add]
    have hW : R < |(x - (proposal i (H.state e i)).center (auxiliaryFst z)) / Real.sqrt m| := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hm), lt_div_iff₀ (Real.sqrt_pos.mpr hm)]
      exact hOff b
    unfold selectedReplayControl
    split_ifs
    · simp [sourceBump, hwR _ hW]
    · rfl
  simp [RegularizedReplayState.source, regularizedDriftSource, hCPlus, hCMinus, ep, en, hZero]

end SBM.RegularizedFiniteReplayHistory

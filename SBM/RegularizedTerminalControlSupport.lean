import SBM.RegularizedSlotSourceSign

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionSourceBudget

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

/-- A terminal control is supported in the union of the actual
selected bump cylinders. -/
theorem terminal_control_zero_outside_slot_bump
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (e : Signs n) (i : Fin n) {R : ℝ} (hw₀ : ∀ y, R < |y| → w y = 0)
    (ω : Ω) {r : ℝ} (hr : r ∈ Ioc (sourceGridClock m i) (sourceGridClock m (i.val + 1)))
    (x : ℝ)
    (hOff : ω ∉ (proposal i (H.state e i)).selected ∨
      R * Real.sqrt m < |x - (proposal i (H.state e i)).center ω|) :
    (U e).control ω r x = 0 := by
  obtain ⟨_, _, _, L, _, hControl, _⟩ := H.slot e i
  have hCtrl : (U e).control ω r x = (H.state e (i.val + 1)).control ω r x := by
    rw [← H.terminal e]
    exact H.control_eq_through_prefix e i.isLt le_rfl ω hr.2 x
  rw [hCtrl, hControl, H.control_zero_after e i i.isLt.le ω r x hr.1, zero_add]
  rcases hOff with h | h
  · exact if_neg (fun h' => h h'.1)
  · have hs := Real.sqrt_pos.mpr hm
    have hb : R < |(x - (proposal i (H.state e i)).center ω) / Real.sqrt m| := by
      rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]
      exact h
    unfold selectedReplayControl
    split
    · simp only [sourceBump, hw₀ _ hb, mul_zero]
    · rfl

/-- The deterministic support box of the whole chronological terminal
control follows from the actual slot bumps and the bounded centers. -/
theorem terminal_control_support
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    {R : ℝ} (hw₀ : ∀ y, R < |y| → w y = 0)
    (e : Signs n) (ω : Ω) (r x : ℝ) (hr₀ : 0 < r)
    (hOff : (r,x) ∉ Ioc 0 (sourceGridClock m n) ×ˢ
      Icc (-(RX+R*Real.sqrt m)) (RX+R*Real.sqrt m)) :
    (U e).control ω r x = 0 := by
  by_cases hr : r ≤ sourceGridClock m n
  · classical
    have hs : ∃ j : ℕ, r ≤ sourceGridClock m j := ⟨n,hr⟩
    let k := Nat.find hs
    have hkn : k ≤ n := Nat.find_min' hs hr
    have hk₀ : k ≠ 0 := by
      intro h
      have hh := Nat.find_spec hs
      change r ≤ sourceGridClock m k at hh
      rw [h] at hh
      exact hr₀.not_ge hh
    let i : Fin n := ⟨k-1, (Nat.sub_lt (Nat.pos_of_ne_zero hk₀) (by norm_num : 0 < 1)).trans_le hkn⟩
    have hi : i.val + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀)
    have hik : i.val < Nat.find hs := by
      change i.val < k
      omega
    have hslot : r ∈ Ioc (sourceGridClock m i) (sourceGridClock m (i.val+1)) := by
      refine ⟨lt_of_not_ge (Nat.find_min hs hik), ?_⟩
      rw [hi]
      exact Nat.find_spec hs
    have hx : RX+R*Real.sqrt m < |x| :=
      lt_of_not_ge fun h => hOff ⟨⟨hr₀,hr⟩,abs_le.mp h⟩
    have hX := (proposal i (H.state e i)).center_bound ω
    have htri := abs_add_le (x - (proposal i (H.state e i)).center ω) ((proposal i (H.state e i)).center ω)
    rw [sub_add_cancel] at htri
    exact H.terminal_control_zero_outside_slot_bump e i hw₀ ω hslot x
      (Or.inr (by linarith))
  · rw [← H.terminal e]
    exact H.control_zero_after e n le_rfl ω r x (lt_of_not_ge hr)

/-- Both frozen controls inherit the same deterministic support box. -/
theorem frozen_control_support
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (V : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
    (i : Fin n) (b : Bool) {R : ℝ} (hw₀ : ∀ y, R < |y| → w y = 0)
    (hC : ∀ z t x, 0 < t →
      V.control z t x = (H.state (forceSign (auxiliarySnd z) i b) (i.val+1)).control (auxiliaryFst z) t x) :
    ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 (sourceGridClock m n) ×ˢ
      Icc (-(RX+R*Real.sqrt m)) (RX+R*Real.sqrt m) → V.control z r x = 0 := by
  intro z r x hr hOff
  let e := forceSign (auxiliarySnd z) i b
  rw [hC z r x hr]
  by_cases ht : r ≤ sourceGridClock m (i.val+1)
  · have he : (H.state e (i.val+1)).control (auxiliaryFst z) r x =
        (U e).control (auxiliaryFst z) r x := by
      rw [← H.terminal e]
      exact (H.control_eq_through_prefix e i.isLt le_rfl _ ht x).symm
    rw [he]
    exact H.terminal_control_support hw₀ e (auxiliaryFst z) r x hr hOff
  · exact H.control_zero_after e (i.val+1) i.isLt _ _ _ (lt_of_not_ge ht)

end SBM.RegularizedFiniteReplayHistory

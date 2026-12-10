import SBM.RegularizedFiniteReplayHistory
import SBM.RegularizedReplayLocalOrder
import SBM.RegularizedReplayInitialVersion

open MeasureTheory Set Filter
open scoped NNReal
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

namespace RegularizedFiniteReplayHistory

/-- A replay prefix has no control beyond its last completed slot. -/
theorem control_zero_after
    {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
    {N : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
    {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
    {U : Signs N → RegularizedReplayState W η d}
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U) (e : Signs N)
    (i : ℕ) (hi : i ≤ N) :
    ∀ ω r x, sourceGridClock m i < r → (H.state e i).control ω r x = 0 := by
  induction i with
  | zero =>
      intro ω r x _
      rw [H.initially_unforced e]
  | succ i ih =>
      let j : Fin N := ⟨i, Nat.lt_of_succ_le hi⟩
      obtain ⟨_, _, _, Q, _, hControl, _⟩ := H.slot e j
      intro ω r x hr
      have hClock : sourceGridClock m (i + 1) = sourceGridClock m i + m := rfl
      have hr' : sourceGridClock m i < r := (le_add_of_nonneg_right hm.le).trans_lt (hClock ▸ hr)
      change (H.state e (j.val + 1)).control ω r x = 0
      rw [hControl, ih (Nat.le_of_lt j.isLt) ω r x hr', zero_add]
      exact if_neg (fun h => (hClock ▸ hr).not_ge h.2.1.2)

/-- Compare the two actual one-slot successor fields of a common finite
replay history, when its next fair signs are respectively true and false. -/
theorem ordered_next_signs
    {η m D RX : ℝ} (hη : 0 < η) {hm : 0 < m} (hD : 0 < D)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {w : ℝ → ℝ} (hw₀ : ∀ y, 0 ≤ w y)
    {N : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
    {proposal : ∀ i, RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf) →
      RegularizedReplayProposal F (sourceGridClock m i) RX}
    {U : Signs N → RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf)}
    (H : RegularizedFiniteReplayHistory W η m D RX hm
      (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf) w N hw hunit proposal U)
    (e e' : Signs N) (i : Fin N)
    (hPast : ∀ j : Fin N, j.val < i.val → e j = e' j)
    (hPos : e i = true) (hNeg : e' i = false) :
    ∀ t > 0, ∀ x, (fun ω => (H.state e' (i.val + 1)).field ω t x) ≤ᵐ[P]
      fun ω => (H.state e (i.val + 1)).field ω t x := by
  let s := sourceGridClock m i
  let X := H.state e i
  let p := proposal i X
  let a := tilt D / Real.sqrt m
  have hA : 0 ≤ a := by unfold a tilt; positivity
  have hApos : signValue (extendSigns e i.val) * tilt D / Real.sqrt m = a := by
    simp [a, extendSigns, i.isLt, hPos, signValue]
  have hAneg : signValue (extendSigns e' i.val) * tilt D / Real.sqrt m = -a := by
    simp [a, extendSigns, i.isLt, hNeg, signValue, neg_div]
  have hPrefix := H.agrees_before e e' i hPast
  obtain ⟨_, _, _, Q, _, hQ, hBefore⟩ := H.slot e i
  obtain ⟨_, _, _, R, _, hR, hBefore'⟩ := H.slot e' i
  have hBeforeEq (r : ℝ) (hr : 0 < r) (hrs : r ≤ s) (x : ℝ) :
      (fun ω => (H.state e (i.val + 1)).field ω r x) =ᵐ[P]
        fun ω => (H.state e' (i.val + 1)).field ω r x := by
    have h := (hBefore r hr hrs x).symm
    rw [hPrefix] at h
    exact h.trans (hBefore' r hr hrs x)
  obtain ⟨Y, hYc, hY₀, hY⟩ := (H.state e (i.val + 1)).exists_initial_version
  obtain ⟨Z, hZc, hZ₀, hZ⟩ := (H.state e' (i.val + 1)).exists_initial_version
  have hInitY (x : ℝ) : ∀ᵐ ω ∂P, Y.field ω 0 x = f x := ae_of_all _ fun ω => by
    simpa [BoundedPredictableField.freeHeat, heatFlow] using hY₀ ω 0 x le_rfl
  have hInitZ (x : ℝ) : ∀ᵐ ω ∂P, Z.field ω 0 x = f x := ae_of_all _ fun ω => by
    simpa [BoundedPredictableField.freeHeat, heatFlow] using hZ₀ ω 0 x le_rfl
  have hWeight (ω : Ω) (x : ℝ) : 0 ≤ sourceBump m (p.center ω) w x := by
    unfold sourceBump
    exact mul_nonneg (Real.rpow_nonneg hm.le _) (hw₀ _)
  intro t ht x
  refine (Y.compare_selected_slot_signs (m := m) hη ht hA hf hBf Z hInitY hInitZ ?_ X.control
    (H.control_zero_after e i i.isLt.le) (A := p.selected) hWeight
    (C := Q.coordinate) (D := R.coordinate) (σ := Q.stopping) (τ := R.stopping)
    ?_ ?_ t ⟨ht.le, le_rfl⟩ x).mono ?_
  · intro r hr hrs y
    filter_upwards [hBeforeEq r hr hrs y] with ω he
    exact (hY ω r y hr).trans (he.trans (hZ ω r y hr).symm)
  · intro ω r y
    exact (congrFun (congrFun (congrFun hYc ω) r) y).trans (by simpa only [hApos] using hQ ω r y)
  · intro ω r y
    exact (congrFun (congrFun (congrFun hZc ω) r) y).trans (by
      simpa only [hAneg, ← hPrefix] using hR ω r y)
  · intro ω he
    exact (le_of_eq (hZ ω t x ht).symm).trans (he.trans (le_of_eq (hY ω t x ht)))

end RegularizedFiniteReplayHistory
end SBM

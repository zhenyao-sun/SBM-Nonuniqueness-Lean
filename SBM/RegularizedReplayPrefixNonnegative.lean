import SBM.RegularizedCanonicalSlotAlignment
import SBM.RegularizedFiniteReplayOrder

open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

/-- Every fixed-sign terminal replay is nonnegative at each observation,
since its reference realization is nonnegative and its shifted base
has the same law for all signs. -/
theorem RegularizedCanonicalSlotAlignment.field_ae_nonnegative
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hU : ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x)
    (hM : ∀ e t x, Measurable (fun z => field e z t x)) :
    ∀ e, ∀ t > 0, ∀ x, ∀ᵐ z ∂μ, 0 ≤ field e z t x := by
  intro e t ht x
  let Q := likelihoodMeasure P (chronologicalDensity (fun j => J.likelihood j (extendSigns e j)) n)
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hPos : ∀ᵐ ω ∂Q, 0 ≤ field e (J.liftSample e ω) t x := by
    filter_upwards [J.field_matches e t ht x, hQP.ae_le (hU t ht x)] with ω hf hu
    exact hf ▸ hu
  rw [← (J.measurePreserving e).map_eq]
  exact (ae_map_iff (J.measurePreserving e).measurable.aemeasurable
    (measurableSet_le measurable_const (hM e t x))).2 hPos

end SBM

namespace SBM.RegularizedFiniteReplayHistory

open SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {N : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs N → RegularizedReplayState W η d}

/-- Later controls do not change a completed prefix's controls. -/
theorem control_eq_through_prefix
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U)
    (e : Signs N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    (ω : Ω) {r : ℝ} (hr : r ≤ sourceGridClock m i) (x : ℝ) :
    (H.state e j).control ω r x = (H.state e i).control ω r x := by
  have hc : Monotone (sourceGridClock m) :=
    monotone_nat_of_le_succ fun k => le_add_of_nonneg_right hm.le
  revert hj
  induction j, hij using Nat.le_induction with
  | base => intro _; rfl
  | succ j hij ih =>
      intro hj
      let k : Fin N := ⟨j, Nat.lt_of_succ_le hj⟩
      obtain ⟨_, _, _, _, _, hControl, _⟩ := H.slot e k
      change (H.state e (k.val + 1)).control ω r x = _
      rw [hControl, ih (Nat.le_of_succ_le hj),
        show selectedReplayControl _ _ _ _ _ _ _ ω r x = 0 from
          if_neg (fun h => (hr.trans (hc hij)).not_gt h.2.1.1), add_zero]

/-- A continuation in which every subsequent sign is negative has
nonpositive control after the prefix. -/
theorem control_nonpos_after_prefix
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U)
    (hD : 0 < D) (hw₀ : ∀ y, 0 ≤ w y) (e : Signs N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    (hNeg : ∀ k : Fin N, i ≤ k.val → e k = false)
    (ω : Ω) {r : ℝ} (hr : sourceGridClock m i < r) (x : ℝ) :
    (H.state e j).control ω r x ≤ 0 := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base => intro hi; exact (H.control_zero_after e i hi ω r x hr).le
  | succ j hij ih =>
      intro hj
      let k : Fin N := ⟨j, Nat.lt_of_succ_le hj⟩
      obtain ⟨_, _, _, Q, _, hControl, _⟩ := H.slot e k
      change (H.state e (k.val + 1)).control ω r x ≤ 0
      rw [hControl]
      have hsign : signValue (extendSigns e k.val) = -1 := by
        simp [extendSigns, k.isLt, hNeg k hij, signValue]
      have hTilt : signValue (extendSigns e k.val) * tilt D / Real.sqrt m ≤ 0 := by
        rw [hsign]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (by norm_num) (by unfold tilt; positivity)) (Real.sqrt_nonneg _)
      have hWeight (ω : Ω) (y : ℝ) :
          0 ≤ sourceBump m ((proposal k (H.state e k)).center ω) w y :=
        mul_nonneg (Real.rpow_nonneg hm.le _) (hw₀ _)
      exact add_nonpos (ih (Nat.le_of_succ_le hj))
        (selectedReplayControl_nonpos hTilt hWeight Q.coordinate Q.stopping ω r x)

set_option maxHeartbeats 1700000 in
/-- Each frozen prefix is bounded below by the terminal replay with
the same completed signs and all later signs negative. Thus the
nonnegative terminal laws also establish nonnegative frozen fields. -/
theorem state_ae_nonnegative
    (hη : 0 < η) (hD : 0 < D) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {Bf : ℝ} (hBf : ∀ y, |f y| ≤ Bf) (hw₀ : ∀ y, 0 ≤ w y)
    {proposal : ∀ i, RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf) →
      RegularizedReplayProposal F (sourceGridClock m i) RX}
    {U : Signs N → RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf)}
    (H : RegularizedFiniteReplayHistory W η m D RX hm
      (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf) w N hw hunit proposal U)
    (hTerm : ∀ e, ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, 0 ≤ (U e).field ω t x)
    (e : Signs N) {i : ℕ} (hi : i ≤ N) :
    ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, 0 ≤ (H.state e i).field ω t x := by
  intro t ht x
  let e' (k : Fin N) := if k.val < i then e k else false
  have he : H.state e i = H.state e' i :=
    H.agrees_before e e' i fun k hk => by simp [e', hk]
  have hn (k : Fin N) (hk : i ≤ k.val) : e' k = false := if_neg hk.not_gt
  let s := sourceGridClock m i
  let X := H.state e i
  let Y := H.state e' N
  obtain ⟨X', hXc, hXInit, hXeq⟩ := X.exists_initial_version
  obtain ⟨Y', hYc, hYInit, hYeq⟩ := Y.exists_initial_version
  have hX₀ (x : ℝ) : ∀ᵐ ω ∂P, X'.field ω 0 x = f x := ae_of_all _ fun ω => by
    simpa [BoundedPredictableField.freeHeat, heatFlow] using hXInit ω 0 x le_rfl
  have hY₀ (x : ℝ) : ∀ᵐ ω ∂P, Y'.field ω 0 x = f x := ae_of_all _ fun ω => by
    simpa [BoundedPredictableField.freeHeat, heatFlow] using hYInit ω 0 x le_rfl
  have hStep (j : ℕ) (hj : j < N) (r : ℝ) (hr : 0 < r) (hrs : r ≤ sourceGridClock m j) (y : ℝ) :
      (fun ω => (H.state e' j).field ω r y) =ᵐ[P]
        fun ω => (H.state e' (j + 1)).field ω r y := by
    obtain ⟨_, _, _, _, _, _, h⟩ := H.slot e' ⟨j, hj⟩
    exact h r hr hrs y
  have hPast (r : ℝ) (hr : 0 < r) (hrs : r ≤ s) (y : ℝ) :
      (fun ω => X.source ω r y) =ᵐ[P] fun ω => Y.source ω r y := by
    have hc : Monotone (sourceGridClock m) :=
      monotone_nat_of_le_succ fun k => le_add_of_nonneg_right hm.le
    have hAt (j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
        (fun ω => (H.state e' i).field ω r y) =ᵐ[P]
          fun ω => (H.state e' j).field ω r y := by
      revert hj
      induction j, hij using Nat.le_induction with
      | base => intro _; exact EventuallyEq.rfl
      | succ j hij ih =>
        intro hj
        exact (ih (Nat.le_of_succ_le hj)).trans
          (hStep j (Nat.lt_of_succ_le hj) r hr (hrs.trans (hc hij)) y)
    have h := hAt N hi le_rfl
    change (fun ω => (H.state e' i).field ω r y) =ᵐ[P] fun ω => Y.field ω r y at h
    rw [← he] at h
    filter_upwards [h] with ω hw
    change X.control ω r y * regularizedCoeff η (X.field ω r y) =
      Y.control ω r y * regularizedCoeff η (Y.field ω r y)
    rw [show Y.control ω r y = X.control ω r y from
      (H.control_eq_through_prefix e' hi le_rfl ω hrs y).trans
        (congrFun (congrFun (congrFun (congrArg RegularizedReplayState.control he.symm) ω) r) y), hw]
  have hOrder := X'.compare_opposite_controls hη ht hf hBf Y' hX₀ hY₀
    (fun r hr hrs y => by
      filter_upwards [hPast r hr hrs y] with ω hP
      change X'.control ω r y * regularizedCoeff η (X'.field ω r y) =
        Y'.control ω r y * regularizedCoeff η (Y'.field ω r y)
      rw [hXc, hYc, hXeq ω r y hr, hYeq ω r y hr]
      exact hP)
    (fun ω r y hr => by
      rw [hXc, hYc, show X.control ω r y = 0 from H.control_zero_after e i hi ω r y hr]
      exact ⟨le_rfl, H.control_nonpos_after_prefix hD hw₀ e' hi le_rfl hn ω hr y⟩)
    t ⟨ht.le, le_rfl⟩ x
  filter_upwards [hOrder, hTerm e' t ht x] with ω ho hω
  rw [← H.terminal e'] at hω
  exact hω.trans ((le_of_eq (hYeq ω t x ht).symm).trans (ho.trans (le_of_eq (hXeq ω t x ht))))

end SBM.RegularizedFiniteReplayHistory

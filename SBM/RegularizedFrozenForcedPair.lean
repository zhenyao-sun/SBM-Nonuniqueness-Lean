import SBM.RegularizedForcedSignBranches
import SBM.RegularizedReplayPrefixNonnegative
import SBM.RegularizedReplayOrderedVersions

open MeasureTheory Filter Set
open scoped NNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ}
variable {N : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}

set_option maxHeartbeats 1400000 in
/-- The actual opposite-sign prefixes freeze into an ordered
nonnegative pair on one auxiliary white noise. The frozen fields
have the exact respective positive-time branch observations. -/
theorem exists_frozen_forced_pair
    (hη : 0 < η) (hD : 0 < D) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {Bf : ℝ} (hBf : ∀ y, |f y| ≤ Bf) (hw₀ : ∀ y, 0 ≤ w y)
    {proposal : ∀ i, RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf) →
      RegularizedReplayProposal F (sourceGridClock m i) RX}
    {U : Signs N → RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf)}
    (H : RegularizedFiniteReplayHistory W η m D RX hm
      (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf) w N hw hunit proposal U)
    (hTerm : ∀ e, ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, 0 ≤ (U e).field ω t x)
    (i : Fin N) (T : ℝ) :
    let F' := F.withAuxiliary (fairSigns N)
    let d := BoundedPredictableField.freeHeat (F := F') f hf.continuous.measurable hBf
    let W' := W.withAuxiliary (fairSigns N)
    let Q := auxiliaryMeasure P (fairSigns N)
    let a := sourceGridClock m (i.val + 1)
    ∃ (Y X : RegularizedReplayState W' η d),
      (∀ z t x, 0 < t → 0 ≤ X.field z t x ∧ 0 ≤ Y.field z t x) ∧
      (∀ z t x, t ∈ Icc (sourceGridClock m i) T → 0 < t → Y.field z t x ≤ X.field z t x) ∧
      (∀ z t x, a < t → X.control z t x = 0 ∧ Y.control z t x = 0) ∧
      (∀ t > 0, ∀ x, ∀ᵐ z ∂Q,
        X.field z t x = (H.state (forceSign (auxiliarySnd z) i true) (i.val + 1)).field (auxiliaryFst z) t x ∧
        Y.field z t x = (H.state (forceSign (auxiliarySnd z) i false) (i.val + 1)).field (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t →
        X.control z t x = (H.state (forceSign (auxiliarySnd z) i true) (i.val + 1)).control (auxiliaryFst z) t x ∧
        Y.control z t x = (H.state (forceSign (auxiliarySnd z) i false) (i.val + 1)).control (auxiliaryFst z) t x) ∧
      (∀ t > 0, t ≤ sourceGridClock m i → ∀ x,
        (fun z => X.field z t x) =ᵐ[Q] fun z => Y.field z t x) ∧
      (∀ z x, X.field z 0 x = f x ∧ Y.field z 0 x = f x) := by
  intro F' d W' Q a
  let X₀ := H.forceBranch d rfl i true (i.val + 1)
  let Y₀ := H.forceBranch d rfl i false (i.val + 1)
  have hZ (b : Bool) (t : ℝ) (ht : 0 < t) (x : ℝ) :
      ∀ᵐ z ∂Q, 0 ≤ (H.forceBranch d rfl i b (i.val + 1)).field z t x := by
    have ha : ∀ᵐ ω ∂P, ∀ e : Signs N,
        0 ≤ (H.state e (i.val + 1)).field ω t x :=
      ae_all_iff.2 fun e => H.state_ae_nonnegative hη hD hf hBf hw₀ hTerm e i.isLt t ht x
    filter_upwards [(measurePreserving_auxiliary_fst (P := P) (ν := fairSigns N)).quasiMeasurePreserving.ae ha]
      with z hz
    rw [(H.forceBranch_eval d rfl i b (i.val + 1) z ht x).1]
    exact hz (forceSign (auxiliarySnd z) i b)
  have hOrd (t : ℝ) (_ : t ∈ Icc (sourceGridClock m i) T) (ht : 0 < t) (x : ℝ) :
      (fun z => Y₀.field z t x) ≤ᵐ[Q] fun z => X₀.field z t x := by
    have hBase : ∀ᵐ ω ∂P, ∀ e : Signs N,
        (H.state (forceSign e i false) (i.val + 1)).field ω t x ≤
          (H.state (forceSign e i true) (i.val + 1)).field ω t x := by
      apply ae_all_iff.2
      intro e
      apply H.ordered_next_signs hη hD hf hBf hw₀ (forceSign e i true) (forceSign e i false) i
      · intro j hj
        have hji : j ≠ i := fun h => hj.ne (congrArg Fin.val h)
        simp only [forceSign, Function.update_of_ne hji]
      · simp [forceSign]
      · simp [forceSign]
      · exact ht
    filter_upwards [(measurePreserving_auxiliary_fst (P := P) (ν := fairSigns N)).quasiMeasurePreserving.ae hBase]
      with z hz
    change Y₀.field z t x ≤ X₀.field z t x
    rw [(H.forceBranch_eval d rfl i false (i.val + 1) z ht x).1,
      (H.forceBranch_eval d rfl i true (i.val + 1) z ht x).1]
    exact hz (auxiliarySnd z)
  obtain ⟨X, Y, hXc, hYc, hPos, hO, hEq⟩ :=
    X₀.exists_ordered_nonnegative_versions Y₀ (hZ true) (hZ false) hOrd
  obtain ⟨X',hX'c,hX'₀,hX'⟩ := X.exists_initial_version
  obtain ⟨Y',hY'c,hY'₀,hY'⟩ := Y.exists_initial_version
  have hXc' := hX'c.trans hXc
  have hYc' := hY'c.trans hYc
  refine ⟨Y', X', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z t x ht
    rw [hX' z t x ht,hY' z t x ht]
    exact hPos z t x ht
  · intro z t x ht hpos
    rw [hX' z t x hpos,hY' z t x hpos]
    exact hO z t x ht hpos
  · intro z t x ht
    rw [hXc', hYc']
    exact ⟨H.forceBranch_control_zero_after d rfl i true (i.val + 1) i.isLt z t x ht,
      H.forceBranch_control_zero_after d rfl i false (i.val + 1) i.isLt z t x ht⟩
  · intro t ht x
    filter_upwards [hEq t ht x] with z hz
    rw [hX' z t x ht,hY' z t x ht]
    exact ⟨hz.1.trans (H.forceBranch_eval d rfl i true (i.val + 1) z ht x).1,
      hz.2.trans (H.forceBranch_eval d rfl i false (i.val + 1) z ht x).1⟩
  · intro z t x ht
    rw [hXc', hYc']
    exact ⟨(H.forceBranch_eval d rfl i true (i.val + 1) z ht x).2,
      (H.forceBranch_eval d rfl i false (i.val + 1) z ht x).2⟩
  · intro t ht hts x
    filter_upwards [hEq t ht x, H.forceBranch_ae_eq_through_start d rfl i ht hts x] with z hz he
    rw [hX' z t x ht,hY' z t x ht]
    exact hz.1.trans (he.trans hz.2.symm)
  · intro z x
    have hd₀ : d.val z 0 x = f x := by simp [d,BoundedPredictableField.freeHeat,heatFlow]
    exact ⟨(hX'₀ z 0 x le_rfl).trans hd₀,(hY'₀ z 0 x le_rfl).trans hd₀⟩

end SBM.RegularizedFiniteReplayHistory

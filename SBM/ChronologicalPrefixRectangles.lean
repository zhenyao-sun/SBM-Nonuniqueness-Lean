import SBM.ChronologicalNoisePast
import SBM.ChronologicalSignLaw

open MeasureTheory Set Filter
open SBM.SelectionSignProjection

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A rectangle in the shifted history has an adapted representative
that depends pointwise on the preceding signs only. This version can
be used in the fair-sign averaging identity. -/
theorem WhiteNoise.exists_chronologicalPrefixRectangle (W : WhiteNoise F)
    (clock : ℕ → ℝ) (hClock : Monotone clock) {n : ℕ} (i : Fin n) (hi : 0 ≤ clock i)
    (k : ℕ → Bool → PredictableL2 F)
    (hSupp : ∀ j < n, ∀ b z, z.2.1 ∉ Ioc (clock j) (clock (j + 1)) → (k j b).val z = 0)
    (r : Rectangle) (hr : r.stop ≤ clock i) :
    ∃ V : Signs n → Ω → ℝ,
      (∀ e, Measurable[F.filtration (clock i)] (V e)) ∧
      (∀ e e', (∀ j : Fin n, j.val < i.val → e j = e' j) → V e = V e') ∧
      (∀ e, V e =ᵐ[P] W.shiftedWalshValue
        (PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) (fun j => k j (extendSigns e j)))
        r.predictableIndicator) := by
  let zero := PredictableL2.finsetLinear (∅ : Finset ℕ) (fun _ => 1) (fun j => k j false)
  let earlier (e : Signs n) (j : ℕ) := if j < i.val then k j (extendSigns e j) else zero
  let total (e : Signs n) := PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) (earlier e)
  refine ⟨fun e => W.shiftedRectangleValue (total e) hi r, ?_, ?_, ?_⟩
  · intro e
    exact (W.shiftedRectangleValue_measurable (total e) hi r).mono (F.filtration.mono hr) le_rfl
  · intro e e' he
    have hEq : earlier e = earlier e' := by
      funext j
      by_cases hj : j < i.val
      · have hn := hj.trans i.isLt
        simp only [earlier, if_pos hj, extendSigns, dif_pos hn, he ⟨j, hn⟩ hj]
      · simp only [earlier, if_neg hj]
    simp only [total, hEq]
  · intro e
    refine (W.shiftedRectangleValue_ae_eq (total e) hi hr).trans (EventuallyEq.of_eq ?_)
    apply W.shiftedRectangle_eq_of_agree_past clock hClock n i
    · intro j hj z hz
      by_cases h : j < i.val
      · simpa only [earlier, if_pos h] using hSupp j hj (extendSigns e j) z hz
      · simp only [earlier, if_neg h, zero, PredictableL2.finsetLinear, Finset.sum_empty]
    · exact fun j hj => hSupp j hj _
    · intro j hj
      exact if_pos hj
    · exact hr

end SBM

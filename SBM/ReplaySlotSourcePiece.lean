import SBM.RegularizedTerminalSourceVariation
import SBM.SelectionSourceRescale

open MeasureTheory Set Filter
open SBM.SelectionSourceBudget SBM.SelectionPacking SBM.SelectionSignProjection

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

/-- A slot source is extended by zero in the full space-time
Lebesgue measure without changing its integral on the slot. -/
theorem integrable_source_piece {f : SpaceTime → ℝ} (hf : Integrable f intensity)
    {s t : ℝ} (hs : 0 ≤ s) :
    Integrable ((Ioc s t ×ˢ (univ : Set ℝ)).indicator f) sourceVolume := by
  refine (integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).2 ?_
  have h : sourceVolume.restrict (Ioc s t ×ˢ (univ : Set ℝ)) =
      intensity.restrict (Ioc s t ×ˢ (univ : Set ℝ)) := by
    rw [intensity_restrict_interval hs]
    unfold sourceVolume
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable f (sourceVolume.restrict (Ioc s t ×ˢ (univ : Set ℝ)))
  rw [h]
  exact hf.integrableOn

namespace RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

/-- The actual source in a grid slot gives an integrable original-scale
piece with the required compact support and variation. -/
theorem terminal_slot_piece
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (hD : 0 < D) (hw₀ : ∀ y, 0 ≤ w y) (hSupp : ∀ y, 2 < |y| → w y = 0)
    (e : Signs n) (ω : Ω)
    (hI : Integrable (fun z : SpaceTime => (U e).source ω z.1 z.2) intensity)
    (j : Fin n)
    (hVar : signValue (e j) * (∫ r in sourceGridClock m j..sourceGridClock m j+m,
      ∫ x, (U e).source ω r x) ≤ m) :
    let s := sourceGridClock m j
    let x := (proposal j (H.state e j)).center ω
    let piece := (Ioc s (s+m) ×ˢ (univ : Set ℝ)).indicator
      (fun z : SpaceTime => (U e).source ω z.1 z.2)
    Integrable piece sourceVolume ∧
    (∀ z ∉ Icc s (s+m) ×ˢ Icc (x-2*Real.sqrt m) (x+2*Real.sqrt m), piece z = 0) ∧
    (∫ r in s..s+m, ∫ y, |piece (r,y)|) ≤ m := by
  intro s x piece
  have hs : 0 ≤ s := by
    dsimp [s]
    induction j.val with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  refine ⟨integrable_source_piece hI hs, ?_, ?_⟩
  · intro z hz
    by_cases htime : z.1 ∈ Ioc s (s+m)
    · have hFar : 2 * Real.sqrt m < |z.2 - x| := by
        apply lt_of_not_ge
        intro h
        apply hz
        refine ⟨⟨htime.1.le,htime.2⟩, ?_⟩
        have h' := abs_le.mp h
        exact ⟨by linarith [h'.1],by linarith [h'.2]⟩
      exact (indicator_of_mem (show z ∈ Ioc s (s+m) ×ˢ (univ : Set ℝ) from ⟨htime,mem_univ _⟩) _).trans
        (H.terminal_source_zero_outside_slot_bump e j hSupp ω htime z.2 (Or.inr hFar))
    · exact indicator_of_notMem (fun h => htime h.1) _
  · have hst : s ≤ s+m := le_add_of_nonneg_right hm.le
    have hEq : (∫ r in s..s+m, ∫ y, |piece (r,y)|) =
        ∫ r in s..s+m, ∫ y, |(U e).source ω r y| := by
      rw [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc s (s+m))
        measurableSet_Ioc] with r hr
      exact integral_congr_ae (ae_of_all _ fun y => congrArg abs
        (indicator_of_mem (show (r,y) ∈ Ioc s (s+m) ×ˢ (univ : Set ℝ) from ⟨hr,mem_univ _⟩) _))
    rw [hEq,H.terminal_slot_variation_eq_signed_mass hD hw₀ e j ω]
    exact hVar

end RegularizedFiniteReplayHistory
end SBM

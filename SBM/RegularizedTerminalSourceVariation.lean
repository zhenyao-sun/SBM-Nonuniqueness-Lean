import SBM.RegularizedTerminalControlSupport
import SBM.CanonicalTerminalSlotBudget

open MeasureTheory Set Filter
open SBM.SelectionSignProjection

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

/-- The absolute variation of the terminal source on each slot
equals its signed mass, using the actual sign of its control. -/
theorem terminal_slot_variation_eq_signed_mass
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (hD : 0 < D) (hw₀ : ∀ y, 0 ≤ w y)
    (e : Signs n) (i : Fin n) (ω : Ω) :
    let s := sourceGridClock m i
    (∫ r in s..s+m, ∫ x, |(U e).source ω r x|) =
      signValue (e i) * (∫ r in s..s+m, ∫ x, (U e).source ω r x) := by
  intro s
  have hst : s ≤ s+m := le_add_of_nonneg_right hm.le
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc s (s+m)) measurableSet_Ioc] with r hr
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have hcontrol := H.terminal_control_sign_on_slot hD hw₀ e i ω hr x
    have hsrc : 0 ≤ signValue (e i) * (U e).source ω r x := by
      change 0 ≤ signValue (e i) *
        ((U e).control ω r x * regularizedCoeff η ((U e).field ω r x))
      rw [← mul_assoc]
      exact mul_nonneg hcontrol (regularizedCoeff_nonneg _ _)
    cases hh : e i
    · simp only [signValue, hh, Bool.false_eq_true, if_false, neg_one_mul] at hsrc ⊢
      exact abs_of_nonpos (neg_nonneg.mp hsrc)
    · simp only [signValue, hh, if_true, one_mul] at hsrc ⊢
      exact abs_of_nonneg hsrc

end SBM.RegularizedFiniteReplayHistory

import SBM.RegularizedReplaySourceBudget
import SBM.RegularizedSelectedReplaySlot
import SBM.SelectionSignProjection
import SBM.TestedSourceVariation

open MeasureTheory Set Filter
open SBM.SelectionSignedSourceMass SBM.SelectionSignProjection

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The actual selected reference source inherits the stopped
variation cap, on selected and rejected outcomes alike. -/
theorem regularized_selectedSource_variation {η m s D : ℝ}
    (hm : 0 < m) (hD : 0 < D) (e : Bool) (A : Set Ω)
    (u : Field Ω) (w : Ω → ℝ → ℝ) (hw : ∀ ω x, 0 ≤ w ω x)
    (Y : ℝ → Ω → ℝ) (G : Ω → ℝ → ℝ)
    (hY : ∀ ω, ContinuousOn (fun r => Y r ω) (Icc s (s + m))) (hY₀ : Y s =ᵐ[P] 0)
    (hG : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (hRate : ∀ᵐ ω ∂P, ∀ r, G ω r = ∫ x, w ω x * regularizedCoeff η (u ω r x)) :
    let τ (ω : Ω) := sourceStopTime m s D (fun r => Y r ω) (G ω)
    let control := selectedReplayControl A s m (signValue e * tilt D / Real.sqrt m) w Y τ
    ∀ᵐ ω ∂P, (∫ r in s..s + m, ∫ x, |regularizedDriftSource η control u ω r x|) ≤ m := by
  intro τ control
  have he : |signValue e| = 1 := by cases e <;> norm_num [signValue]
  filter_upwards [hY₀, hRate] with ω hω hRateω
  by_cases hA : ω ∈ A
  · let G₀ (r : ℝ) := ∫ x, w ω x * regularizedCoeff η (u ω r x)
    have hG₀ : G₀ = G ω := (funext hRateω).symm
    have hInt : IntervalIntegrable G₀ volume s (s + m) := by rw [hG₀]; exact hG ω
    have h := (regularized_replay_source_variation (η := η) hm hD he (hw ω) (hY ω) hω (u ω)
      hInt).2
    have heq : ∀ r x, regularizedDriftSource η control u ω r x =
        regularizedDriftSource η (stopControl (fun (_ : Unit) => τ ω)
          (clippedTiltControl s (s + m) (signValue e * tilt D / Real.sqrt m) (fun r _ => Y r ω) (w ω)))
          (fun _ => u ω) () r x := by
      intro r x
      unfold regularizedDriftSource
      congr 1
      change selectedReplayControl A s m (signValue e * tilt D / Real.sqrt m) w Y τ ω r x = _
      by_cases hr : r ∈ Ioc s (s + m) <;> by_cases hs : r ≤ τ ω <;>
        simp [selectedReplayControl, stopControl, clippedTiltControl, hA, hr, hs]
    simp_rw [heq]
    change (∫ r in s..s + m, ∫ x,
      |regularizedDriftSource η (stopControl
        (fun (_ : Unit) => sourceStopTime m s D (fun r => Y r ω) (G ω))
        (clippedTiltControl s (s + m) (signValue e * tilt D / Real.sqrt m) (fun r _ => Y r ω) (w ω)))
        (fun _ => u ω) () r x|) ≤ m
    rw [← hG₀]
    exact h
  · have heq : ∀ r x, regularizedDriftSource η control u ω r x = 0 := by
      intro r x
      simp [regularizedDriftSource, control, selectedReplayControl, hA]
    simp [heq, hm.le]

end SBM

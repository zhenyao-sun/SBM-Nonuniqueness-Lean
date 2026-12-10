import SBM.RegularizedCanonicalSlotAlignment
import SBM.SelectionBrownianSource
import SBM.SelectedBrownianLaw

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceTruncation
open SBM.SelectionBrownianSource SBM.SelectionBrownianMaximal SBM.SelectionSourceBudget

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base}
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

set_option maxHeartbeats 1600000 in
/-- The actual selected source stop retains at least half the incoming
normalized occupation lower bound. The Brownian crossing estimate is
used on the actual conditional reference law. -/
theorem RegularizedCanonicalSlotAlignment.selected_stopped_occupation_lower
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hm : 0 < m) (hD : 0 < D) (i : ℕ)
    (hA : MeasurableSet[F.filtration (sourceGridClock m i)] (A i)) (hAP : P (A i) ≠ 0)
    (hw₀ : ∀ y, 0 ≤ w y) :
    let s := sourceGridClock m i
    let Q := P[|A i]
    let β := J.occupation i
    let B := J.coordinate i
    let τ (ω : Ω) := sourceStopTime m s D (fun t => B t ω) (β ω)
    ∀ {c K : ℝ},
      Integrable (Function.uncurry β) (Q.prod (volume.restrict (Ioc s (s + m)))) →
      MemLp (fun ω => normalizedMass m s (β ω)) 2 Q →
      c ≤ (∫ ω, normalizedMass m s (β ω) ∂Q) →
      (∫ ω, normalizedMass m s (β ω) ^ 2 ∂Q) ≤ K →
      2 * (Real.sqrt K * Real.sqrt (1 + K)) ≤ c * D →
      (∀ᵐ ω ∂Q, ∀ r ∈ Icc s (τ ω), |B r ω| ≤ D * Real.sqrt m) ∧
      (m * Real.sqrt m) * (c / 2) ≤ ∫ ω, (∫ r in s..s + m, stoppedRate β τ ω r) ∂Q := by
  intro s Q β B τ c K hβ hMass hMean hSq hLarge
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hAP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  have hClock (j : ℕ) : 0 ≤ sourceGridClock m j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact add_nonneg ih hm.le
  have hs : 0 ≤ s := hClock i
  have hst : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hτ := J.stop_time i
  have hτm : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hβI (ω : Ω) : IntervalIntegrable (β ω) volume s (s + m) := J.occupation_integrable i ω
  have hB₀ : B s =ᵐ[Q] 0 := hQP.ae_le (J.coordinate_initial i)
  have hBc (ω : Ω) : ContinuousOn (fun r => B r ω) (Icc s (s + m)) :=
    (J.coordinate_continuous i ω).continuousOn
  have hAd (r : ℝ) (hr : r ∈ Icc s (s + m)) : Measurable[F.filtration r] (B r) :=
    J.coordinate_adapted i r (hs.trans hr.1)
  have hLaw (r : ℝ) (hr : r ∈ Icc s (s + m)) (t : ℝ) (ht : t ∈ Icc s (s + m)) (hrt : r ≤ t) :
      HasLaw (B t - B r) (gaussianReal 0 (t - r).toNNReal) Q ∧
      Indep ((borel ℝ).comap (B t - B r)) (F.filtration r) Q := by
    obtain ⟨hL, hI⟩ := J.coordinate_increment i r hr t ht hrt
    exact hasLaw_indep_cond_event_of_indep (F.filtration.le r)
      (F.filtration.mono hr.1 _ hA) hAP
      (((hAd t ht).mono (F.filtration.le t) le_rfl).sub
        ((hAd r hr).mono (F.filtration.le r) le_rfl)) hL hI
  let brownian := {ω | ∃ r ∈ Icc s (s + m), D * Real.sqrt m ≤ |B r ω|}
  have hBrownian : Q.real brownian ≤ 1 / D ^ 2 :=
    brownian_interval_crossing_le hm hD hB₀ (ae_of_all _ hBc)
      (fun r hr => (hAd r hr).stronglyMeasurable)
      (fun r hr t ht hrt => (hLaw r hr t ht hrt).1)
      (fun r hr t ht hrt => (hLaw r hr t ht hrt).2)
  have hNonneg : ∀ᵐ ω ∂Q, ∀ r, 0 ≤ β ω r := by
    filter_upwards [hQP.ae_le (J.occupation_formula i)] with ω hω r
    change 0 ≤ J.occupation i ω r
    rw [hω r]
    exact integral_nonneg fun y => mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hm.le _) (hw₀ _)) (regularizedCoeff_nonneg _ _)
  have hCap : ∀ᵐ ω ∂Q, ∀ r ∈ Icc s (τ ω), |B r ω| ≤ D * Real.sqrt m := by
    filter_upwards [hB₀] with ω hω r hr
    exact (sourceStopTime_caps hm hD (hBc ω) hω (hβI ω) r hr).1
  refine ⟨hCap, ?_⟩
  let crossing := brownian ∪ {ω | ¬ ∀ r, 0 ≤ β ω r}
  have hCross : Q.real crossing ≤ 1 / D ^ 2 := by
    refine (le_of_eq (measureReal_congr ?_)).trans hBrownian
    filter_upwards [hNonneg] with ω hω
    apply propext
    change (ω ∈ brownian ∨ ¬ ∀ r, 0 ≤ β ω r) ↔ ω ∈ brownian
    exact ⟨fun h => h.elim id (fun hn => False.elim (hn hω)), Or.inl⟩
  let bad := {ω | τ ω < s + m}
  have hBad : MeasurableSet bad := measurableSet_lt hτm measurable_const
  have hStop : bad ⊆ crossing ∪ {ω | D ≤ normalizedMass m s (β ω)} := by
    intro ω hω
    by_cases hGood : ∀ r, 0 ≤ β ω r
    · have hh := (clampedFirstHit_spec hst (fun _ h => h.1)).2.2 hω
      obtain ⟨r, hr, hCross | hHit⟩ := hh
      · exact Or.inl (Or.inl ⟨r, hr, hCross⟩)
      · exact Or.inr (sourceHit_le_normalizedMass hm hr hGood (hβI ω) hHit)
    · exact Or.inl (Or.inr hGood)
  have hMass₀ : ∀ᵐ ω ∂Q, 0 ≤ normalizedMass m s (β ω) := by
    filter_upwards [hNonneg] with ω hω
    unfold normalizedMass
    rw [intervalIntegral.integral_of_le hst]
    exact mul_nonneg (by positivity) (integral_nonneg hω)
  have hKeep := fullInterval_mass_ge hD zero_le_one hMass hMass₀ hMean hSq hBad hStop hCross hLarge
  let β' (ω : Ω) (r : ℝ) := max 0 (β ω r)
  have hβ' : Integrable (Function.uncurry β') (Q.prod (volume.restrict (Ioc s (s + m)))) := by
    apply hβ.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hNonneg] with z h
    exact (max_eq_right (h z.2)).symm
  have hTrunc := stoppedRate_expectation_ge hm β' τ hτm (fun _ _ => le_max_left _ _) hβ'
  have hBefore : (∫ ω in badᶜ, normalizedMass m s (β' ω) ∂Q) =
      ∫ ω in badᶜ, normalizedMass m s (β ω) ∂Q := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hNonneg] with ω hω
    have h : β' ω = β ω := funext fun r => max_eq_right (hω r)
    rw [h]
  have hAfter : (∫ ω, (∫ r in s..s + m, stoppedRate β' τ ω r) ∂Q) =
      ∫ ω, (∫ r in s..s + m, stoppedRate β τ ω r) ∂Q := by
    apply integral_congr_ae
    filter_upwards [hNonneg] with ω hω
    have h : β' ω = β ω := funext fun r => max_eq_right (hω r)
    simp only [stoppedRate, h]
  exact (mul_le_mul_of_nonneg_left hKeep (by positivity)).trans
    (by simpa only [hBefore, hAfter, bad] using hTrunc)

end SBM

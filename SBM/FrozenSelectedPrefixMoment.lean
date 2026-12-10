import SBM.FrozenSelectedObservation

open MeasureTheory ProbabilityTheory Set Filter Finset
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionInitialScreens
open SBM.SelectionScreenInitialEnvelope SBM.SelectionPacking

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

set_option maxHeartbeats 1900000 in
/-- Transfer the forced terminal prefix estimate to the actual frozen
field under selection on the fair-sign auxiliary space. -/
theorem frozen_selected_prefix_moment
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (V : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
    (i : Fin n) (b : Bool) (N : ℕ) (α : ℝ)
    (hField : ∀ t > 0, ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      V.field z t x = (H.state (forceSign (auxiliarySnd z) i b) (i.val + 1)).field (auxiliaryFst z) t x)
    {t : ℝ} (ht₀ : 0 < t) (ht : t ≤ sourceGridClock m (i.val + 1)) :
    let μ := (fairSigns n).prod P
    let Q := auxiliaryMeasure P (fairSigns n)
    let Ω' := AuxiliarySample P (fairSigns n)
    let read (e : Signs n) := proposal i (H.state e i)
    let gate := {z : Signs n × Ω | z.2 ∈ (read (forceSign z.1 i b)).selected}
    let E := {z : Ω' | auxiliaryFst z ∈ (read (auxiliarySnd z)).selected}
    let A (z : Ω') := (read (auxiliarySnd z)).center (auxiliaryFst z)
    let Y (z : Ω') := prefixScreen N (fun j => fieldDyadicScreen α (A z) j (V.field z t))
    let Z (z : Signs n × Ω) := prefixScreen N (fun j =>
      fieldDyadicScreen α ((read (forceSign z.1 i b)).center z.2) j
        ((U (forceSign z.1 i b)).field z.2 t))
    Integrable Z μ[|gate] →
    Q E = μ gate ∧ Integrable Y Q[|E] ∧ (∫ z, Y z ∂Q[|E]) = ∫ z, Z z ∂μ[|gate] := by
  intro μ Q Ω' read gate E A Y Z hZi
  let swap (z : Ω') := (auxiliarySnd z,auxiliaryFst z)
  have hSwap : MeasurePreserving swap Q μ := measurePreserving_auxiliary_signFirst n
  have hGate : MeasurableSet gate := by
    have he : gate = ⋃ e : Signs n, ({e} : Set (Signs n)) ×ˢ (read (forceSign e i b)).selected := by
      ext z
      simp [gate]
    rw [he]
    exact MeasurableSet.iUnion fun e =>
      (measurableSet_singleton e).prod (F.filtration.le _ _ (read (forceSign e i b)).selected_measurable)
  have hPre : E = swap ⁻¹' gate := by
    ext z
    change auxiliaryFst z ∈ (read (auxiliarySnd z)).selected ↔
      auxiliaryFst z ∈ (read (forceSign (auxiliarySnd z) i b)).selected
    rw [show read (forceSign (auxiliarySnd z) i b) = read (auxiliarySnd z) from H.forced_proposal_eq_current _ i b]
  have hSwap' : MeasurePreserving swap Q[|E] μ[|gate] := hPre ▸ measurePreserving_cond_preimage hSwap hGate
  have hSwapInt : Integrable (Z ∘ swap) Q[|E] := hSwap'.integrable_comp_of_integrable hZi
  have hAe : Y =ᵐ[Q] Z ∘ swap := by
    have h := H.frozen_prefix_ae_eq_terminal V i b N α hField ht₀ ht
    filter_upwards [h] with z hz
    change _ = prefixScreen N (fun j =>
      fieldDyadicScreen α ((read (forceSign (auxiliarySnd z) i b)).center (auxiliaryFst z)) j
        ((U (forceSign (auxiliarySnd z) i b)).field (auxiliaryFst z) t))
    rw [show read (forceSign (auxiliarySnd z) i b) = read (auxiliarySnd z) from H.forced_proposal_eq_current _ i b]
    exact hz
  have hEq : Y =ᵐ[Q[|E]] Z ∘ swap := cond_absolutelyContinuous.ae_le hAe
  refine ⟨hPre ▸ hSwap.measure_preimage hGate.nullMeasurableSet, hSwapInt.congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq]
  exact (integral_map hSwap'.measurable.aemeasurable (by
    rw [hSwap'.map_eq]
    exact hZi.aestronglyMeasurable)).symm.trans (by rw [hSwap'.map_eq])

end SBM.RegularizedFiniteReplayHistory

import SBM.FrozenSharedStoppedIntervalTest
import SBM.FrozenInitialConditioning

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

/-- Positivity at deterministic times passes to a continuous tested
version simultaneously, so that a stopped terminal value can be
discarded on paths that hit the growth floor. -/
theorem ae_nonneg_continuousOn_of_nonneg_slices
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {a b : ℝ} (hab : a ≤ b)
    (V : ℝ → Ω → ℝ)
    (hV : ∀ᵐ ω ∂Q, ContinuousOn (V · ω) (Icc a b))
    (hPos : ∀ t ∈ Icc a b, ∀ᵐ ω ∂Q, 0 ≤ V t ω) :
    ∀ᵐ ω ∂Q, ∀ t ∈ Icc a b, 0 ≤ V t ω := by
  let c (t : ℝ) := max a (min b t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcI (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hp (q : ℚ) : ∀ᵐ ω ∂Q, 0 ≤ V (c q) ω := hPos (c q) (hcI q)
  filter_upwards [hV, ae_all_iff.mpr hp] with ω hV hq t ht
  have hC : Continuous (fun s => V (c s) ω) := hV.comp_continuous hc hcI
  have hClosed : IsClosed {s : ℝ | 0 ≤ V (c s) ω} := isClosed_le continuous_const hC
  have hsub : range (fun q : ℚ => (q : ℝ)) ⊆ {s : ℝ | 0 ≤ V (c s) ω} := by
    rintro _ ⟨q, rfl⟩
    exact hq q
  have hh := closure_minimal hsub hClosed (Rat.denseRange_cast t)
  change 0 ≤ V (c t) ω at hh
  simpa only [c, min_eq_right ht.2, max_eq_right ht.1] using hh

set_option maxHeartbeats 1600000 in
/-- The selected-law expected backward test on the survival event
is bounded by the stopped source and reciprocal cross drift. -/
theorem integral_surviving_test_le_of_stopped_identity
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a T : ℝ} (haT : a ≤ T) (ℱ : Filtration (Icc a T) inferInstance)
    {E : Set Ω} (hE : ∀ t, MeasurableSet[ℱ t] E) (hEQ : Q E ≠ 0)
    (V H : ℝ → Ω → ℝ) {τ : Ω → ℝ}
    (hτ : ∀ ω, a ≤ τ ω)
    {t : Icc a T} (hSurv : MeasurableSet {ω | (t : ℝ) < τ ω})
    (hVc : ∀ᵐ ω ∂Q, ContinuousOn (V · ω) (Icc a t))
    (hPos : ∀ r ∈ Icc a t, ∀ᵐ ω ∂Q, 0 ≤ V r ω)
    (hH : V t =ᵐ[Q] H t)
    (N : Icc a T → Ω → ℝ) (hN : Martingale N ℱ Q)
    (hN₀ : ∀ᵐ ω ∂Q[|E], N ⟨a, le_rfl, haT⟩ ω = 0)
    {S C : Ω → ℝ} (hS : Integrable S (Q[|E])) (hC : Integrable C (Q[|E]))
    (hTest : (fun ω => V (min (t : ℝ) (τ ω)) ω) =ᵐ[Q[|E]] fun ω => N t ω + S ω + C ω) :
    Integrable ({ω | (t : ℝ) < τ ω}.indicator (H t)) (Q[|E]) ∧
    (∫ ω in {ω | (t : ℝ) < τ ω}, H t ω ∂Q[|E]) ≤
      (∫ ω, S ω ∂Q[|E]) + ∫ ω, C ω ∂Q[|E] := by
  let Q₀ := Q[|E]
  let G : Set Ω := {ω | (t : ℝ) < τ ω}
  let J (ω : Ω) := V (min (t : ℝ) (τ ω)) ω
  have hAc : Q₀ ≪ Q := cond_absolutelyContinuous
  have hN' := martingale_cond_initial_event hEQ hE hN
  have hNint : (∫ ω, N t ω ∂Q₀) = 0 := by
    have hh := hN'.setIntegral_eq (i := ⟨a, le_rfl, haT⟩) (j := t) t.2.1
      (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hh
    exact hh.symm.trans ((integral_congr_ae hN₀).trans (integral_zero _ _))
  have hJi : Integrable J Q₀ := (((hN'.integrable t).add hS).add hC).congr hTest.symm
  have hJ₀ : ∀ᵐ ω ∂Q₀, 0 ≤ J ω := by
    filter_upwards [hAc.ae_le (ae_nonneg_continuousOn_of_nonneg_slices t.2.1 V hVc hPos)] with ω hw
    exact hw _ ⟨le_min t.2.1 (hτ ω), min_le_left _ _⟩
  have hG : G.indicator J =ᵐ[Q₀] G.indicator (H t) := by
    filter_upwards [hAc.ae_le hH] with ω hw
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω, J, min_eq_left (show (t : ℝ) ≤ τ ω from hω.le), hw]
    · simp only [indicator_of_notMem hω]
  have hGi := (hJi.indicator hSurv).congr hG
  refine ⟨hGi, ?_⟩
  rw [← integral_indicator hSurv, ← integral_congr_ae hG]
  refine (integral_mono_ae (hJi.indicator hSurv) hJi (hJ₀.mono fun ω hω => ?_)).trans_eq ?_
  · by_cases hw : ω ∈ G
    · rw [indicator_of_mem hw]
    · rwa [indicator_of_notMem hw]
  · rw [integral_congr_ae hTest]
    calc
      _ = (∫ ω, N t ω + S ω ∂Q₀) + ∫ ω, C ω ∂Q₀ :=
        integral_add ((hN'.integrable t).add hS) hC
      _ = _ := by
        have he : (∫ ω, N t ω + S ω ∂Q₀) = (∫ ω, N t ω ∂Q₀) + ∫ ω, S ω ∂Q₀ :=
          integral_add (hN'.integrable t) hS
        rw [he, hNint, zero_add]

end SBM

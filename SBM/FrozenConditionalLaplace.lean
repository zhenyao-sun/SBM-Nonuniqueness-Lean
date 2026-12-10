import SBM.FrozenInitialConditioning
import SBM.CriticalWeightedLaplaceTest

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ}

set_option maxHeartbeats 1300000 in
/-- The exact scalar exponential identity under conditioning on an
initial event. The tested paths and compensator are the original
processes restricted to that event. -/
theorem expected_exp_neg_of_initial_event
    {T K₀ : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K₀)
    {S : Set Ω} (hS : P S ≠ 0) (hSm : ∀ t, MeasurableSet[F t] S)
    (hStart : ∀ t, F 0 ≤ F t)
    (X M A E b v : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hE : Adapted F E) (hM : Martingale M F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hAc : ∀ ω, Continuous (fun t => A t ω)) (hEc : ∀ ω, Continuous (fun t => E t ω))
    (hM₀ : ∀ ω, M 0 ω = 0)
    (hInit : ∀ᵐ ω ∂P[|S], |X 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀)
    (hbm : Measurable (uncurry b)) (hvm : Measurable (uncurry v))
    (hbi : Integrable (fun w : Ω × ℝ => b w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hvi : Integrable (fun w : Ω × ℝ => v w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hCap : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E r ω ∧ v r ω ∈ Icc 0 (E r ω))
    (hPath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω + (∫ s in Ioc 0 t, b s ω) ∧ A t ω = ∫ s in Ioc 0 t, v s ω)
    (hPos : ∀ t ∈ Icc 0 T, 0 ≤ᵐ[P[|S]] X t) :
    (∫ ω, Real.exp (-X T ω) ∂P[|S]) = (∫ ω, Real.exp (-X 0 ω) ∂P[|S]) +
      ∫ t in Ioc 0 T, ∫ ω, Real.exp (-X t ω) * (v t ω / 2 - b t ω) ∂P[|S] := by
  let Q := P[|S]
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hS
  let G := {ω | |X 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀}
  have hSQ : ∀ᵐ ω ∂Q, ω ∈ G := hInit
  have hGm (t : ℝ) : MeasurableSet[F t] G := by
    have hx := (hX 0).measurable.mono (hStart t) le_rfl
    have he := (hE 0).measurable.mono (hStart t) le_rfl
    letI : MeasurableSpace Ω := F t
    exact (measurableSet_le hx.abs measurable_const).inter (measurableSet_le he measurable_const)
  let X' (t : ℝ) := G.indicator (X t)
  let E' (t : ℝ) := G.indicator (E t)
  have hX' : Adapted F X' := fun t => (hX t).indicator (hGm t)
  have hE' : Adapted F E' := fun t => (hE t).indicator (hGm t)
  have hX'c (ω : Ω) : Continuous (fun t => X' t ω) := by
    by_cases hω : ω ∈ G <;> simp [X', hω, hXc ω, continuous_const]
  have hE'c (ω : Ω) : Continuous (fun t => E' t ω) := by
    by_cases hω : ω ∈ G <;> simp [E', hω, hEc ω, continuous_const]
  have hInit' (ω : Ω) : M 0 ω = 0 ∧ |X' 0 ω| ≤ K₀ ∧ E' 0 ω ≤ K₀ := by
    refine ⟨hM₀ ω, ?_⟩
    by_cases hω : ω ∈ G
    · simpa only [X', E', indicator_of_mem hω] using hω
    · simp [X', E', hω, hK]
  have hCap' : ∀ᵐ ω ∂Q, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E' r ω ∧ v r ω ∈ Icc 0 (E' r ω) := by
    filter_upwards [hSQ, cond_absolutelyContinuous.ae_le hCap] with ω hw hc
    simpa only [E', indicator_of_mem hw] using hc
  have hPath' : ∀ᵐ ω ∂Q, ∀ t ∈ Icc 0 T,
      X' t ω = X' 0 ω + M t ω + (∫ s in Ioc 0 t, b s ω) ∧ A t ω = ∫ s in Ioc 0 t, v s ω := by
    filter_upwards [hSQ, cond_absolutelyContinuous.ae_le hPath] with ω hw he
    simpa only [X', indicator_of_mem hw] using he
  have hPos' (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ᵐ[Q] X' t := by
    filter_upwards [hSQ, hPos t ht] with ω hw hp
    simpa only [X', indicator_of_mem hw] using hp
  have hIt := expected_exp_neg_ito (P := Q) (F := F) hT hK X' M A E' b v hX' hE'
    (martingale_cond_initial_event hS hSm hM) (martingale_cond_initial_event hS hSm hA)
    hX'c hMc hAc hE'c hInit' hbm hvm (integrable_cond_initial_event_prod _ hS hbi)
    (integrable_cond_initial_event_prod _ hS hvi) hCap' hPath' hPos'
  have hEnd (t : ℝ) : (∫ ω, Real.exp (-X' t ω) ∂Q) = ∫ ω, Real.exp (-X t ω) ∂Q :=
    integral_congr_ae <| hSQ.mono fun ω hw => by simp only [X', indicator_of_mem hw]
  have hRates :
      (∫ t in Ioc 0 T, ∫ ω, Real.exp (-X' t ω) * (v t ω / 2 - b t ω) ∂Q) =
      ∫ t in Ioc 0 T, ∫ ω, Real.exp (-X t ω) * (v t ω / 2 - b t ω) ∂Q := by
    apply integral_congr_ae
    exact ae_of_all _ fun t => integral_congr_ae <| hSQ.mono fun ω hw =>
      by simp only [X', indicator_of_mem hw]
  simpa only [hEnd, hRates] using hIt

end SBM

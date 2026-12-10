import SBM.FrozenInitialConditioning
import SBM.CriticalGapEntropyTest

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ}

set_option maxHeartbeats 1800000 in
/-- Restrict a tested continuous scalar process to an initial event and
multiply by a bounded initial weight. The expected entropy then uses the
linear scaling of the drift and the quadratic scaling of the bracket. -/
theorem expected_critical_entropy_of_initial_event
    {T ν H K₀ D : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) (hK : 0 ≤ K₀)
    {S : Set Ω} (hS : P S ≠ 0) (hSm : ∀ t, MeasurableSet[F t] S)
    (hStart : ∀ t, F 0 ≤ F t)
    (c : Ω → ℝ) (hc : ∀ t, StronglyMeasurable[F t] c) (hcB : ∀ ω, |c ω| ≤ D)
    (X M A E b v : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hE : Adapted F E) (hM : Martingale M F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hAc : ∀ ω, Continuous (fun t => A t ω)) (hEc : ∀ ω, Continuous (fun t => E t ω))
    (hM₀ : ∀ ω, M 0 ω = 0)
    (hInit : ∀ᵐ ω ∂P[|S], |c ω * X 0 ω| ≤ K₀ ∧ (|c ω| + c ω ^ 2) * E 0 ω ≤ K₀)
    (hbm : Measurable (uncurry b)) (hvm : Measurable (uncurry v))
    (hbi : Integrable (fun w : Ω × ℝ => b w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hvi : Integrable (fun w : Ω × ℝ => v w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hCap : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E r ω ∧ v r ω ∈ Icc 0 (E r ω))
    (hPath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω + (∫ s in Ioc 0 t, b s ω) ∧ A t ω = ∫ s in Ioc 0 t, v s ω) :
    (∫ ω, criticalEntropyTest ν H (c ω * X T ω) ∂P[|S]) =
      (∫ ω, criticalEntropyTest ν H (c ω * X 0 ω) ∂P[|S]) +
        ∫ t in Ioc 0 T, ∫ ω, criticalEntropySlope ν H (c ω * X t ω) * (c ω * b t ω) +
          criticalEntropyCurvature ν H (c ω * X t ω) * (c ω ^ 2 * v t ω) / 2 ∂P[|S] := by
  let Q := P[|S]
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hS
  let G := {ω | |c ω * X 0 ω| ≤ K₀ ∧ (|c ω| + c ω ^ 2) * E 0 ω ≤ K₀}
  have hSQ : ∀ᵐ ω ∂Q, ω ∈ G := hInit
  have hGm (t : ℝ) : MeasurableSet[F t] G := by
    have hx := (hX 0).measurable.mono (hStart t) le_rfl
    have he := (hE 0).measurable.mono (hStart t) le_rfl
    letI : MeasurableSpace Ω := F t
    exact (measurableSet_le (((hc t).measurable.mul hx).abs) measurable_const).inter
      (measurableSet_le ((((hc t).measurable.abs.add ((hc t).measurable.pow_const 2)).mul he))
        measurable_const)
  let X' (t : ℝ) (ω : Ω) := G.indicator (fun ω => c ω * X t ω) ω
  let E' (t : ℝ) (ω : Ω) := G.indicator (fun ω => (|c ω| + c ω ^ 2) * E t ω) ω
  let M' (t : ℝ) (ω : Ω) := c ω * M t ω
  let A' (t : ℝ) (ω : Ω) := c ω ^ 2 * A t ω
  let b' (t : ℝ) (ω : Ω) := c ω * b t ω
  let v' (t : ℝ) (ω : Ω) := c ω ^ 2 * v t ω
  have hX' : Adapted F X' := fun t => ((hc t).mul (hX t)).indicator (hGm t)
  have hE' : Adapted F E' := by
    intro t
    letI : MeasurableSpace Ω := F t
    exact ((((hc t).measurable.abs.add ((hc t).measurable.pow_const 2)).stronglyMeasurable).mul
      (hE t)).indicator (hGm t)
  have hM' : Martingale M' F Q :=
    martingale_mul_initial_weight (martingale_cond_initial_event hS hSm hM) hc
      (fun ω => (Real.norm_eq_abs _).trans_le (hcB ω))
  have hA' : Martingale (fun t ω => M' t ω ^ 2 - A' t ω) F Q := by
    convert martingale_mul_initial_weight (martingale_cond_initial_event hS hSm hA)
      (c := fun ω => c ω ^ 2) (D := D ^ 2) (fun t => by
        letI : MeasurableSpace Ω := F t
        exact ((hc t).measurable.pow_const 2).stronglyMeasurable) ?_ using 1
    · funext t ω
      simp only [M', A']
      ring
    · intro ω
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (c ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcB ω) _
  have hX'c (ω : Ω) : Continuous (fun t => X' t ω) := by
    by_cases hω : ω ∈ G <;> simp [X', hω, continuous_const.mul (hXc ω), continuous_const]
  have hE'c (ω : Ω) : Continuous (fun t => E' t ω) := by
    by_cases hω : ω ∈ G <;> simp [E', hω, continuous_const.mul (hEc ω), continuous_const]
  have hInit' (ω : Ω) : M' 0 ω = 0 ∧ |X' 0 ω| ≤ K₀ ∧ E' 0 ω ≤ K₀ := by
    refine ⟨by simp [M', hM₀ ω], ?_⟩
    by_cases hω : ω ∈ G
    · simpa only [X', E', indicator_of_mem hω] using hω
    · simp [X', E', hω, hK]
  have hcm := (hc 0).measurable.mono (F.le 0) le_rfl
  have hbi' : Integrable (fun w : Ω × ℝ => b' w.2 w.1) (Q.prod (volume.restrict (Ioc 0 T))) :=
    (integrable_cond_initial_event_prod _ hS hbi).bdd_mul'
      (hcm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (hcB w.1))
  have hvi' : Integrable (fun w : Ω × ℝ => v' w.2 w.1) (Q.prod (volume.restrict (Ioc 0 T))) :=
    (integrable_cond_initial_event_prod _ hS hvi).bdd_mul'
      ((hcm.pow_const 2).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (c w.1)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcB w.1) _)
  have hCap' : ∀ᵐ ω ∂Q, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b' r ω| ≤ E' r ω ∧ v' r ω ∈ Icc 0 (E' r ω) := by
    filter_upwards [hSQ, cond_absolutelyContinuous.ae_le hCap] with ω hω he
    filter_upwards [he] with r hr
    have hE₀ : 0 ≤ E r ω := hr.2.1.trans hr.2.2
    simp only [E', indicator_of_mem hω, b', v', abs_mul]
    refine ⟨(mul_le_mul_of_nonneg_left hr.1 (abs_nonneg _)).trans ?_,
      mul_nonneg (sq_nonneg _) hr.2.1, (mul_le_mul_of_nonneg_left hr.2.2 (sq_nonneg _)).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hE₀
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hE₀
  have hPath' : ∀ᵐ ω ∂Q, ∀ t ∈ Icc 0 T,
      X' t ω = X' 0 ω + M' t ω + (∫ s in Ioc 0 t, b' s ω) ∧ A' t ω = ∫ s in Ioc 0 t, v' s ω := by
    filter_upwards [hSQ, cond_absolutelyContinuous.ae_le hPath] with ω hω he
    intro t ht
    simp only [X', indicator_of_mem hω, M', b', A', v', integral_const_mul, (he t ht).1, (he t ht).2, mul_add,
      and_self]
  have hIt := expected_criticalEntropyTest_ito (P := Q) (F := F) (H := H) hT hν hK
    X' M' A' E' b' v' hX' hE' hM' hA' hX'c
    (fun ω => continuous_const.mul (hMc ω)) (fun ω => continuous_const.mul (hAc ω)) hE'c hInit'
    ((hcm.comp measurable_snd).mul hbm) ((hcm.pow_const 2).comp measurable_snd |>.mul hvm)
    hbi' hvi' hCap' hPath'
  have hEnd (t : ℝ) : (∫ ω, criticalEntropyTest ν H (X' t ω) ∂Q) =
      ∫ ω, criticalEntropyTest ν H (c ω * X t ω) ∂Q :=
    integral_congr_ae <| hSQ.mono fun ω hw => by simp only [X', indicator_of_mem hw]
  have hRates :
      (∫ t in Ioc 0 T, ∫ ω, criticalEntropySlope ν H (X' t ω) * b' t ω +
        criticalEntropyCurvature ν H (X' t ω) * v' t ω / 2 ∂Q) =
      ∫ t in Ioc 0 T, ∫ ω, criticalEntropySlope ν H (c ω * X t ω) * (c ω * b t ω) +
        criticalEntropyCurvature ν H (c ω * X t ω) * (c ω ^ 2 * v t ω) / 2 ∂Q := by
    apply integral_congr_ae
    exact ae_of_all _ fun t => integral_congr_ae <| hSQ.mono fun ω hw =>
      by simp only [X', indicator_of_mem hw, b', v']
  simpa only [hEnd, hRates] using hIt

end SBM

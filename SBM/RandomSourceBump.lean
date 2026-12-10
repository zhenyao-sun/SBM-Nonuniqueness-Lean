import SBM.WhiteNoiseSpatialWeight
import SBM.SelectionBrownianSource

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem StochasticBasis.predictable_sourceInterval (F : StochasticBasis Ω P)
    {s t : ℝ} (hs : 0 ≤ s) :
    MeasurableSet[F.predictable] (univ ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))) := by
  have he : (univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ)) =
      futureEvent (univ : Set Ω) s ∩ timeCut Ω t := by
    ext z
    simp only [futureEvent, timeCut, mem_prod, mem_univ, true_and, and_true, mem_Ioc, mem_Ioi,
      mem_inter_iff]
    exact ⟨fun h => ⟨h.1, hs.trans_lt h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [he]
  exact (F.predictable_futureEvent univ s hs MeasurableSet.univ).inter
    (F.predictable_timeCut t)

omit [IsProbabilityMeasure P] in
private theorem StochasticBasis.predictable_center_on_sourceInterval (F : StochasticBasis Ω P)
    {s t : ℝ} (hs : 0 ≤ s) {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => if z.2.1 ∈ Ioc s t then X z.1 else 0) := by
  classical
  intro A hA
  let S : Set (Ω × SpaceTime) := univ ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))
  have hS : MeasurableSet[F.predictable] S := F.predictable_sourceInterval hs
  have he : {z : Ω × SpaceTime | (if z.2.1 ∈ Ioc s t then X z.1 else 0) ∈ A} =
      (futureEvent (X ⁻¹' A) s ∩ timeCut Ω t) ∪ (if 0 ∈ A then Sᶜ else ∅) := by
    ext z
    by_cases ht : z.2.1 ∈ Ioc s t
    · have ht' := hs.trans_lt ht.1
      by_cases h₀ : (0 : ℝ) ∈ A
      · simp [futureEvent, timeCut, S, h₀, ht.1, ht.2, ht']
      · simp [futureEvent, timeCut, h₀, ht.1, ht.2, ht']
    · have h' : ¬(s < z.2.1 ∧ z.2.1 ≤ t) := ht
      by_cases h₀ : (0 : ℝ) ∈ A
      all_goals simp [ht, h', futureEvent, timeCut, S, h₀]
      exact fun _ h _ => lt_of_not_ge (fun ht => h' ⟨h, ht⟩)
  rw [show (fun z : Ω × SpaceTime => if z.2.1 ∈ Ioc s t then X z.1 else 0) ⁻¹' A = _ from he]
  apply (MeasurableSet.inter (F.predictable_futureEvent (X ⁻¹' A) s hs (hX hA))
    (F.predictable_timeCut t)).union
  split
  · exact hS.compl
  · exact @MeasurableSet.empty _ F.predictable

omit [IsProbabilityMeasure P] in
private theorem StochasticBasis.predictable_space_on_sourceInterval (F : StochasticBasis Ω P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => if z.2.1 ∈ Ioc s t then z.2.2 else 0) := by
  classical
  intro A hA
  let S : Set (Ω × SpaceTime) := univ ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))
  have hS : MeasurableSet[F.predictable] S := F.predictable_sourceInterval hs
  have he : {z : Ω × SpaceTime | (if z.2.1 ∈ Ioc s t then z.2.2 else 0) ∈ A} =
      ((univ ×ˢ (Ioc 0 t ×ˢ A)) ∩ S) ∪ (if 0 ∈ A then Sᶜ else ∅) := by
    ext z
    by_cases ht : z.2.1 ∈ Ioc s t
    · have ht' := hs.trans_lt ht.1
      by_cases h₀ : (0 : ℝ) ∈ A <;> simp [ht.1, S, h₀, ht.2, ht']
    · have h' : ¬(s < z.2.1 ∧ z.2.1 ≤ t) := ht
      by_cases h₀ : (0 : ℝ) ∈ A <;> simp [h', S, h₀]
  rw [show (fun z : Ω × SpaceTime => if z.2.1 ∈ Ioc s t then z.2.2 else 0) ⁻¹' A = _ from he]
  apply ((F.predictable_timeCut_spatial (hs.trans hst) hA).inter hS).union
  split
  · exact hS.compl
  · exact @MeasurableSet.empty _ F.predictable

/-- A source bump centered at a proposal observed at the interval
start defines a predictable L² Walsh integrand. -/
noncomputable def PredictableL2.ofStartMeasurableBump
    {s t m : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hm : 0 < m)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X)
    {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) : PredictableL2 F := by
  classical
  let v (z : Ω × SpaceTime) := spatialWeightIntegrand (sourceBump m (X z.1) w) s t z.2
  have hS := F.predictable_sourceInterval (t := t) hs
  have hC := F.predictable_center_on_sourceInterval (t := t) hs hX
  have hY := F.predictable_space_on_sourceInterval hs hst
  have hpred : Measurable[F.predictable] v := by
    let S : Set (Ω × SpaceTime) := univ ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))
    let f (z : Ω × SpaceTime) :=
      m ^ (-(1 / 4 : ℝ)) * w (((if z.2.1 ∈ Ioc s t then z.2.2 else 0) -
        (if z.2.1 ∈ Ioc s t then X z.1 else 0)) / Real.sqrt m)
    have hf : Measurable[F.predictable] f :=
      (hw.comp ((hY.sub hC).div_const (Real.sqrt m))).const_mul _
    convert hf.indicator hS using 1
    funext z
    by_cases hz : z.2.1 ∈ Ioc s t
    · have hzS : z ∈ S := ⟨mem_univ _, hz, mem_univ _⟩
      rw [show (v z) = spatialWeightIntegrand (sourceBump m (X z.1) w) s t z.2 from rfl,
        indicator_of_mem hzS, spatialWeightIntegrand, indicator_of_mem hz]
      simp only [f, if_pos hz, sourceBump]
    · have hzS : z ∉ S := fun h => hz h.2.1
      rw [show (v z) = spatialWeightIntegrand (sourceBump m (X z.1) w) s t z.2 from rfl,
        indicator_of_notMem hzS, spatialWeightIntegrand, indicator_of_notMem hz]
  refine ⟨v, hpred, ?_⟩
  have hv := hpred.mono F.predictable_le le_rfl
  apply (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
  change Integrable (fun z : Ω × SpaceTime => v z ^ 2) (P.prod intensity)
  apply (integrable_prod_iff (hv.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro ω
    let b := sourceBump m (X ω) w
    have hb : Measurable b := by
      unfold b sourceBump
      exact (hw.comp (by fun_prop)).const_mul _
    have hbu : (∫ y, b y ^ 2) = 1 :=
      (SelectionBrownianSource.integral_sourceBump_sq hm (X ω) w).trans hunit
    have hL : MemLp b 2 volume := by
      apply (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr
      by_contra h
      rw [integral_undef h] at hbu
      exact zero_ne_one hbu
    exact integrable_sq_spatialWeightIntegrand hL s t
  · apply (integrable_const (t - s)).congr
    apply ae_of_all
    intro ω
    change t - s = ∫ p, ‖spatialWeightIntegrand (sourceBump m (X ω) w) s t p ^ 2‖ ∂intensity
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [integral_sq_spatialWeightIntegrand hs hst,
      SelectionBrownianSource.integral_sourceBump_sq hm (X ω) w, hunit, mul_one]

end SBM

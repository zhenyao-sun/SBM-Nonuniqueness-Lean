import SBM.WalshPredictableL2ElementaryApproximation
import SBM.WalshFiniteChronologicalRefinement

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : StochasticBasis Ω P} {W : WhiteNoise F}

private def trimRectangleStop (T : ℝ) (r : Rectangle) : Rectangle :=
  { r with
    stop := max r.start (min r.stop T)
    start_le_stop := le_max_left _ _ }

private theorem trimRectangleStop_region (T : ℝ) (r : Rectangle) :
    (trimRectangleStop T r).region = r.region ∩ (Ioc 0 T ×ˢ (univ : Set ℝ)) := by
  ext z
  change (r.start < z.1 ∧ z.1 ≤ max r.start (min r.stop T)) ∧ z.2 ∈ r.spatial ↔ _
  simp only [Rectangle.region, mem_inter_iff, mem_prod, mem_Ioc, mem_univ, and_true]
  constructor
  · rintro ⟨⟨hstart, hstop⟩, hspace⟩
    have h := (le_max_iff.mp hstop).resolve_left (not_le_of_gt hstart)
    exact ⟨⟨⟨hstart, h.trans (min_le_left _ _)⟩, hspace⟩,
      r.nonneg_start.trans_lt hstart, h.trans (min_le_right _ _)⟩
  · rintro ⟨⟨⟨hs, ht⟩, hp⟩, _, hT⟩
    exact ⟨⟨hs, (le_min ht hT).trans (le_max_right _ _)⟩, hp⟩

omit [MeasurableSpace Ω] in
private theorem elementarySum_trim_window {ι : Type} [Fintype ι]
    (R : ι → Rectangle) (A : ι → Set Ω) (a : ι → ℝ)
    (T : ℝ) (B : Set ℝ) (b : ℝ) (hb : 0 ≤ b) (ω : Ω) (z : SpaceTime) :
    B.indicator (fun _ ↦ walshAmplitudeClip b
      (∑ i, a i * ((A i) ×ˢ (trimRectangleStop T (R i)).region).indicator
        (fun _ ↦ (1 : ℝ)) (ω, z))) z.2 =
      (Ioc (0 : ℝ) T ×ˢ B).indicator (fun _ ↦ walshAmplitudeClip b
        (∑ i, a i * ((A i) ×ˢ (R i).region).indicator (fun _ ↦ (1 : ℝ)) (ω, z))) z := by
  classical
  by_cases hz : z.2 ∈ B
  · by_cases ht : z.1 ∈ Ioc (0 : ℝ) T
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Ioc 0 T ×ˢ B from ⟨ht, hz⟩)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [trimRectangleStop_region, Set.indicator, ht]
    · rw [indicator_of_mem hz, indicator_of_notMem (show z ∉ Ioc 0 T ×ˢ B from fun h ↦ ht h.1)]
      have he : (∑ i, a i * ((A i) ×ˢ (trimRectangleStop T (R i)).region).indicator
          (fun _ ↦ (1 : ℝ)) (ω, z)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [trimRectangleStop_region, Set.indicator, ht]
      rw [he, walshAmplitudeClip_zero hb]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Ioc 0 T ×ˢ B from fun h ↦ hz h.2)]

/-- Bounded predictable functions supported in a finite window are mixed-norm
limits of actual chronological disjoint simple slabs. -/
theorem WhiteNoise.exists_chronological_mixed_approximation_bounded_window
    (W : WhiteNoise F) (g : PredictableL2 F) {T : ℝ} (hT : 0 ≤ T)
    {B : Set ℝ} (hB : MeasurableSet B) (hBf : volume B < ∞)
    (hzero : ∀ ω z, z ∉ Ioc (0 : ℝ) T ×ˢ B → g.val (ω, z) = 0)
    {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ᵐ z ∂noiseProductMeasure P, |g.val z| ≤ b) :
    ∃ U : ℕ → TwelfthChronologicalApproximation F,
      Tendsto (fun n ↦ walshMixedEnergy12 P ((U n).toPredictableL2.val - g.val)) atTop (𝓝 0) := by
  classical
  let K := Ioc (0 : ℝ) T ×ˢ B
  have hK : MeasurableSet K := measurableSet_Ioc.prod hB
  have hKf : intensity K ≠ ∞ :=
    (Rectangle.intensity_region_lt_top ⟨0, T, le_rfl, hT, B, hB, hBf⟩).ne
  obtain ⟨l, hl⟩ := W.exists_elementary_input_tendsto_two g
  let f (n : ℕ) (z : Ω × SpaceTime) : ℝ :=
    ∑ i ∈ (l n).support, l n i * (i.event ×ˢ i.rectangle.region).indicator (fun _ ↦ 1) z
  have hfm (n : ℕ) : Measurable (f n) := Finset.measurable_sum _ fun i _ ↦
    (measurable_const.indicator ((F.filtration.le _ _ i.event_past).prod
      i.rectangle.measurableSet_region)).const_mul (l n i)
  have hgm := g.predictable.mono F.predictable_le le_rfl
  have hclip := tendsto_eLpNorm_twelve_clip_of_tendsto_two hb hfm hgm hbound hl
  have hU (n : ℕ) : ∃ u : TwelfthChronologicalApproximation F, ∀ ω z,
      u.toPredictableL2.val (ω, z) = K.indicator (fun _ ↦ walshAmplitudeClip b (f n (ω, z))) z := by
    obtain ⟨u, hu⟩ := exists_twelfthChronologicalApproximation_of_elementary_clip
      (fun i : ↥(l n).support ↦ trimRectangleStop T i.val.rectangle)
      (fun i ↦ i.val.event) (fun i ↦ i.val.event_past) (fun i ↦ l n i)
      B hB hBf hb
    refine ⟨u, fun ω z ↦ (hu ω z).trans ?_⟩
    rw [elementarySum_trim_window (fun i : ↥(l n).support ↦ i.val.rectangle)
      (fun i ↦ i.val.event) (fun i ↦ l n i) T B b hb ω z]
    unfold f
    have he := (l n).support.sum_coe_sort (fun i ↦ l n i *
      (i.event ×ˢ i.rectangle.region).indicator (fun _ ↦ (1 : ℝ)) (ω, z))
    exact congrArg (fun real ↦ K.indicator (fun _ ↦ walshAmplitudeClip b real) z) he
  choose U hU using hU
  refine ⟨U, ?_⟩
  have hle (n : ℕ) : eLpNorm ((U n).toPredictableL2.val - g.val) 12 (noiseProductMeasure P) ≤
      eLpNorm ((fun x ↦ walshAmplitudeClip b (f n x)) - g.val) 12 (noiseProductMeasure P) := by
    apply eLpNorm_mono
    rintro ⟨ω, z⟩
    change ‖(U n).toPredictableL2.val (ω, z) - g.val (ω, z)‖ ≤ _
    rw [hU]
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      exact le_rfl
    · rw [indicator_of_notMem hz, hzero ω z hz, sub_zero, norm_zero]
      exact norm_nonneg _
  have hprod : Tendsto (fun n ↦ eLpNorm ((U n).toPredictableL2.val - g.val) 12 (noiseProductMeasure P))
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hclip (fun _ ↦ zero_le _) hle
  have hupper := ENNReal.Tendsto.mul_const (b := intensity K ^ (5 / 6 : ℝ))
    (ENNReal.Tendsto.pow (n := 2) hprod)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKf))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ zero_le _) ?_
  intro n
  exact walshMixedEnergy12_le_product_on_window
    (((U n).toPredictableL2.predictable.mono F.predictable_le le_rfl).sub hgm)
    hK (fun ω z hz ↦ by simp only [hU, indicator_of_notMem hz, hzero ω z hz, sub_zero])

/-- The full Walsh twelfth-moment bound for finite-window bounded predictable
integrands. No input approximation hypothesis remains. -/
theorem WhiteNoise.walshIntegral_memLp_twelve_bounded_window
    (W : WhiteNoise F) (g : PredictableL2 F) {T : ℝ} (hT : 0 ≤ T)
    {B : Set ℝ} (hB : MeasurableSet B) (hBf : volume B < ∞)
    (hzero : ∀ ω z, z ∉ Ioc (0 : ℝ) T ×ˢ B → g.val (ω, z) = 0)
    {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ᵐ z ∂noiseProductMeasure P, |g.val z| ≤ b) :
    MemLp (W.walshIntegral.integral g : Ω → ℝ) 12 P ∧
      eLpNorm (W.walshIntegral.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val := by
  let K := Ioc (0 : ℝ) T ×ˢ B
  have hK : MeasurableSet K := measurableSet_Ioc.prod hB
  have hKf : intensity K ≠ ∞ :=
    (Rectangle.intensity_region_lt_top ⟨0, T, le_rfl, hT, B, hB, hBf⟩).ne
  have hgm := g.predictable.mono F.predictable_le le_rfl
  have hdom : MemLp ((univ ×ˢ K).indicator (fun _ : Ω × SpaceTime ↦ b)) 12 (noiseProductMeasure P) :=
    memLp_indicator_const _ (MeasurableSet.univ.prod hK) _ (Or.inr (by
      rw [noiseProductMeasure, Measure.prod_prod, measure_univ, one_mul]
      exact hKf))
  have hLp : MemLp g.val 12 (noiseProductMeasure P) := by
    apply hdom.mono hgm.aestronglyMeasurable
    filter_upwards [hbound] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hzK : z.2 ∈ K
    · rw [indicator_of_mem (show z ∈ univ ×ˢ K from ⟨mem_univ _, hzK⟩), abs_of_nonneg hb]
      exact hz
    · rw [hzero z.1 z.2 hzK, abs_zero]
      exact abs_nonneg _
  have hfin : walshMixedEnergy12 P g.val ≠ ∞ :=
    ((walshMixedEnergy12_le_product_on_window hgm hK hzero).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top hLp.eLpNorm_lt_top)
        (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKf)))).ne
  obtain ⟨U, hU⟩ := W.exists_chronological_mixed_approximation_bounded_window g hT hB hBf hzero hb hbound
  exact W.walshIntegral.memLp_twelve_of_chronological_approximation g U hfin hU

end SBM

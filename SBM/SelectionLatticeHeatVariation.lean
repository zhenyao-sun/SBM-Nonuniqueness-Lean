import SBM.SelectionLatticeMildKernel

open Filter MeasureTheory Set
open scoped Topology

namespace SBM.SelectionLatticeMildKernel

open SBM.SelectionLatticeHeatEnergy SBM.SelectionLatticeHeatConvergence

/-- At its center the Fourier cell row is the positive mass-one Poisson row. -/
private theorem realCellRow_zero_eq_spatialRow {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (y : ℝ) :
    realCellRow h t 0 y = spatialRow h t 0 y := by
  have h := dampedRow_zero_eq_latticeConvolutionKernel hh (t + 1) 0 (1, y)
  have hc : (0 : ℝ) < 1 ∧ 1 < t + 1 := ⟨by norm_num, by linarith⟩
  simpa only [dampedRow, latticeConvolutionKernel, Prod.fst, Prod.snd, if_pos hc, Int.cast_zero,
    mul_zero, zero_mul, neg_zero, Real.exp_zero, one_mul, add_sub_cancel_right] using h.symm

set_option maxHeartbeats 800000 in
/-- At fixed positive lag, the lattice heat density converges to the
Gaussian density in total variation. -/
theorem tendsto_realCellRow_abs_error {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h => ∫ y, |realCellRow h t 0 y - heatKernel t (0 - y)|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let k (y : ℝ) := heatKernel t (0 - y)
  let row (h y : ℝ) := realCellRow h t 0 y
  let overlap (h y : ℝ) := min (row h y) (k y)
  have hk : Integrable k := integrable_heatKernel_sub ht 0
  have hk1 : (∫ y, k y) = 1 := integral_heatKernel_sub ht 0
  have hk₀ (y : ℝ) : 0 ≤ k y := heatKernel_nonneg _ _
  have hrow (h : ℝ) (hh : 0 < h) : Integrable (row h) ∧ (∫ y, row h y) = 1 := by
    simpa only [row, realCellRow_zero_eq_spatialRow hh ht] using spatialRow_mass hh t 0
  have hrow₀ (h : ℝ) (hh : 0 < h) (y : ℝ) : 0 ≤ row h y := by
    simpa only [row, realCellRow_zero_eq_spatialRow hh ht] using spatialRow_nonneg hh t 0 y
  have hOverlap (h : ℝ) (hh : 0 < h) : Integrable (overlap h) := by
    have hrm : Measurable (row h) := by
      have hPair : Measurable (fun y : ℝ => (t, y)) := measurable_const.prodMk measurable_id
      simpa only [row, Function.comp_def] using (measurable_realCellRow hh 0).comp hPair
    have hkm : Measurable k := ((continuous_heatKernel ht).comp
      (continuous_const.sub continuous_id)).measurable
    refine hk.mono' (hrm.min hkm).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (le_min (hrow₀ h hh y) (hk₀ y))]
      exact min_le_right _ _
  have hMesh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hLim := tendsto_integral_filter_of_dominated_convergence (F := overlap) (f := k) k
    (hMesh.mono fun h hh => (hOverlap h hh).aestronglyMeasurable)
    (hMesh.mono fun h hh => ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (le_min (hrow₀ h hh y) (hk₀ y))]
      exact min_le_right _ _)
    hk (ae_of_all _ fun y => by
      simpa only [row, overlap, k, min_self] using
        (tendsto_realCellRow ht 0 y).min (tendsto_const_nhds (x := k y)))
  have hErr (h : ℝ) (hh : 0 < h) :
      (∫ y, |row h y - k y|) = 2 - 2 * ∫ y, overlap h y := by
    have hPoint (y : ℝ) : |row h y - k y| = row h y + k y - 2 * overlap h y := by
      change _ = row h y + k y - 2 * min (row h y) (k y)
      rcases le_total (row h y) (k y) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        ring
    simp_rw [hPoint]
    have hsum : Integrable (fun y => row h y + k y) := (hrow h hh).1.add hk
    rw [integral_sub hsum ((hOverlap h hh).const_mul 2),
      integral_add (hrow h hh).1 hk, integral_const_mul, (hrow h hh).2, hk1]
    norm_num
  have hTarget := (tendsto_const_nhds (x := (2 : ℝ))).sub (hLim.const_mul (2 : ℝ))
  rw [hk1, mul_one, sub_self] at hTarget
  exact hTarget.congr' (hMesh.mono fun h hh => (hErr h hh).symm)

/-- The spatial integral of the absolute density difference. -/
noncomputable def spatialVariation (h t x : ℝ) : ℝ :=
  ∫ y, |realCellRow h t x y - heatKernel t (x - y)|

theorem spatialVariation_nonneg (h t x : ℝ) : 0 ≤ spatialVariation h t x :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem spatialVariation_eq_center_zero (h t x : ℝ) :
    spatialVariation h t x = spatialVariation h t 0 := by
  let f (y : ℝ) := |realCellRow h t 0 y - heatKernel t (0 - y)|
  have hf (y : ℝ) : |realCellRow h t x y - heatKernel t (x - y)| = f (y - x) := by
    simp [f, realCellRow, cellRow]
  simp_rw [spatialVariation, hf]
  exact integral_sub_right_eq_self (μ := volume) f x

private theorem integrable_realCellRow {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (x : ℝ) :
    Integrable (realCellRow h t x) ∧ (∫ y, realCellRow h t x y) = 1 := by
  have heq : realCellRow h t 0 = spatialRow h t 0 :=
    funext (realCellRow_zero_eq_spatialRow hh ht)
  have hshift : realCellRow h t x = fun y => realCellRow h t 0 (y - x) := by
    funext y
    simp [realCellRow, cellRow]
  have hrow : Integrable (realCellRow h t 0) ∧ (∫ y, realCellRow h t 0 y) = 1 := by
    rw [heq]
    exact spatialRow_mass hh t 0
  rw [hshift]
  exact ⟨hrow.1.comp_sub_right x,
    (integral_sub_right_eq_self (μ := volume) (realCellRow h t 0) x).trans hrow.2⟩

private theorem measurable_heatKernel_lag (x : ℝ) :
    Measurable (fun y : ℝ × ℝ => heatKernel y.1 (x - y.2)) := by
  unfold heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

private theorem measurable_spatialVariation {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Measurable (fun t => spatialVariation h t x) :=
  (((measurable_realCellRow hh x).sub (measurable_heatKernel_lag x)).abs.stronglyMeasurable.integral_prod_right').measurable

private theorem spatialVariation_le_two {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (x : ℝ) :
    spatialVariation h t x ≤ 2 := by
  rw [spatialVariation_eq_center_zero]
  have hrow := integrable_realCellRow hh ht 0
  have hk := integrable_heatKernel_sub ht 0
  calc
    _ ≤ ∫ y, realCellRow h t 0 y + heatKernel t (0 - y) := by
      refine integral_mono (hrow.1.sub hk).abs (hrow.1.add hk) fun y => ?_
      have h₀ := spatialRow_nonneg hh t 0 y
      rw [← realCellRow_zero_eq_spatialRow hh ht] at h₀
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg h₀, abs_of_nonneg (heatKernel_nonneg _ _)])
    _ = 2 := by rw [integral_add hrow.1 hk, hrow.2, integral_heatKernel_sub ht]; norm_num

theorem integrableOn_spatialVariation {h : ℝ} (hh : 0 < h) (T x : ℝ) :
    IntegrableOn (fun t => spatialVariation h t x) (Ioc 0 T) := by
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) := ⟨by simp [Real.volume_Ioc]⟩
  refine (integrable_const (2 : ℝ)).mono' (measurable_spatialVariation hh x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (spatialVariation_nonneg h t x)]
  exact spatialVariation_le_two hh ht.1 x

/-- The time integral of the total variation error vanishes on every
finite horizon. This includes the short-lag strip. -/
theorem tendsto_realCellRow_integrated_abs_error (T x : ℝ) :
    Tendsto (fun h => ∫ t in Ioc 0 T, spatialVariation h t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [spatialVariation_eq_center_zero _ _ x]
  have hMesh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) := ⟨by simp [Real.volume_Ioc]⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ).restrict (Ioc 0 T))
    (F := fun h t => spatialVariation h t 0) (f := fun _ => 0) (fun _ : ℝ => (2 : ℝ))
    (hMesh.mono fun _ hh => (measurable_spatialVariation hh 0).aestronglyMeasurable)
    (hMesh.mono fun h hh => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      rw [Real.norm_of_nonneg (spatialVariation_nonneg h t 0)]
      exact spatialVariation_le_two hh ht.1 0)
    (integrable_const 2)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => tendsto_realCellRow_abs_error ht.1)
  simpa only [integral_zero] using hlim

/-- Exact positive-time intensity integral of the absolute convolution
error, in terms of the spatial errors at the corresponding lags. -/
theorem latticeConvolutionKernel_variation {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (x : ℝ) :
    Integrable (fun z => |latticeConvolutionKernel h t x z - convolutionKernel t x z|)
      intensity ∧
      (∫ z, |latticeConvolutionKernel h t x z - convolutionKernel t x z| ∂intensity) =
        ∫ s in Ioc 0 t, spatialVariation h s 0 := by
  let A : Set SpaceTime := Ioo 0 t ×ˢ univ
  let f := fun z : SpaceTime =>
    |realCellRow h (t - z.1) x z.2 - heatKernel (t - z.1) (x - z.2)|
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hμ : intensity.restrict A =
      (volume.restrict (Ioo 0 t)).prod (volume : Measure ℝ) := by
    rw [intensity, Measure.restrict_restrict_of_subset
      (show A ⊆ Ioi (0 : ℝ) ×ˢ univ from fun z hz => ⟨hz.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have heq (z : SpaceTime) :
      |latticeConvolutionKernel h t x z - convolutionKernel t x z| = A.indicator f z := by
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · have hzA : z ∈ A := ⟨hz, mem_univ _⟩
      rw [latticeConvolutionKernel, if_pos hz, convolutionKernel, if_pos hz, indicator_of_mem hzA]
    · have hzA : z ∉ A := fun ha => hz ha.1
      rw [latticeConvolutionKernel, if_neg hz, convolutionKernel, if_neg hz, indicator_of_notMem hzA,
        sub_self, abs_zero]
  have hm : Measurable f := by
    have hLag : Measurable (fun z : SpaceTime => (t - z.1, z.2)) :=
      (measurable_const.sub measurable_fst).prodMk measurable_snd
    simpa only [f, Function.comp_apply] using
      (((measurable_realCellRow hh x).sub (measurable_heatKernel_lag x)).abs).comp hLag
  have hLag := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (integrableOn_spatialVariation hh t x)
  have hLag' : IntegrableOn (fun s => spatialVariation h (t - s) x) (Ioo 0 t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    simpa only [sub_zero, sub_self] using (hLag.comp_sub_left t).symm
  have hprod : Integrable f ((volume.restrict (Ioo 0 t)).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact ((integrable_realCellRow hh (sub_pos.mpr hs.2) x).1.sub
        (integrable_heatKernel_sub (sub_pos.mpr hs.2) x)).abs
    · have hf (z : SpaceTime) : ‖f z‖ = f z := Real.norm_of_nonneg (abs_nonneg _)
      simp_rw [hf]
      exact hLag'
  simp_rw [heq]
  rw [integrable_indicator_iff hA, integral_indicator hA]
  change Integrable f (intensity.restrict A) ∧ _
  rw [hμ]
  refine ⟨hprod, ?_⟩
  rw [integral_prod f hprod]
  change (∫ s in Ioo 0 t, spatialVariation h (t - s) x) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun s => spatialVariation h s x) t,
    sub_self, sub_zero, intervalIntegral.integral_of_le ht]
  simp_rw [spatialVariation_eq_center_zero h _ x]

/-- A common vanishing (L^1) row error controls the Duhamel term
at all observations on the bounded horizon. -/
theorem latticeConvolutionKernel_uniform_variation {T : ℝ} :
    ∃ ε : ℝ → ℝ, (∀ h, 0 ≤ ε h) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ h > 0, ∀ t ∈ Icc 0 T, ∀ x,
        Integrable (fun z => |latticeConvolutionKernel h t x z - convolutionKernel t x z|) intensity ∧
          (∫ z, |latticeConvolutionKernel h t x z - convolutionKernel t x z| ∂intensity) ≤ ε h := by
  refine ⟨fun h => ∫ s in Ioc 0 T, spatialVariation h s 0,
    fun h => integral_nonneg (fun s => spatialVariation_nonneg h s 0),
    tendsto_realCellRow_integrated_abs_error T 0, ?_⟩
  intro h hh t ht x
  obtain ⟨hi, he⟩ := latticeConvolutionKernel_variation hh ht.1 x
  refine ⟨hi, he.trans_le ?_⟩
  exact setIntegral_mono_set (integrableOn_spatialVariation hh T 0)
    (ae_of_all _ fun s => spatialVariation_nonneg h s 0)
    (Eventually.of_forall fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩)

end SBM.SelectionLatticeMildKernel

import SBM.SelectionLatticeMildKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace SBM.SelectionLatticeDuhamel

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SBM.SelectionLatticeMildKernel SBM.SelectionLatticeWalshCells
open SBM.SelectionLatticeHeatSemigroup SBM.SelectionLatticeHeatEnergy

/-- The centered nearest-neighbor generator on the infinite lattice. -/
noncomputable def neighborDrift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (v : ℤ → E) (i : ℤ) : E :=
  (2 * h ^ 2)⁻¹ • (v (i + 1) + v (i - 1) - (2 : ℝ) • v i)

theorem neighborDrift_real (h : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    neighborDrift h v i = (v (i + 1) + v (i - 1) - 2 * v i) / (2 * h ^ 2) := by
  rw [neighborDrift, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

theorem integral_neighborDrift {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : ℝ) (V : ℤ → X → E) (i : ℤ)
    (hV : ∀ k, Integrable (V k) μ) :
    (∫ r, neighborDrift h (fun k => V k r) i ∂μ) =
      neighborDrift h (fun k => ∫ r, V k r ∂μ) i := by
  unfold neighborDrift
  have hsum := (hV (i + 1)).add (hV (i - 1))
  have hsmul := (hV i).smul (2 : ℝ)
  rw [integral_smul]
  congr 1
  calc
    _ = (∫ r, V (i + 1) r + V (i - 1) r ∂μ) - ∫ r, (2 : ℝ) • V i r ∂μ :=
      integral_sub hsum hsmul
    _ = _ := by rw [integral_add (hV _) (hV _), integral_smul]

/-- The zero-lag spatial row is the local cell density. -/
theorem spatialRow_zero (h : ℝ) (i : ℤ) (y : ℝ) :
    spatialRow h 0 i y = if cellIndex h y = i then h⁻¹ else 0 := by
  unfold spatialRow
  have H := row_zero_lag h (cellIndex h y - i)
  rw [row_eq_poissonRow le_rfl] at H
  have he := congrArg Complex.re H
  by_cases hy : cellIndex h y = i
  · simp [hy] at he
    simp [hy, he, one_div]
  · simp [sub_ne_zero.mpr hy] at he
    simp [hy, he]

private noncomputable def fullSpatialRow (h t : ℝ) (i : ℤ) (y : ℝ) : ℝ :=
  (row h t (cellIndex h y - i)).re / h

private theorem fullSpatialRow_eq {h t : ℝ} (ht : 0 ≤ t) (i : ℤ) (y : ℝ) :
    fullSpatialRow h t i y = spatialRow h t i y := by
  rw [fullSpatialRow, spatialRow, row_eq_poissonRow ht, Complex.ofReal_re]

private theorem fullSpatialRow_hasDerivAt (h t : ℝ) (i : ℤ) (y : ℝ) :
    HasDerivAt (fun s => fullSpatialRow h s i y)
      (neighborDrift h (fun j => fullSpatialRow h t j y) i) t := by
  apply ((row_re_hasDerivAt h t (cellIndex h y - i)).div_const h).congr_deriv
  rw [neighborDrift_real]
  simp only [fullSpatialRow, show cellIndex h y - (i + 1) = cellIndex h y - i - 1 by ring,
    show cellIndex h y - (i - 1) = cellIndex h y - i + 1 by ring]
  rw [sub_div, add_div, mul_div_assoc]
  ring

/-- Poisson forward equation integrated from lag zero. -/
theorem spatialRow_duhamel (h : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : ℤ) (y : ℝ) :
    spatialRow h t i y = spatialRow h 0 i y +
      ∫ r in Ioc 0 t, neighborDrift h (fun j => spatialRow h r j y) i := by
  have hc (j : ℤ) : Continuous (fun r => fullSpatialRow h r j y) :=
    continuous_iff_continuousAt.mpr fun r => (fullSpatialRow_hasDerivAt h r j y).continuousAt
  have hd : Continuous (fun r => neighborDrift h (fun j => fullSpatialRow h r j y) i) := by
    simp only [neighborDrift_real]
    exact (((hc _).add (hc _)).sub (continuous_const.mul (hc _))).div_const _
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun r _ => fullSpatialRow_hasDerivAt h r i y) (hd.intervalIntegrable 0 t)
  rw [fullSpatialRow_eq ht, fullSpatialRow_eq le_rfl, intervalIntegral.integral_of_le ht] at H
  have heq : (∫ r in Ioc 0 t, neighborDrift h (fun j => fullSpatialRow h r j y) i) =
      ∫ r in Ioc 0 t, neighborDrift h (fun j => spatialRow h r j y) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [neighborDrift_real, fullSpatialRow_eq hr.1.le]
  rw [heq] at H
  linarith

/-- The contribution at lag zero on the observation cell, cut at terminal time. -/
noncomputable def localRow (h t : ℝ) (i : ℤ) (z : SpaceTime) : ℝ :=
  if 0 < z.1 ∧ z.1 < t then spatialRow h 0 i z.2 else 0

theorem localRow_eq_indicator (h t : ℝ) (i : ℤ) (z : SpaceTime) :
    localRow h t i z =
      if 0 < z.1 ∧ z.1 < t then (if cellIndex h z.2 = i then h⁻¹ else 0) else 0 := by
  rw [localRow, spatialRow_zero]

theorem measurable_localRow {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ) :
    Measurable (localRow h t i) := by
  unfold localRow
  have hm : Measurable (fun z : SpaceTime => ((0 : ℝ), z.2)) := measurable_const.prodMk measurable_snd
  exact Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_const))
    ((measurable_spatialRow hh i).comp hm) measurable_const

/-- The causal Poisson convolution row equals the local row plus the time integral
of its nearest-neighbor drift. The identity holds pointwise before integrating
against either a source or predictable noise. -/
theorem dampedRow_zero_duhamel (h t : ℝ) (i : ℤ) (z : SpaceTime) :
    dampedRow h 0 t i z = localRow h t i z +
      ∫ r in Ioc 0 t, neighborDrift h (fun j => dampedRow h 0 r j z) i := by
  by_cases hz : 0 < z.1 ∧ z.1 < t
  · have hrestrict : (∫ r in Ioc 0 t, neighborDrift h (fun j => dampedRow h 0 r j z) i) =
        ∫ r in Ioo z.1 t, neighborDrift h (fun j => spatialRow h (r - z.1) j z.2) i := by
      let F : ℝ → ℝ := fun r => neighborDrift h (fun j => spatialRow h (r - z.1) j z.2) i
      have hF (r : ℝ) : neighborDrift h (fun j => dampedRow h 0 r j z) i =
          (Ioi z.1).indicator F r := by
        by_cases hr : z.1 < r <;> simp [F, dampedRow, neighborDrift_real, hz.1, hr, mem_Ioi]
      simp_rw [hF]
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have he : Ioi z.1 ∩ Ioc 0 t = Ioc z.1 t := by
        ext r
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun h' => ⟨h'.1, h'.2.2⟩, fun h' => ⟨h'.1, hz.1.trans h'.1, h'.2⟩⟩
      rw [he, integral_Ioc_eq_integral_Ioo]
    rw [hrestrict, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.2.le,
      intervalIntegral.integral_comp_sub_right
        (fun r => neighborDrift h (fun j => spatialRow h r j z.2) i) z.1,
      sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hz.2.le)]
    simpa only [dampedRow, localRow, if_pos hz, neg_zero, zero_mul, Real.exp_zero, one_mul] using
      spatialRow_duhamel h (sub_nonneg.mpr hz.2.le) i z.2
  · simp only [dampedRow, localRow, if_neg hz, zero_add]
    symm
    calc
      _ = ∫ _ in Ioc 0 t, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        have hn : ¬(0 < z.1 ∧ z.1 < r) := fun hp => hz ⟨hp.1, hp.2.trans_le hr.2⟩
        simp [hn, neighborDrift_real]
      _ = _ := integral_zero _ _

private theorem neighborDrift_mul (h : ℝ) (K : ℤ → ℝ) (i : ℤ) (b : ℝ) :
    neighborDrift h K i * b = neighborDrift h (fun j => K j * b) i := by
  simp only [neighborDrift_real]
  ring

/-- Integrate a deterministic row identity against a bounded measurable input.
Only the three rows of the generator stencil are involved. -/
theorem integrate_row_duhamel {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (h t : ℝ) (i : ℤ) (K : ℝ → ℤ → X → ℝ) (d b : X → ℝ)
    (hK : ∀ j, Measurable (fun p : ℝ × X => K p.1 j p.2))
    (hb : Measurable b) {M : ℝ} (hbound : ∀ z, |b z| ≤ M)
    (hn : ∀ r ∈ Icc 0 t, ∀ j z, 0 ≤ K r j z)
    (E : ℤ → X → ℝ) (hE : ∀ j, Integrable (E j) μ) (hEn : ∀ j z, 0 ≤ E j z)
    (hdom : ∀ r ∈ Icc 0 t, ∀ j z, K r j z ≤ E j z)
    (hd : Integrable (fun z => d z * b z) μ)
    (heq : ∀ z, K t i z = d z + ∫ r in Ioc 0 t, neighborDrift h (fun j => K r j z) i) :
    (∫ z, K t i z * b z ∂μ) =
      (∫ z, d z * b z ∂μ) + ∫ r in Ioc 0 t,
        neighborDrift h (fun j => ∫ z, K r j z * b z ∂μ) i := by
  let ν := volume.restrict (Ioc 0 t)
  let C (z : X) := (E (i + 1) z + E (i - 1) z + 2 * E i z) * (M / (2 * h ^ 2))
  let f (p : ℝ × X) := neighborDrift h (fun j => K p.1 j p.2) i * b p.2
  have hC : Integrable C μ := (((hE (i + 1)).add (hE (i - 1))).add
    ((hE i).const_mul 2)).mul_const _
  have hf : Measurable f := by
    unfold f
    simp only [neighborDrift_real]
    exact ((((hK _).add (hK _)).sub ((hK _).const_mul 2)).div_const _).mul
      (hb.comp measurable_snd)
  have hfi : Integrable f (ν.prod μ) := by
    have hc : Integrable (fun p : ℝ × X => (1 : ℝ) * C p.2) (ν.prod μ) :=
      (integrable_const (μ := ν) (1 : ℝ)).mul_prod hC
    apply hc.mono' hf.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    have hr : p.1 ∈ Icc 0 t := ⟨hp.1.le, hp.2⟩
    change |neighborDrift h (fun j => K p.1 j p.2) i * b p.2| ≤ 1 * C p.2
    rw [one_mul, abs_mul, neighborDrift_real, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * h ^ 2)]
    have hpos (j : ℤ) : 0 ≤ K p.1 j p.2 := hn _ hr _ _
    have hab := abs_sub (K p.1 (i + 1) p.2 + K p.1 (i - 1) p.2) (2 * K p.1 i p.2)
    rw [abs_of_nonneg (add_nonneg (hpos _) (hpos _)), abs_of_nonneg (mul_nonneg (by norm_num) (hpos _))] at hab
    calc
      _ ≤ ((E (i + 1) p.2 + E (i - 1) p.2 + 2 * E i p.2) / (2 * h ^ 2)) * M :=
        mul_le_mul
          (div_le_div_of_nonneg_right
            (hab.trans (by
              gcongr
              exacts [hdom _ hr _ _, hdom _ hr _ _, hdom _ hr _ _])) (by positivity))
          (hbound _) (abs_nonneg _) (div_nonneg (by
            have h0 := hEn (i + 1) p.2
            have h1 := hEn (i - 1) p.2
            have h2 := hEn i p.2
            positivity) (by positivity))
      _ = _ := by dsimp [C]; ring
  have hslice (r : ℝ) (hr : r ∈ Icc 0 t) (j : ℤ) :
      Integrable (fun z => K r j z * b z) μ := by
    have hm : Measurable (fun z => K r j z) :=
      (hK j).comp (measurable_const.prodMk measurable_id)
    apply ((hE j).const_mul M).mono' (hm.mul hb).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      change |K r j z * b z| ≤ M * E j z
      rw [abs_mul, abs_of_nonneg (hn r hr j z), mul_comm M]
      exact mul_le_mul (hdom r hr j z) (hbound z) (abs_nonneg _) (hEn j z)
  calc
    _ = ∫ z, d z * b z + ∫ r, f (r, z) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [heq, add_mul, ← integral_mul_const]
    _ = (∫ z, d z * b z ∂μ) + ∫ z, ∫ r, f (r, z) ∂ν ∂μ :=
      integral_add hd hfi.integral_prod_right
    _ = (∫ z, d z * b z ∂μ) + ∫ r, ∫ z, f (r, z) ∂μ ∂ν := by
      rw [← integral_prod_symm _ hfi, integral_prod _ hfi]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hri : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
      simp only [f, neighborDrift_mul]
      exact integral_neighborDrift h (fun j z => K r j z * b z) i (hslice r hri)

private theorem integrable_localRow_mul {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ)
    (b : SpaceTime → ℝ) (hb : Measurable b) {M : ℝ} (hM : ∀ z, |b z| ≤ M) :
    Integrable (fun z => localRow h t i z * b z) intensity := by
  let A := Ioc 0 t ×ˢ cell h i
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ico
  let r : Rectangle :=
    ⟨0, t, le_rfl, ht, cell h i, measurableSet_Ico, by
      rw [volume_cell]; exact ENNReal.ofReal_lt_top⟩
  have ha : Integrable (A.indicator (fun _ => h⁻¹ * M)) intensity :=
    (integrable_indicator_iff hA).2
      (integrableOn_const (show intensity A ≠ ∞ from r.intensity_region_lt_top.ne))
  refine ha.mono' ((measurable_localRow hh t i).mul hb).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  by_cases hz : 0 < z.1 ∧ z.1 < t
  · by_cases hy : z.2 ∈ cell h i
    · have hza : z ∈ A := ⟨⟨hz.1, hz.2.le⟩, hy⟩
      rw [indicator_of_mem hza, localRow_eq_indicator, if_pos hz,
        if_pos ((mem_cell_iff_index hh _ _).mp hy), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hh.le)]
      exact mul_le_mul_of_nonneg_left (hM z) (inv_nonneg.mpr hh.le)
    · have hza : z ∉ A := fun H => hy H.2
      rw [indicator_of_notMem hza, localRow_eq_indicator, if_pos hz,
        if_neg (fun H => hy ((mem_cell_iff_index hh _ _).mpr H)), zero_mul, norm_zero]
  · rw [localRow, if_neg hz, zero_mul, norm_zero]
    apply indicator_nonneg
    exact fun _ _ => mul_nonneg (inv_nonneg.mpr hh.le) ((abs_nonneg _).trans (hM z))

/-- Integrating a bounded source against the Poisson row gives its local
cell source plus the nearest-neighbor drift of its own Duhamel convolution. -/
theorem source_row_duhamel {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ)
    (b : SpaceTime → ℝ) (hb : Measurable b) {M : ℝ} (hbound : ∀ z, |b z| ≤ M) :
    (∫ z, dampedRow h 0 t i z * b z ∂intensity) =
      (∫ z, localRow h t i z * b z ∂intensity) +
      ∫ r in Ioc 0 t, neighborDrift h (fun j => ∫ z, dampedRow h 0 r j z * b z ∂intensity) i := by
  choose E hEi hEn hdom using fun j => dampedRow_envelope (B := t) hh (a := 0) le_rfl j
  exact integrate_row_duhamel h t i (fun r j => dampedRow h 0 r j)
    (localRow h t i) b (fun j => measurable_dampedRow hh 0 j) hb hbound
    (fun r _ j z => dampedRow_nonneg hh 0 r j z) E hEi hEn
    (fun r hr j z => hdom j r hr.2 z) (integrable_localRow_mul hh ht i b hb hbound)
    (dampedRow_zero_duhamel h t i)

/-- The local source term is the integral of its spatial cell average. -/
theorem integral_localRow_mul {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ)
    (b : SpaceTime → ℝ) (hb : Measurable b) {M : ℝ} (hM : ∀ z, |b z| ≤ M) :
    (∫ z, localRow h t i z * b z ∂intensity) =
      ∫ r in Ioc 0 t, h⁻¹ * ∫ y in cell h i, b (r, y) := by
  let A := Ioo 0 t ×ˢ cell h i
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ico
  have he : (fun z => localRow h t i z * b z) = A.indicator (fun z => h⁻¹ * b z) := by
    funext z
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · by_cases hy : z.2 ∈ cell h i
      · rw [indicator_of_mem (show z ∈ A from ⟨hz, hy⟩), localRow_eq_indicator, if_pos hz,
          if_pos ((mem_cell_iff_index hh _ _).mp hy)]
      · rw [indicator_of_notMem (show z ∉ A from fun H => hy H.2), localRow_eq_indicator, if_pos hz,
          if_neg (fun H => hy ((mem_cell_iff_index hh _ _).mpr H)), zero_mul]
    · rw [indicator_of_notMem (show z ∉ A from fun H => hz H.1), localRow, if_neg hz, zero_mul]
  have hμ : intensity.restrict A = (volume.restrict (Ioo 0 t)).prod (volume.restrict (cell h i)) := by
    rw [intensity, Measure.restrict_restrict_of_subset
      (show A ⊆ Ioi (0 : ℝ) ×ˢ univ from fun _ hz => ⟨hz.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hi := integrable_localRow_mul hh ht i b hb hM
  rw [he, integrable_indicator_iff hA] at hi
  rw [he, integral_indicator hA]
  change (∫ z, h⁻¹ * b z ∂intensity.restrict A) = _
  change Integrable (fun z => h⁻¹ * b z) (intensity.restrict A) at hi
  rw [hμ] at hi ⊢
  rw [integral_prod _ hi, ← integral_Ioc_eq_integral_Ioo]
  simp only [integral_const_mul]

theorem localRow_nonneg_le {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ) (z : SpaceTime) :
    0 ≤ localRow h t i z ∧ localRow h t i z ≤ h⁻¹ := by
  rw [localRow_eq_indicator]
  split_ifs <;> simp [inv_nonneg.mpr hh.le]

theorem integrable_localRow_sq {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ) :
    Integrable (fun z => localRow h t i z ^ 2) intensity := by
  have H := integrable_localRow_mul hh ht i (localRow h t i) (measurable_localRow hh t i)
    (fun z => by
      rw [abs_of_nonneg (localRow_nonneg_le hh t i z).1]
      exact (localRow_nonneg_le hh t i z).2)
  simpa only [pow_two] using H

end SBM.SelectionLatticeDuhamel

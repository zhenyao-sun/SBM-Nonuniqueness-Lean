import SBM.SelectionLatticeWalshCells
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SBM.SelectionLatticeMildKernel

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open SBM.SelectionLatticeHeatEnergy SBM.SelectionLatticeHeatSemigroup
open SBM.SelectionLatticeWalshCells SBM.SelectionLatticeHeatConvergence

theorem measurable_index (h : ℝ) (hh : 0 < h) : Measurable (cellIndex h) := by
  refine measurable_to_countable' (f := cellIndex h) ?_
  intro j
  have heq : (cellIndex h) ⁻¹' {j} = cell h j := by
    ext y
    exact (mem_cell_iff_index hh j y).symm
  rw [heq]
  exact measurableSet_Ico

private theorem cellIndex_map {h : ℝ} (hh : 0 < h) :
    volume.map (cellIndex h) = ENNReal.ofReal h • Measure.count := by
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply (measurable_index h hh) (measurableSet_singleton j)]
  have heq : (cellIndex h) ⁻¹' {j} = cell h j := by
    ext y
    exact (mem_cell_iff_index hh j y).symm
  rw [heq, volume_cell]
  simp

/-- The Poisson row on the centered spatial cells, with density relative to Lebesgue measure. -/
noncomputable def spatialRow (h t : ℝ) (i : ℤ) (y : ℝ) : ℝ :=
  poissonRow h t (cellIndex h y - i) / h

theorem spatialRow_nonneg {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ) (y : ℝ) :
    0 ≤ spatialRow h t i y := div_nonneg (poissonRow_nonneg _ _ _) hh.le

theorem spatialRow_le {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ) (y : ℝ) :
    spatialRow h t i y ≤ h⁻¹ := by
  have H := poissonRow_hasSum h t
  exact (div_le_div_of_nonneg_right
    ((H.summable.le_tsum (cellIndex h y - i) (fun j _ => poissonRow_nonneg h t j)).trans_eq
      H.tsum_eq) hh.le).trans_eq (one_div h)

/-- For a summable array, the cell embedding preserves its integral after division by (h). -/
theorem integral_cellArray {h : ℝ} (hh : 0 < h) (f : ℤ → ℝ) (hf : Summable (fun j => ‖f j‖)) :
    Integrable (fun y => f (cellIndex h y) / h) ∧
      (∫ y, f (cellIndex h y) / h) = ∑' j, f j := by
  let g := fun j => f j / h
  have hm : Measurable (cellIndex h) := measurable_index h hh
  have hg : Integrable g Measure.count := by
    rw [integrable_count_iff]
    simpa only [g, norm_div, Real.norm_of_nonneg hh.le] using hf.div_const h
  have hmap : Integrable g (volume.map (cellIndex h)) := by
    rw [cellIndex_map hh]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hmap.comp_measurable hm, ?_⟩
  change (∫ y, g (cellIndex h y)) = _
  rw [← integral_map hm.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    cellIndex_map hh, integral_smul_measure, ENNReal.toReal_ofReal hh.le, integral_countable' hg]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, g, smul_eq_mul, one_mul]
  rw [tsum_div_const]
  field_simp [hh.ne']

theorem spatialRow_mass {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ) :
    Integrable (spatialRow h t i) ∧ (∫ y, spatialRow h t i y) = 1 := by
  have hs := (Equiv.subRight i).hasSum_iff.mpr (poissonRow_hasSum h t)
  change HasSum (fun j => poissonRow h t (j - i)) 1 at hs
  have hn : Summable (fun j => ‖poissonRow h t (j - i)‖) := by
    simpa only [Real.norm_of_nonneg (poissonRow_nonneg _ _ _)] using hs.summable
  obtain ⟨hi, he⟩ := integral_cellArray hh _ hn
  exact ⟨hi, he.trans hs.tsum_eq⟩

private theorem poissonRow_zero_lower (h t : ℝ) :
    Real.exp (-((oneDirectionMean h t : ℝ) * 2)) ≤ poissonRow h t 0 := by
  let w := fun q : ℕ × ℕ =>
    ProbabilityTheory.poissonPMFReal (oneDirectionMean h t) q.1 *
      ProbabilityTheory.poissonPMFReal (oneDirectionMean h t) q.2
  have hws : Summable w :=
    (ProbabilityTheory.poissonPMFRealSum _).summable.mul_of_nonneg
      (ProbabilityTheory.poissonPMFRealSum _).summable
      (fun _ => ProbabilityTheory.poissonPMFReal_nonneg)
      (fun _ => ProbabilityTheory.poissonPMFReal_nonneg)
  let g := fun q : ℕ × ℕ => if (0 : ℤ) = (q.1 : ℤ) - q.2 then w q else 0
  have hg₀ (q : ℕ × ℕ) : 0 ≤ g q := by
    dsimp [g, w]
    split_ifs
    · exact mul_nonneg ProbabilityTheory.poissonPMFReal_nonneg ProbabilityTheory.poissonPMFReal_nonneg
    · exact le_rfl
  have hgs : Summable g := hws.of_nonneg_of_le hg₀ fun q => by
    dsimp [g]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ProbabilityTheory.poissonPMFReal_nonneg ProbabilityTheory.poissonPMFReal_nonneg
  change _ ≤ ∑' q, g q
  refine le_trans ?_ (hgs.le_tsum (0, 0) (fun q _ => hg₀ q))
  dsimp [g, w, ProbabilityTheory.poissonPMFReal]
  simp only [pow_zero, mul_one, Nat.cast_one, div_one, ← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

private theorem poissonRow_le_of_le_lag {h s t : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hst : s ≤ t)
    (j : ℤ) : poissonRow h s j ≤ Real.exp (t / h ^ 2) * poissonRow h t j := by
  have hd : 0 ≤ t - s := sub_nonneg.mpr hst
  have hadd := poissonRow_add_lag (h := h) hs hd j
  rw [show s + (t - s) = t by ring] at hadd
  let f := fun k : ℤ => poissonRow h s k * poissonRow h (t - s) (j - k)
  have hf : Summable f := (poissonRow_hasSum h s).summable.of_nonneg_of_le
    (fun k => mul_nonneg (poissonRow_nonneg _ _ _) (poissonRow_nonneg _ _ _))
    (fun k => mul_le_of_le_one_right (poissonRow_nonneg _ _ _)
      (((poissonRow_hasSum h (t - s)).summable.le_tsum (j - k)
        (fun p _ => poissonRow_nonneg _ _ _)).trans_eq (poissonRow_hasSum h (t - s)).tsum_eq))
  have hp := (hf.le_tsum j (fun k _ => mul_nonneg (poissonRow_nonneg _ _ _) (poissonRow_nonneg _ _ _))).trans_eq
    hadd.symm
  change poissonRow h s j * poissonRow h (t - s) (j - j) ≤ poissonRow h t j at hp
  rw [sub_self] at hp
  have hm : (oneDirectionMean h (t - s) : ℝ) = (t - s) / (2 * h ^ 2) :=
    Real.coe_toNNReal _ (div_nonneg hd (by positivity))
  have hlo : Real.exp (-(t / h ^ 2)) ≤ poissonRow h (t - s) 0 := by
    apply le_trans _ (poissonRow_zero_lower _ _)
    rw [hm, Real.exp_le_exp]
    calc
      _ ≤ -((t - s) / h ^ 2) := neg_le_neg (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
      _ = _ := by field_simp [hh.ne']
  rw [mul_comm (Real.exp _), ← div_inv_eq_mul, ← Real.exp_neg]
  exact (le_div_iff₀ (Real.exp_pos _)).2
    ((mul_le_mul_of_nonneg_left hlo (poissonRow_nonneg _ _ _)).trans hp)

theorem spatialRow_le_of_le_lag {h s t : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hst : s ≤ t)
    (i : ℤ) (y : ℝ) : spatialRow h s i y ≤ Real.exp (t / h ^ 2) * spatialRow h t i y := by
  rw [spatialRow, spatialRow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (poissonRow_le_of_le_lag hh hs hst _) hh.le

theorem continuousOn_spatialRow (h : ℝ) (i : ℤ) (y : ℝ) :
    ContinuousOn (fun t => spatialRow h t i y) (Ici 0) := by
  have hc : Continuous (fun t => (row h t (cellIndex h y - i)).re / h) :=
    (continuous_iff_continuousAt.mpr fun t => (row_re_hasDerivAt _ _ _).continuousAt).div_const _
  apply hc.continuousOn.congr
  intro t ht
  change spatialRow h t i y = (row h t (cellIndex h y - i)).re / h
  rw [row_eq_poissonRow ht, Complex.ofReal_re]
  rfl

/-- Poisson heat kernel with an exponential weight in the time lag. -/
noncomputable def dampedRow (h a t : ℝ) (i : ℤ) (z : SpaceTime) : ℝ :=
  if 0 < z.1 ∧ z.1 < t then Real.exp (-a * (t - z.1)) * spatialRow h (t - z.1) i z.2 else 0

private theorem measurable_poissonRow (h : ℝ) :
    Measurable (fun z : ℝ × ℤ => poissonRow h z.1 z.2) := by
  apply measurable_from_prod_countable_left
  intro j
  have hm : Measurable (fun t => (row h t j).re) :=
    (continuous_iff_continuousAt.mpr fun t => (row_re_hasDerivAt h t j).continuousAt).measurable
  have H := hm.comp (measurable_id.max (measurable_const (a := (0 : ℝ))))
  have heq : (fun t => poissonRow h t j) = (fun t => (row h t j).re) ∘ (fun t => max (id t) 0) := by
    funext t
    symm
    rw [Function.comp_apply, id, row_eq_poissonRow (le_max_right _ _), Complex.ofReal_re]
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
    · rw [max_eq_right (le_of_not_ge ht)]
      have ha : oneDirectionMean h t = oneDirectionMean h 0 := by
        unfold oneDirectionMean
        rw [Real.toNNReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) (by positivity))]
        simp
      simp only [poissonRow, ha]
  rwa [heq]

theorem measurable_spatialRow {h : ℝ} (hh : 0 < h) (i : ℤ) :
    Measurable (fun z : ℝ × ℝ => spatialRow h z.1 i z.2) :=
  ((measurable_poissonRow h).comp (measurable_fst.prodMk
    (((measurable_index h hh).comp measurable_snd).sub_const i))).div_const h

theorem measurable_dampedRow {h : ℝ} (hh : 0 < h) (a : ℝ) (i : ℤ) :
    Measurable (fun z : ℝ × SpaceTime => dampedRow h a z.1 i z.2) := by
  have hs : Measurable (fun z : ℝ × SpaceTime => z.2.1) := measurable_fst.comp measurable_snd
  have hr : Measurable (fun z : ℝ × SpaceTime => z.1 - z.2.1) := measurable_fst.sub hs
  have hy : Measurable (fun z : ℝ × SpaceTime => z.2.2) := measurable_snd.comp measurable_snd
  have hk := (measurable_spatialRow hh i).comp (hr.prodMk hy)
  have he : Measurable (fun z : ℝ × SpaceTime => Real.exp (-a * (z.1 - z.2.1))) :=
    (measurable_const.mul hr).exp
  exact Measurable.ite ((measurableSet_lt measurable_const hs).inter (measurableSet_lt hs measurable_fst))
    (he.mul hk) measurable_const

theorem intensity_prod : intensity = (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) := by
  rw [intensity, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem intensity_integral_row {h t : ℝ} (hh : 0 < h) (i : ℤ) (w : ℝ → ℝ)
    (hw : Measurable w) (hw₀ : ∀ s, 0 ≤ w s) (hwi : IntegrableOn w (Ioo 0 t)) :
    let f := fun z : SpaceTime => if 0 < z.1 ∧ z.1 < t then w z.1 * spatialRow h (t - z.1) i z.2 else 0
    Integrable f intensity ∧ (∫ z, f z ∂intensity) = ∫ s in Ioo 0 t, w s := by
  dsimp only
  let f := fun z : SpaceTime => w z.1 * spatialRow h (t - z.1) i z.2
  have hf : Measurable f := by
    have hm : Measurable (fun z : SpaceTime => (t - z.1, z.2)) :=
      (measurable_const.sub measurable_fst).prodMk measurable_snd
    have H := (measurable_spatialRow hh i).comp hm
    exact (hw.comp measurable_fst).mul H
  have hpos (z : SpaceTime) : 0 ≤ f z := mul_nonneg (hw₀ _) (spatialRow_nonneg hh _ _ _)
  have hslice (s : ℝ) : (∫ y, f (s, y)) = w s := by
    change (∫ y, w s * spatialRow h (t - s) i y) = _
    rw [integral_const_mul, (spatialRow_mass hh (t - s) i).2, mul_one]
  have hi : Integrable f ((volume.restrict (Ioo 0 t)).prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
    · change Integrable (fun y => w s * spatialRow h (t - s) i y)
      exact (spatialRow_mass hh (t - s) i).1.const_mul _
    · simpa only [Real.norm_of_nonneg (hpos _), hslice] using hwi
  let A : Set SpaceTime := Ioo 0 t ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hμ : intensity.restrict A = (volume.restrict (Ioo 0 t)).prod volume := by
    rw [intensity, Measure.restrict_restrict_of_subset
      (show A ⊆ Ioi (0 : ℝ) ×ˢ univ from fun _ hz => ⟨hz.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have heq : (fun z : SpaceTime => if 0 < z.1 ∧ z.1 < t
      then w z.1 * spatialRow h (t - z.1) i z.2 else 0) = A.indicator f := by
    funext z
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · rw [if_pos hz, indicator_of_mem (show z ∈ A from ⟨hz, mem_univ _⟩)]
    · exact (if_neg hz).trans (indicator_of_notMem (show z ∉ A from fun H => hz H.1) _).symm
  rw [heq, integrable_indicator_iff hA, integral_indicator hA]
  change Integrable f (intensity.restrict A) ∧ (∫ z, f z ∂intensity.restrict A) = _
  rw [hμ]
  refine ⟨hi, (integral_prod f hi).trans ?_⟩
  simp_rw [hslice]

theorem undampedRow_mass {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ) :
    Integrable (dampedRow h 0 t i) intensity ∧ (∫ z, dampedRow h 0 t i z ∂intensity) = t := by
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 t) :=
    integrableOn_const (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne
  have H := intensity_integral_row hh i (fun _ => 1) measurable_const (fun _ => zero_le_one) hi
  dsimp only at H
  have ht' : (∫ s in Ioo 0 t, (1 : ℝ)) = t := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht,
      smul_eq_mul, mul_one]
  rw [ht'] at H
  have he : dampedRow h 0 t i =
      fun z => if 0 < z.1 ∧ z.1 < t then 1 * spatialRow h (t - z.1) i z.2 else 0 := by
    funext z
    simp [dampedRow]
  rwa [he]

theorem dampedRow_nonneg {h : ℝ} (hh : 0 < h) (a t : ℝ) (i : ℤ) (z : SpaceTime) :
    0 ≤ dampedRow h a t i z := by
  unfold dampedRow
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (spatialRow_nonneg hh _ _ _)
  · exact le_rfl

theorem dampedRow_sq_gain {h a t : ℝ} (hh : 0 < h) (ha : 0 < a) (ht : 0 ≤ t) (i : ℤ) :
    Integrable (fun z => dampedRow h a t i z ^ 2) intensity ∧
      (∫ z, dampedRow h a t i z ^ 2 ∂intensity) ≤ (2 * a * h)⁻¹ := by
  let w := fun s : ℝ => Real.exp (-(2 * a) * (t - s))
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hwi : IntegrableOn w (Ioo 0 t) := hw.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have H := intensity_integral_row hh i w hw.measurable (fun _ => (Real.exp_pos _).le) hwi
  dsimp only at H
  let f := fun z : SpaceTime => if 0 < z.1 ∧ z.1 < t then
    w z.1 * spatialRow h (t - z.1) i z.2 else 0
  have hi : Integrable (fun z => h⁻¹ * f z) intensity := H.1.const_mul _
  have hm := (measurable_dampedRow hh a i).comp
    (show Measurable (fun z : SpaceTime => (t, z)) from measurable_const.prodMk measurable_id)
  have hle (z : SpaceTime) : dampedRow h a t i z ^ 2 ≤ h⁻¹ * f z := by
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · rw [dampedRow, if_pos hz, mul_pow]
      change _ ≤ h⁻¹ * (if 0 < z.1 ∧ z.1 < t then _ else _)
      rw [if_pos hz, show Real.exp (-a * (t - z.1)) ^ 2 = w z.1 by
        rw [pow_two, ← Real.exp_add]; unfold w; congr 1; ring]
      rw [mul_comm h⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (spatialRow_le hh _ _ _) (spatialRow_nonneg hh _ _ _))
        (Real.exp_pos _).le
    · simp [dampedRow, f, hz]
  have hsq : Integrable (fun z => dampedRow h a t i z ^ 2) intensity :=
    hi.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle z)
  refine ⟨hsq, (integral_mono hsq hi hle).trans ?_⟩
  rw [integral_const_mul]
  change h⁻¹ * (∫ z, f z ∂intensity) ≤ _
  rw [H.2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  unfold w
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => Real.exp (-(2 * a) * r)) t,
    sub_self, sub_zero,
    intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr (by positivity : 2 * a ≠ 0)),
    mul_zero, integral_exp, Real.exp_zero, smul_eq_mul, inv_neg]
  have hex : 0 ≤ Real.exp (-(2 * a) * t) := (Real.exp_pos _).le
  rw [show -(2 * a)⁻¹ * (Real.exp (-(2 * a) * t) - 1) =
    (2 * a)⁻¹ * (1 - Real.exp (-(2 * a) * t)) by ring]
  rw [show h⁻¹ * ((2 * a)⁻¹ * (1 - Real.exp (-(2 * a) * t))) =
    (2 * a * h)⁻¹ * (1 - Real.exp (-(2 * a) * t)) by rw [mul_inv]; ring]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

theorem dampedRow_le {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (t : ℝ) (i : ℤ) (z : SpaceTime) :
    dampedRow h a t i z ≤ h⁻¹ := by
  unfold dampedRow
  split_ifs with hz
  · apply (mul_le_of_le_one_left (spatialRow_nonneg hh _ _ _) _).trans (spatialRow_le hh _ _ _)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr hz.2.le)
  · exact inv_nonneg.mpr hh.le

theorem measurable_dampedRow_at {h : ℝ} (hh : 0 < h) (a t : ℝ) (i : ℤ) :
    Measurable (dampedRow h a t i) := by
  have H := (measurable_dampedRow hh a i).comp
    (show Measurable (fun z : SpaceTime => (t, z)) from measurable_const.prodMk measurable_id)
  exact H

theorem dampedRow_envelope {h a B : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (i : ℤ) :
    ∃ G : SpaceTime → ℝ, Integrable G intensity ∧ (∀ z, 0 ≤ G z) ∧
      ∀ t ≤ B, ∀ z, dampedRow h a t i z ≤ G z := by
  let w := fun (_ : ℝ) => Real.exp (B / h ^ 2)
  let G := fun z : SpaceTime => if 0 < z.1 ∧ z.1 < B
    then w z.1 * spatialRow h B i z.2 else 0
  have hp (z : SpaceTime) : 0 ≤ G z := by
    dsimp [G]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (spatialRow_nonneg hh _ _ _)
    · exact le_rfl
  let A : Set SpaceTime := Ioo 0 B ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hμ : intensity.restrict A = (volume.restrict (Ioo 0 B)).prod volume := by
    rw [intensity, Measure.restrict_restrict_of_subset
      (show A ⊆ Ioi (0 : ℝ) ×ˢ univ from fun _ hz => ⟨hz.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hG : G = A.indicator (fun z : SpaceTime => w z.1 * spatialRow h B i z.2) := by
    funext z
    by_cases hz : 0 < z.1 ∧ z.1 < B
    · rw [show G z = _ from if_pos hz, indicator_of_mem (show z ∈ A from ⟨hz, mem_univ _⟩)]
    · rw [show G z = 0 from if_neg hz, indicator_of_notMem (show z ∉ A from fun H => hz H.1)]
  refine ⟨G, ?_, hp, ?_⟩
  · rw [hG, integrable_indicator_iff hA]
    change Integrable _ (intensity.restrict A)
    rw [hμ]
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 B)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact (integrable_const (w 0)).mul_prod (spatialRow_mass hh B i).1
  · intro t ht z
    unfold dampedRow
    split_ifs with hz
    · have hzB : 0 < z.1 ∧ z.1 < B := ⟨hz.1, hz.2.trans_le ht⟩
      simp only [G, if_pos hzB, w]
      calc
        _ ≤ spatialRow h (t - z.1) i z.2 := by
          apply mul_le_of_le_one_left (spatialRow_nonneg hh _ _ _)
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr hz.2.le)
        _ ≤ _ := spatialRow_le_of_le_lag hh (sub_nonneg.mpr hz.2.le) (by linarith [hz.1]) i z.2
    · exact hp z

theorem continuousAt_dampedRow_of_ne (h a t : ℝ) (i : ℤ) (z : SpaceTime) (hz : z.1 ≠ t) :
    ContinuousAt (fun r => dampedRow h a r i z) t := by
  by_cases hs : 0 < z.1
  · rcases lt_or_gt_of_ne hz with hst | hts
    · have hcrow : ContinuousAt (fun r => spatialRow h r i z.2) (t - z.1) :=
        (continuousOn_spatialRow h i z.2 _ (sub_nonneg.mpr hst.le)).continuousAt
          (Ici_mem_nhds (sub_pos.mpr hst))
      have hsfun : Continuous (fun r : ℝ => r - z.1) := continuous_id.sub continuous_const
      have hc : ContinuousAt (fun r => Real.exp (-a * (r - z.1)) * spatialRow h (r - z.1) i z.2) t :=
        (Real.continuous_exp.comp (continuous_const.mul hsfun)).continuousAt.mul
          (by
            have H : Tendsto (fun r : ℝ => r - z.1) (𝓝 t) (𝓝 (t - z.1)) :=
              hsfun.continuousAt.tendsto
            exact hcrow.tendsto.comp H)
      apply hc.congr
      filter_upwards [eventually_gt_nhds hst] with r hr
      exact (if_pos ⟨hs, hr⟩).symm
    · apply (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) t from continuousAt_const).congr
      filter_upwards [eventually_lt_nhds hts] with r hr
      exact (if_neg fun he : 0 < z.1 ∧ z.1 < r => hr.not_gt he.2).symm
  · simpa [dampedRow, hs] using (continuousAt_const :
      ContinuousAt (fun _ : ℝ => (0 : ℝ)) t)

/-- Continuity in lag of the cell kernel in spatial and temporal (L^1). -/
theorem tendsto_dampedRow_abs_diff {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (t : ℝ) (i : ℤ) :
    Tendsto (fun r => ∫ z, |dampedRow h a r i z - dampedRow h a t i z| ∂intensity) (𝓝 t) (𝓝 0) := by
  let B := max 0 t + 1
  have htB : t < B := lt_add_one (max 0 t) |>.trans_le' (le_max_right _ _)
  obtain ⟨G, hi, hG, hdom⟩ := dampedRow_envelope (B := B) hh ha i
  have ht := hdom t htB.le
  have H := tendsto_integral_filter_of_dominated_convergence
    (F := fun r z => |dampedRow h a r i z - dampedRow h a t i z|) (f := fun _ => 0)
    (μ := intensity) (fun z => 2 * G z)
    (Eventually.of_forall fun r => ((measurable_dampedRow_at hh a r i).sub
      (measurable_dampedRow_at hh a t i)).abs.aestronglyMeasurable)
    (by
      filter_upwards [eventually_lt_nhds htB] with r hr
      filter_upwards with z
      change ‖|dampedRow h a r i z - dampedRow h a t i z|‖ ≤ 2 * G z
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (dampedRow_nonneg hh _ _ _ _), abs_of_nonneg (dampedRow_nonneg hh _ _ _ _)]
        linarith [hdom r hr.le z, ht z]))
    (hi.const_mul 2)
    (by
      have hne : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ t :=
        (ae_restrict_le (ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ t} = 0)))
      filter_upwards [show ∀ᵐ z ∂intensity, z.1 ≠ t by
        rw [intensity_prod]
        exact Measure.quasiMeasurePreserving_fst.ae hne] with z hz
      simpa only [sub_self, abs_zero] using
        ((continuousAt_dampedRow_of_ne h a t i z hz).tendsto.sub_const (dampedRow h a t i z)).abs)
  simpa only [integral_zero] using H

theorem tendsto_dampedRow_sq_diff {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (t : ℝ≥0) (i : ℤ) :
    Tendsto (fun r : ℝ≥0 => ∫ z, (dampedRow h a r i z - dampedRow h a t i z) ^ 2 ∂intensity)
      (𝓝 t) (𝓝 0) := by
  have H := (tendsto_dampedRow_abs_diff hh ha.le t i).comp
    (NNReal.continuous_coe.continuousAt (x := t).tendsto)
  have H' := H.const_mul (2 * h⁻¹)
  simp only [Function.comp_def, mul_zero] at H'
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ H'
  intro r
  rw [← integral_const_mul]
  obtain ⟨G, hi, hG, hb⟩ := dampedRow_envelope (B := max (r : ℝ) t) hh ha.le i
  have hm := (measurable_dampedRow_at hh a r i).sub (measurable_dampedRow_at hh a t i)
  have hab (z : SpaceTime) : |dampedRow h a r i z - dampedRow h a t i z| ≤ 2 * G z :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (dampedRow_nonneg hh _ _ _ _), abs_of_nonneg (dampedRow_nonneg hh _ _ _ _)]
      linarith [hb _ (le_max_left _ _) z, hb _ (le_max_right _ _) z])
  have hl : Integrable (fun z => |dampedRow h a r i z - dampedRow h a t i z|) intensity :=
    (hi.const_mul 2).mono' hm.abs.aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [Real.norm_of_nonneg (abs_nonneg _)] using hab z)
  have hle (z : SpaceTime) : (dampedRow h a r i z - dampedRow h a t i z) ^ 2 ≤
      2 * h⁻¹ * |dampedRow h a r i z - dampedRow h a t i z| := by
    have habs : |dampedRow h a r i z - dampedRow h a t i z| ≤ 2 * h⁻¹ :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (dampedRow_nonneg hh _ _ _ _), abs_of_nonneg (dampedRow_nonneg hh _ _ _ _)]
        linarith [dampedRow_le hh ha.le r i z, dampedRow_le hh ha.le t i z])
    calc
      _ = |dampedRow h a r i z - dampedRow h a t i z| ^ 2 := (sq_abs _).symm
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hsq : Integrable (fun z => (dampedRow h a r i z - dampedRow h a t i z) ^ 2) intensity :=
    (hl.const_mul _).mono' (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z)
  exact integral_mono hsq (hl.const_mul _) hle

/-- At zero damping the fixed-point row is exactly the lattice heat convolution row. -/
theorem dampedRow_zero_eq_latticeConvolutionKernel {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ)
    (z : SpaceTime) :
    dampedRow h 0 t i z = latticeConvolutionKernel h t (h * i) z := by
  by_cases hz : 0 < z.1 ∧ z.1 < t
  · rw [dampedRow, if_pos hz, latticeConvolutionKernel_on_cell hh hz.1 hz.2 i
      (cellIndex h z.2) ((mem_cell_iff_index hh _ _).mpr rfl)]
    simp [spatialRow]
  · rw [dampedRow, if_neg hz, latticeConvolutionKernel, if_neg hz]

end SBM.SelectionLatticeMildKernel

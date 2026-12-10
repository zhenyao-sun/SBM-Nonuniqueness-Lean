import SBM.SelectionLatticeMild
import SBM.SelectionLatticeWalshDuhamel
import SBM.WalshApproximation

namespace SBM.SelectionLatticeCoordinate

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SBM.SelectionLatticeDuhamel SBM.SelectionLatticeWalshDuhamel SBM.SelectionLatticeMildKernel
open SBM.SelectionLatticeMild SBM.SelectionLatticeWalshCells
open SBM.SelectionLatticeHeatEnergy SBM.SelectionLatticeHeatSemigroup

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Physical location of a lattice site. -/
def site (h : ℝ) (i : ℤ) : ℝ := h * (i : ℝ)

theorem cellIndex_site {h : ℝ} (hh : 0 < h) (i : ℤ) : cellIndex h (site h i) = i := by
  apply (mem_cell_iff_index hh i (site h i)).mp
  change ((i : ℝ) - 1 / 2) * h ≤ h * i ∧ h * i < ((i : ℝ) + 1 / 2) * h
  constructor <;> nlinarith only [hh]

/-- Cell-averaged source, with the normalization of the lattice coordinate. -/
noncomputable def cellSource (h : ℝ) (b : Field Ω) (ω : Ω) (r : ℝ) (i : ℤ) : ℝ :=
  h⁻¹ * ∫ y in cell h i, b ω r y

theorem initialFlow_zero {h : ℝ} (hh : 0 < h) (f : ℤ → ℝ) {M : ℝ} (hf : ∀ j, |f j| ≤ M)
    (i : ℤ) : initialFlow h f 0 i = f i := by
  rw [initialFlow_eq_sum hh f hf]
  have he (j : ℤ) : poissonRow h 0 (j - i) = if j = i then 1 else 0 := by
    have H := congrArg Complex.re (row_zero_lag h (j - i))
    rw [row_eq_poissonRow le_rfl, Complex.ofReal_re] at H
    by_cases hj : j = i
    · simpa [hj] using H
    · simpa [hj, sub_ne_zero.mpr hj] using H
  simp only [he, ite_mul, one_mul, zero_mul]
  convert (hasSum_ite_eq i (f i)).tsum_eq using 2
  funext j
  by_cases hj : j = i <;> simp [hj]

set_option maxHeartbeats 500000 in
/-- The initial evolution has exactly the nearest-neighbor drift. -/
theorem initialFlow_coordinate {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (f : ℤ → ℝ)
    {M : ℝ} (hf : ∀ j, |f j| ≤ M) (i : ℤ) :
    initialFlow h f t i = f i + ∫ r in Ioc 0 t, neighborDrift h (initialFlow h f r) i := by
  let E (j : ℤ) (y : ℝ) := Real.exp (t / h ^ 2) * spatialRow h t j y
  have hE (j : ℤ) : Integrable (E j) := (spatialRow_mass hh t j).1.const_mul _
  have hb : Measurable (f ∘ cellIndex h) := (measurable_of_countable f).comp (measurable_index h hh)
  have hd : Integrable (fun y => spatialRow h 0 i y * f (cellIndex h y)) := by
    have hm := (measurable_spatialRow hh i).comp
      (show Measurable (fun y : ℝ => ((0 : ℝ), y)) from measurable_const.prodMk measurable_id)
    apply ((spatialRow_mass hh 0 i).1.const_mul M).mono'
      (hm.mul hb).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      change |spatialRow h 0 i y * f (cellIndex h y)| ≤ M * spatialRow h 0 i y
      rw [abs_mul, abs_of_nonneg (spatialRow_nonneg hh _ _ _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hf _) (spatialRow_nonneg hh _ _ _)
  have H := integrate_row_duhamel h t i (fun r j => spatialRow h r j) (spatialRow h 0 i)
    (f ∘ cellIndex h) (fun j => measurable_spatialRow hh j) hb
    (fun y => hf (cellIndex h y)) (fun r _ j y => spatialRow_nonneg hh r j y) E hE
    (fun j y => mul_nonneg (Real.exp_pos _).le (spatialRow_nonneg hh _ _ _))
    (fun r hr j y => spatialRow_le_of_le_lag hh hr.1 hr.2 j y) hd (spatialRow_duhamel h ht i)
  change initialFlow h f t i = initialFlow h f 0 i +
    ∫ r in Ioc 0 t, neighborDrift h (initialFlow h f r) i at H
  simpa only [initialFlow_zero hh f hf i] using H

omit [IsProbabilityMeasure P] in
/-- The source evolution is its time-integrated local cell source plus generator drift. -/
theorem sourceFlow_coordinate {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {M : ℝ} (hM : ∀ ω r y, |b ω r y| ≤ M) (ω : Ω) (i : ℤ) :
    sourceFlow h b ω t i =
      (∫ r in Ioc 0 t, cellSource h b ω r i) +
      ∫ r in Ioc 0 t, neighborDrift h (fun j => sourceFlow h b ω r j) i := by
  let B (z : SpaceTime) := b ω z.1 z.2
  have hB : Measurable B := (hb.mono F.predictable_le le_rfl).comp
    (show Measurable (fun z : SpaceTime => (ω, z)) from measurable_const.prodMk measurable_id)
  have H := source_row_duhamel hh ht i B hB (fun z => hM ω z.1 z.2)
  rw [integral_localRow_mul hh ht i B hB (fun z => hM ω z.1 z.2)] at H
  exact H

omit [IsProbabilityMeasure P] in
private theorem ae_time_ne (t : ℝ) : ∀ᵐ z : Ω × SpaceTime ∂noiseProductMeasure P, z.2.1 ≠ t := by
  have hr : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ≠ t :=
    ae_restrict_le (ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ t} = 0))
  have hp : ∀ᵐ z : SpaceTime ∂intensity, z.1 ≠ t := by
    rw [intensity_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hr
  exact Measure.quasiMeasurePreserving_snd.ae hp

private theorem walsh_congr (W : WhiteNoise F) (g k : PredictableL2 F)
    (h : g.val =ᵐ[noiseProductMeasure P] k.val) :
    W.walshIntegral.integral g = W.walshIntegral.integral k := by
  have H := W.walshIntegral.linear 1 0 k k g (h.mono fun _ hz => by simpa using hz)
  simpa only [one_smul, zero_smul, add_zero] using H

/-- Cutting the terminal cell-local Walsh argument yields its earlier local
integral. Endpoints of the time interval are null under the noise intensity. -/
theorem walshProcess_localArg (W : WhiteNoise F) {h t T : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (htT : t ≤ T) (i : ℤ) (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) :
    W.walshProcess (localArg hh (ht.trans htT) i c hc hi hb) t =ᵐ[P]
      (W.walshIntegral.integral (localArg hh ht i c hc hi hb) : Ω → ℝ) := by
  let g := localArg hh (ht.trans htT) i c hc hi hb
  have he : (g.restrictTime t).val =ᵐ[noiseProductMeasure P] (localArg hh ht i c hc hi hb).val := by
    filter_upwards [ae_time_ne (Ω := Ω) (P := P) t] with z hz
    change (timeCut Ω t).indicator g.val z = localRow h t i z.2 * c z
    by_cases ha : z ∈ timeCut Ω t
    · have hpos : 0 < z.2.1 := ha.2.1.1
      have hlt : z.2.1 < t := lt_of_le_of_ne ha.2.1.2 hz
      rw [indicator_of_mem ha]
      change localRow h T i z.2 * c z = _
      rw [localRow, if_pos ⟨hpos, hlt.trans_le htT⟩, localRow, if_pos ⟨hpos, hlt⟩]
    · have hn : ¬(0 < z.2.1 ∧ z.2.1 < t) :=
        fun H => ha ⟨mem_univ _, ⟨H.1, H.2.le⟩, mem_univ _⟩
      rw [indicator_of_notMem ha, localRow, if_neg hn, zero_mul]
  exact (W.walshProcess_ae_eq g t).trans (EventuallyEq.of_eq
    (congrArg (fun X : Lp ℝ 2 P => (X : Ω → ℝ)) (walsh_congr W _ _ he)))

private noncomputable def truncatedCoeff (η T : ℝ) (u : Field Ω) (z : Ω × SpaceTime) : ℝ :=
  (timeCut Ω T).indicator (fun z => regularizedCoeff η (u z.1 z.2.1 z.2.2)) z

omit [IsProbabilityMeasure P] in
private theorem predictable_truncatedCoeff {η T : ℝ} {u : Field Ω}
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)) :
    Measurable[F.predictable] (truncatedCoeff η T u) := by
  have hm : Measurable[F.predictable] (fun z : Ω × SpaceTime =>
      regularizedCoeff η (u z.1 z.2.1 z.2.2)) := by
    unfold regularizedCoeff
    exact (Real.continuous_sqrt.measurable.comp ((hu.max measurable_const).add_const η)).sub_const _
  exact hm.indicator (F.predictable_timeCut T)

private theorem scaled_regularized_sq {η : ℝ} (hη : 0 < η) (v : ℝ) :
    regularizedCoeff η v ^ 2 ≤ (2 * Real.sqrt η)⁻¹ ^ 2 * v ^ 2 := by
  have H := abs_regularizedCoeff_sub_le hη v 0
  have hzero : regularizedCoeff η 0 = 0 := by simp [regularizedCoeff]
  rw [hzero, sub_zero, sub_zero, div_eq_inv_mul] at H
  have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
  rwa [sq_abs, mul_pow, sq_abs] at H'

private theorem truncatedCoeff_bound {η T : ℝ} (hη : 0 < η) {u : Field Ω}
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ} (hM : 0 ≤ M)
    (huM : ∀ t ∈ Icc 0 T, ∀ x, Integrable (fun ω => u ω t x ^ 2) P ∧
      (∫ ω, u ω t x ^ 2 ∂P) ≤ M) (p : SpaceTime) :
    Integrable (fun ω => truncatedCoeff η T u (ω, p) ^ 2) P ∧
      (∫ ω, truncatedCoeff η T u (ω, p) ^ 2 ∂P) ≤ (2 * Real.sqrt η)⁻¹ ^ 2 * M := by
  let L := (2 * Real.sqrt η)⁻¹
  by_cases ht : p.1 ∈ Ioc 0 T
  · have hm := ((predictable_truncatedCoeff (η := η) (T := T) hu).mono F.predictable_le le_rfl).comp
      (show Measurable (fun ω : Ω => (ω, p)) from measurable_id.prodMk measurable_const)
    have hi := ((huM p.1 ⟨ht.1.le, ht.2⟩ p.2).1.const_mul (L ^ 2))
    have he (ω : Ω) : truncatedCoeff η T u (ω, p) = regularizedCoeff η (u ω p.1 p.2) :=
      indicator_of_mem (show (ω, p) ∈ timeCut Ω T from ⟨mem_univ _, ht, mem_univ _⟩) _
    have hle (ω : Ω) : truncatedCoeff η T u (ω, p) ^ 2 ≤ L ^ 2 * u ω p.1 p.2 ^ 2 := by
      rw [he]; exact scaled_regularized_sq hη _
    have hc := hi.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      simpa only [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)] using hle ω)
    refine ⟨hc, (integral_mono hc hi hle).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (huM p.1 ⟨ht.1.le, ht.2⟩ p.2).2 (sq_nonneg _)
  · have he (ω : Ω) : truncatedCoeff η T u (ω, p) = 0 :=
      indicator_of_notMem (fun hz : (ω, p) ∈ timeCut Ω T => ht hz.2.1) _
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integrable_const, integral_zero, true_and]
    exact mul_nonneg (sq_nonneg _) hM

private theorem abs_integral_weight_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w b : X → ℝ} (hw : Measurable w) (hwi : Integrable w μ) (hwn : ∀ z, 0 ≤ w z)
    (hb : Measurable b) {B : ℝ} (hB : ∀ z, |b z| ≤ B) :
    |∫ z, w z * b z ∂μ| ≤ B * ∫ z, w z ∂μ := by
  have h (z : X) : ‖w z * b z‖ ≤ B * w z := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwn _), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) (hwn _)
  have H := (hwi.const_mul B).mono' (hw.mul hb).aestronglyMeasurable (Eventually.of_forall h)
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono H.norm (hwi.const_mul B) h)

private theorem measurable_initialFlow {h : ℝ} (hh : 0 < h) (f : ℤ → ℝ) (i : ℤ) :
    Measurable (fun r => initialFlow h f r i) := by
  have hm := (measurable_spatialRow hh i).mul
    (((measurable_of_countable f).comp (measurable_index h hh)).comp
      (show Measurable (Prod.snd : ℝ × ℝ → ℝ) from measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure P] in
private theorem measurable_sourceFlow {h : ℝ} (hh : 0 < h) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2)) (i : ℤ) :
    Measurable (fun z : ℝ × Ω => sourceFlow h b z.2 z.1 i) := by
  have hw : Measurable (fun p : (ℝ × Ω) × SpaceTime => dampedRow h 0 p.1.1 i p.2) :=
    (measurable_dampedRow hh 0 i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hB : Measurable (fun p : (ℝ × Ω) × SpaceTime => b p.1.2 p.2.1 p.2.2) :=
    (hb.mono F.predictable_le le_rfl).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (hw.mul hB).stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure P] in
theorem measurable_cellSource (h : ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2)) (i : ℤ) :
    Measurable (fun z : ℝ × Ω => cellSource h b z.2 z.1 i) := by
  have hB : Measurable (fun p : (ℝ × Ω) × ℝ => b p.1.2 p.1.1 p.2) :=
    (hb.mono F.predictable_le le_rfl).comp
      ((measurable_snd.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (hB.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cell h i))).measurable.const_mul _

omit [IsProbabilityMeasure P] in
private theorem integrable_cellSource {h t : ℝ} (hh : 0 < h) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {M : ℝ} (hM : ∀ ω r y, |b ω r y| ≤ M) (ω : Ω) (i : ℤ) :
    IntegrableOn (fun r => cellSource h b ω r i) (Ioc 0 t) := by
  have hm := (measurable_cellSource h b hb i).comp
    (show Measurable (fun r : ℝ => (r, ω)) from measurable_id.prodMk measurable_const)
  apply (integrable_const (μ := volume.restrict (Ioc 0 t)) M).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun r => by
    have hb' : Measurable (fun y => b ω r y) := (hb.mono F.predictable_le le_rfl).comp
      (show Measurable (fun y : ℝ => (ω, r, y)) from
        measurable_const.prodMk (measurable_const.prodMk measurable_id))
    letI : IsFiniteMeasure (volume.restrict (cell h i)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_cell]; exact ENNReal.ofReal_lt_top⟩
    have H := abs_integral_weight_le (μ := volume.restrict (cell h i))
      (w := fun _ => 1) measurable_const (integrable_const _) (fun _ => zero_le_one) hb' (hM ω r)
    simp only [one_mul, integral_const, measureReal_def, Measure.restrict_apply_univ, volume_cell,
      ENNReal.toReal_ofReal hh.le, smul_eq_mul, mul_one] at H
    change |cellSource h b ω r i| ≤ M
    rw [cellSource, abs_mul, abs_of_nonneg (inv_nonneg.mpr hh.le)]
    exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hh.le)).trans_eq
      (by field_simp [hh.ne'])

omit [IsProbabilityMeasure P] in
set_option maxHeartbeats 500000 in
private theorem integrable_deterministicDrift {h t : ℝ} (hh : 0 < h)
    (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω r y, |b ω r y| ≤ Mb)
    (ω : Ω) (i : ℤ) :
    IntegrableOn (fun r => neighborDrift h
      (fun j => initialFlow h f r j + sourceFlow h b ω r j) i) (Ioc 0 t) := by
  have hI (j : ℤ) : IntegrableOn (fun r => initialFlow h f r j + sourceFlow h b ω r j) (Ioc 0 t) := by
    have hm := (measurable_sourceFlow hh b hb j).comp
      (show Measurable (fun r : ℝ => (r, ω)) from measurable_id.prodMk measurable_const)
    refine (integrable_const (μ := volume.restrict (Ioc 0 t)) (Mf + Mb * t)).mono'
      (((measurable_initialFlow hh f j).add hm).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrow := (measurable_spatialRow hh j).comp
      (show Measurable (fun y : ℝ => (r, y)) from measurable_const.prodMk measurable_id)
    have hF := abs_integral_weight_le (μ := volume) (w := spatialRow h r j) hrow
      (spatialRow_mass hh r j).1 (spatialRow_nonneg hh r j)
      ((measurable_of_countable f).comp (measurable_index h hh)) (fun y => hf (cellIndex h y))
    rw [(spatialRow_mass hh r j).2, mul_one] at hF
    have hS := abs_integral_weight_le (w := dampedRow h 0 r j)
      (measurable_dampedRow_at hh 0 r j) (undampedRow_mass hh hr.1.le j).1 (dampedRow_nonneg hh 0 r j)
      ((hb.mono F.predictable_le le_rfl).comp
        (show Measurable (fun z : SpaceTime => (ω, z)) from measurable_const.prodMk measurable_id))
      (fun z => hM ω z.1 z.2)
    rw [(undampedRow_mass hh hr.1.le j).2] at hS
    change |initialFlow h f r j + sourceFlow h b ω r j| ≤ Mf + Mb * t
    exact (abs_add_le _ _).trans (add_le_add hF (hS.trans (mul_le_mul_of_nonneg_left hr.2 hMb)))
  simp only [neighborDrift_real, div_eq_mul_inv]
  exact (((hI (i + 1)).add (hI (i - 1))).sub ((hI i).const_mul 2)).mul_const _

private theorem neighborDrift_sub_real (h : ℝ) (U V : ℤ → ℝ) (i : ℤ) :
    neighborDrift h (fun j => U j - V j) i = neighborDrift h U i - neighborDrift h V i := by
  simp only [neighborDrift_real]
  ring

private theorem neighborDrift_add_real (h : ℝ) (U V : ℤ → ℝ) (i : ℤ) :
    neighborDrift h (fun j => U j + V j) i = neighborDrift h U i + neighborDrift h V i := by
  simp only [neighborDrift_real]
  ring


omit [IsProbabilityMeasure P] in
private theorem deterministic_coordinate {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω r y, |b ω r y| ≤ Mb)
    (ω : Ω) (i : ℤ) :
    initialFlow h f t i + sourceFlow h b ω t i = f i +
      (∫ r in Ioc 0 t, cellSource h b ω r i) +
      ∫ r in Ioc 0 t, neighborDrift h (fun j => initialFlow h f r j + sourceFlow h b ω r j) i := by
  have hi := integrable_deterministicDrift (F := F) (t := t) hh f (fun _ _ _ => 0) measurable_const hf
    (Mb := 0) le_rfl (fun _ _ _ => by simp) ω i
  have hS := integrable_deterministicDrift (t := t) hh (fun _ => 0) b hb (Mf := 0)
    (fun _ => by simp) hMb hM ω i
  have hi' : IntegrableOn (fun r => neighborDrift h (initialFlow h f r) i) (Ioc 0 t) := by
    simpa [sourceFlow] using hi
  have hS' : IntegrableOn (fun r => neighborDrift h (fun j => sourceFlow h b ω r j) i) (Ioc 0 t) := by
    simpa [initialFlow] using hS
  rw [initialFlow_coordinate hh ht f hf i, sourceFlow_coordinate hh ht b hb hM ω i]
  simp_rw [neighborDrift_add_real]
  rw [integral_add hi' hS']
  ring

/-- Drift in one coordinate, consisting of the centered generator and the cell source. -/
noncomputable def coordinateRate (h : ℝ) (u b : Field Ω) (ω : Ω) (r : ℝ) (i : ℤ) : ℝ :=
  neighborDrift h (fun j => u ω r (site h j)) i + cellSource h b ω r i

set_option maxHeartbeats 1000000 in
/-- At each fixed time on a finite horizon, the regularized mild field satisfies
the coordinate integral equation. Its local noise is the stopped Walsh
integral of the cell indicator divided by the cell width. -/
theorem mild_coordinate_ae (W : WhiteNoise F) {h η T : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hT : 0 < T) (f : ℤ → ℝ) (b u : Field Ω)
    (hu : IsLatticeMild W h (regularizedCoeff η) f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω r y, |b ω r y| ≤ Mb)
    (i : ℤ) :
    ∃ k : PredictableL2 F,
      (∀ z, k.val z = localRow h T i z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun r => coordinateRate h u b ω r i) (Ioc 0 T)) ∧
      ∀ t ∈ Icc 0 T, (fun ω => u ω t (site h i)) =ᵐ[P]
        fun ω => f i + (∫ r in Ioc 0 t, coordinateRate h u b ω r i) + W.walshProcess k t ω := by
  obtain ⟨hum, _, hu₀, huM, huv⟩ := hu
  obtain ⟨M, hcap⟩ := huM T hT.le
  have hMn : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans
    (hcap 0 ⟨le_rfl, hT.le⟩ 0).2
  let c := truncatedCoeff η T u
  have hc : Measurable[F.predictable] c := predictable_truncatedCoeff hum
  have hcb := truncatedCoeff_bound hη hum hMn hcap
  let G (j : ℤ) (r : ℝ) := poissonArg hh r j c hc (fun p => (hcb p).1) (fun p => (hcb p).2)
  let L (t : ℝ) (ht : 0 ≤ t) := localArg hh ht i c hc (fun p => (hcb p).1) (fun p => (hcb p).2)
  let N (j : ℤ) (r : ℝ) := W.walshIntegral.integral (G j r)
  let A (j : ℤ) (r : ℝ) (ω : Ω) := initialFlow h f r j + sourceFlow h b ω r j
  have hN (j : ℤ) : Continuous (N j) := by
    have H := continuous_poissonWalshDomain W hh j c (hc.mono F.predictable_le le_rfl)
      (show 0 ≤ (2 * Real.sqrt η)⁻¹ ^ 2 * M from mul_nonneg (sq_nonneg _) hMn)
      (fun p => (hcb p).1) (fun p => (hcb p).2) (G j) (fun _ _ => rfl)
    simpa only [N, Function.comp_def, W.walshLinearIsometry_domainElement] using
      W.walshLinearIsometry.continuous.comp H
  let D (r : ℝ) := neighborDrift h (fun j => N j r) i
  have hD : Continuous D := by
    unfold D neighborDrift
    exact (((hN (i + 1)).add (hN (i - 1))).sub ((hN i).const_smul (2 : ℝ))).const_smul _
  have hmatch (r : ℝ) (hr : r ∈ Ioc 0 T) (j : ℤ) :
      (fun ω => u ω r (site h j)) =ᵐ[P] fun ω => A j r ω + N j r ω := by
    obtain ⟨g, hg, he⟩ := huv r hr.1 (site h j)
    have hg' : g.val =ᵐ[noiseProductMeasure P] (G j r).val := by
      filter_upwards with z
      rw [hg, cellIndex_site hh]
      change dampedRow h 0 r j z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2) =
        dampedRow h 0 r j z.2 * c z
      by_cases hz : 0 < z.2.1 ∧ z.2.1 < r
      · have hcut : z ∈ timeCut Ω T := ⟨mem_univ _, ⟨hz.1, hz.2.le.trans hr.2⟩, mem_univ _⟩
        rw [show c z = _ from indicator_of_mem hcut _]
      · simp [dampedRow, hz]
    simpa only [A, N, cellIndex_site hh, walsh_congr W g (G j r) hg'] using he
  let Q (r : ℝ) (ω : Ω) := neighborDrift h (fun j => u ω r (site h j) - A j r ω) i
  have hmQ : Measurable (fun z : ℝ × Ω => Q z.1 z.2) := by
    have hA (j : ℤ) : Measurable (fun z : ℝ × Ω => A j z.1 z.2) :=
      ((measurable_initialFlow hh f j).comp measurable_fst).add (measurable_sourceFlow hh b hb j)
    have hU (j : ℤ) : Measurable (fun z : ℝ × Ω => u z.2 z.1 (site h j)) :=
      (hum.mono F.predictable_le le_rfl).comp
        (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    have hq (j : ℤ) := (hU j).sub (hA j)
    unfold Q
    simp only [neighborDrift_real]
    exact ((((hq _).add (hq _)).sub ((hq _).const_mul 2)).div_const _)
  have hcoe (r : ℝ) (hr : r ∈ Ioc 0 T) : (D r : Ω → ℝ) =ᵐ[P] fun ω => Q r ω := by
    dsimp only [D, neighborDrift]
    filter_upwards [Lp.coeFn_smul (2 * h ^ 2)⁻¹
      (N (i + 1) r + N (i - 1) r - (2 : ℝ) • N i r),
      Lp.coeFn_sub (N (i + 1) r + N (i - 1) r) ((2 : ℝ) • N i r),
      Lp.coeFn_add (N (i + 1) r) (N (i - 1) r), Lp.coeFn_smul (2 : ℝ) (N i r),
      hmatch r hr (i + 1), hmatch r hr (i - 1), hmatch r hr i] with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, Pi.add_apply, h₄, Q, neighborDrift,
      h₅, h₆, h₇, smul_eq_mul]
    ring
  have hDi (t : ℝ) : IntegrableOn D (Ioc 0 t) :=
    hD.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hrep (t : ℝ) (ht : t ≤ T) :
      ∀ᵐ r ∂volume.restrict (Ioc 0 t), (D r : Ω → ℝ) =ᵐ[P] fun ω => Q r ω :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hcoe _ ⟨hr.1, hr.2.trans ht⟩
  have hpath (t : ℝ) (ht : t ≤ T) :
      ∀ᵐ ω ∂P, IntegrableOn (fun r => Q r ω) (Ioc 0 t) :=
    (integrable_of_lpTwo_representatives D (hDi t) (fun z => Q z.1 z.2) hmQ.aestronglyMeasurable
      (hrep t ht)).prod_left_ae
  have hpathRate (t : ℝ) (ht : t ≤ T) :
      ∀ᵐ ω ∂P, IntegrableOn (fun r => coordinateRate h u b ω r i) (Ioc 0 t) := by
    filter_upwards [hpath t ht] with ω hω
    have hi := (hω.add (integrable_deterministicDrift (t := t) hh f b hb hf hMb hM ω i)).add
      (integrable_cellSource (t := t) hh b hb hM ω i)
    apply hi.congr (Eventually.of_forall fun r => ?_)
    simp only [coordinateRate, Q, neighborDrift_sub_real, Pi.add_apply, A]
    ring
  refine ⟨L T hT.le, ?_, hpathRate T le_rfl, ?_⟩
  · intro z
    change localRow h T i z.2 * c z = _
    by_cases hz : 0 < z.2.1 ∧ z.2.1 < T
    · have hcut : z ∈ timeCut Ω T := ⟨mem_univ _, ⟨hz.1, hz.2.le⟩, mem_univ _⟩
      rw [show c z = _ from indicator_of_mem hcut _]
    · simp [localRow, hz]
  · intro t ht
    by_cases hz : t = 0
    · subst t
      have hzero : W.walshIntegral.integral (L 0 le_rfl) = 0 := by
        apply norm_eq_zero.mp
        rw [W.walshIntegral.isometry, Lp.norm_toLp]
        have hval : (L 0 le_rfl).val = 0 := by
          funext z
          change localRow h 0 i z.2 * c z = 0
          rw [localRow, if_neg (fun H : 0 < z.2.1 ∧ z.2.1 < 0 => H.1.not_gt H.2), zero_mul]
        rw [hval, eLpNorm_zero, ENNReal.toReal_zero]
      have H := walshProcess_localArg W hh le_rfl hT.le i c hc (fun p => (hcb p).1) (fun p => (hcb p).2)
      change W.walshProcess (L T hT.le) 0 =ᵐ[P] (W.walshIntegral.integral (L 0 le_rfl) : Ω → ℝ) at H
      rw [hzero] at H
      filter_upwards [H, Lp.coeFn_zero ℝ 2 P] with ω hω hω'
      rw [hu₀, cellIndex_site hh, hω, hω', Pi.zero_apply]
      simp
    · have ht' : t ∈ Ioc 0 T := ⟨lt_of_le_of_ne ht.1 (Ne.symm hz), ht.2⟩
      let J := ∫ r in Ioc 0 t, D r
      have hduh : N i t = W.walshIntegral.integral (L t ht.1) + J :=
        poissonArg_duhamel W hh ht.1 i c hc
          (show 0 ≤ (2 * Real.sqrt η)⁻¹ ^ 2 * M from mul_nonneg (sq_nonneg _) hMn)
          (fun p => (hcb p).1) (fun p => (hcb p).2)
      have hJ : (J : Ω → ℝ) =ᵐ[P] fun ω => ∫ r in Ioc 0 t, Q r ω :=
        coeFn_lpTwo_integral_of_representatives D (hDi t) (fun z => Q z.1 z.2)
          hmQ.aestronglyMeasurable (hrep t ht.2)
      have hloc := walshProcess_localArg W hh ht.1 ht.2 i c hc (fun p => (hcb p).1) (fun p => (hcb p).2)
      filter_upwards [hmatch t ht' i, hJ, hloc, hpath t ht.2,
        Lp.coeFn_add (W.walshIntegral.integral (L t ht.1)) J] with ω hω hJω hlocω hiQ hadd
      have hiA : IntegrableOn (fun r => neighborDrift h (fun j => A j r ω) i) (Ioc 0 t) :=
        integrable_deterministicDrift (t := t) hh f b hb hf hMb hM ω i
      have hiS := integrable_cellSource (t := t) hh b hb hM ω i
      have hrate : (∫ r in Ioc 0 t, coordinateRate h u b ω r i) =
          ((∫ r in Ioc 0 t, Q r ω) + (∫ r in Ioc 0 t, neighborDrift h (fun j => A j r ω) i)) +
            ∫ r in Ioc 0 t, cellSource h b ω r i := by
        symm
        calc
          _ = ∫ r in Ioc 0 t, (((fun r => Q r ω) + (fun r => neighborDrift h (fun j => A j r ω) i)) + (fun r => cellSource h b ω r i)) r := by
            exact ((congrArg (fun x => x + ∫ r in Ioc 0 t, cellSource h b ω r i)
              (integral_add hiQ hiA).symm).trans (integral_add (hiQ.add hiA) hiS).symm)
          _ = _ := ?_
        apply integral_congr_ae
        filter_upwards with r
        simp only [coordinateRate, Q, neighborDrift_sub_real, Pi.add_apply]
        ring
      rw [hω, hduh, hadd, Pi.add_apply, hJω, hrate]
      change A i t ω + (W.walshIntegral.integral (L t ht.1) ω + _) =
        f i + _ + W.walshProcess (L T hT.le) t ω
      rw [hlocω]
      unfold A
      rw [deterministic_coordinate hh ht.1 f b hb hf hMb hM ω i]
      ring

end SBM.SelectionLatticeCoordinate

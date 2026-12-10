import SBM.FrozenScalarTimeRescale
import SBM.CriticalGapEntropyTest

open MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- Positive time dilation sends the unit slab measure to the physical
slab measure with the inverse time Jacobian. -/
theorem map_time_unit_slab {m : ℝ} (hm : 0 < m) :
    Measure.map (fun r : ℝ => m * r) (volume.restrict (Ioc (0 : ℝ) 1)) =
      ENNReal.ofReal m⁻¹ • volume.restrict (Ioc 0 m) := by
  have hf : Measurable (fun r : ℝ => m * r) := measurable_id.const_mul m
  have hp : (fun r : ℝ => m * r) ⁻¹' Ioc (0 : ℝ) m = Ioc 0 1 := by
    ext r
    change (0 < m * r ∧ m * r ≤ m) ↔ 0 < r ∧ r ≤ 1
    have hle : m * r ≤ m ↔ r ≤ 1 := by
      suffices m * r ≤ m * 1 ↔ r ≤ 1 by simpa only [mul_one] using this
      exact mul_le_mul_iff_right₀ hm
    simp only [hle, mul_pos_iff_of_pos_left hm]
  ext s hs
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), ← hp, ← preimage_inter,
    ← Measure.map_apply hf (hs.inter measurableSet_Ioc), Real.map_volume_mul_left hm.ne',
    abs_of_pos (inv_pos.mpr hm)]
  change ENNReal.ofReal m⁻¹ * volume (s ∩ Ioc 0 m) =
    ENNReal.ofReal m⁻¹ * (volume.restrict (Ioc 0 m)) s
  rw [Measure.restrict_apply hs]

/-- Time reparametrization preserves integrability with a second
measure, including when the sample law has already been conditioned. -/
theorem integrable_time_unit_slab {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q]
    {m : ℝ} (hm : 0 < m) {f : ℝ × Ω → ℝ}
    (hf : Measurable f) (hI : Integrable f ((volume.restrict (Ioc (0 : ℝ) m)).prod Q)) :
    Integrable (fun z : ℝ × Ω => f (m * z.1, z.2)) ((volume.restrict (Ioc (0 : ℝ) 1)).prod Q) := by
  have hφ : Measurable (fun r : ℝ => m * r) := measurable_id.const_mul m
  have hMap : Measure.map (fun z : ℝ × Ω => (m * z.1, z.2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod Q) =
        ENNReal.ofReal m⁻¹ • (volume.restrict (Ioc (0 : ℝ) m)).prod Q := by
    change Measure.map (Prod.map (fun r : ℝ => m * r) (id : Ω → Ω)) _ = _
    rw [← Measure.map_prod_map (f := fun r : ℝ => m * r) (g := id) _ _ hφ measurable_id,
      map_time_unit_slab hm, Measure.map_id, Measure.prod_smul_left]
  exact (integrable_map_measure hf.aestronglyMeasurable
    ((hφ.comp measurable_fst).prodMk measurable_snd).aemeasurable).mp
    (hMap.symm ▸ hI.smul_measure ENNReal.ofReal_ne_top)

/-- The expected entropy identity commutes with positive time
dilation, multiplying each rate by the physical time step. -/
theorem critical_entropy_identity_unit_time {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {m ν H : ℝ} (hm : 0 < m) (p b α : ℝ → Ω → ℝ)
    (h : (∫ ω, criticalEntropyTest ν H (p m ω) ∂Q) =
      (∫ ω, criticalEntropyTest ν H (p 0 ω) ∂Q) +
        ∫ s in Ioc 0 m, ∫ ω, criticalEntropySlope ν H (p s ω) * b s ω +
          criticalEntropyCurvature ν H (p s ω) * α s ω / 2 ∂Q) :
    (∫ ω, criticalEntropyTest ν H (p (m * 1) ω) ∂Q) =
      (∫ ω, criticalEntropyTest ν H (p (m * 0) ω) ∂Q) +
        ∫ s in Ioc (0 : ℝ) 1, ∫ ω, criticalEntropySlope ν H (p (m * s) ω) * (m * b (m * s) ω) +
          criticalEntropyCurvature ν H (p (m * s) ω) * (m * α (m * s) ω) / 2 ∂Q := by
  have hChange := integral_Ioc_time_dilation hm (t := 1) zero_le_one (fun s : ℝ =>
    ∫ ω, criticalEntropySlope ν H (p s ω) * b s ω +
      criticalEntropyCurvature ν H (p s ω) * α s ω / 2 ∂Q)
  simp only [mul_one] at hChange
  rw [hChange] at h
  simp only [mul_one, mul_zero]
  rw [h]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by ring


end SBM

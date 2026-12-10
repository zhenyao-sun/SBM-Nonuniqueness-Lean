import SBM.PointMassHeatMildUniqueness
import SBM.HeatFlowMass

open MeasureTheory Set

namespace SBM

theorem measurable_heatKernel_parameters :
    Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
  unfold heatKernel
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
  · fun_prop
  · exact measurable_const

/-- The free heat semigroup law with a signed integrable density. -/
theorem heatFlow_semigroup_integrable {f : ℝ → ℝ} (hf : Integrable f) (hm : Measurable f)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    heatFlow (heatFlow f v) u x = heatFlow f (u + v) x := by
  let K (p : ℝ × ℝ) := heatKernel u (x - p.1) * heatKernel v (p.1 - p.2) * f p.2
  have hmK : Measurable K :=
    (((measurable_heatKernel_parameters.comp
      (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
      (measurable_heatKernel_parameters.comp
        (measurable_const.prodMk (measurable_fst.sub measurable_snd)))).mul (hm.comp measurable_snd))
  have hi : Integrable K ((volume : Measure ℝ).prod volume) := by
    refine ((integrable_heatKernel_sub hu x).mul_prod
      (hf.abs.const_mul (heatKernel v 0))).mono' hmK.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    dsimp only [K]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hv _) (heatKernel_nonneg _ _))
      (abs_nonneg _)).trans_eq (by ring)
  simp only [heatFlow, if_pos hu, if_pos hv, if_pos (add_pos hu hv)]
  calc
    _ = ∫ z, ∫ w, K (z, w) := by
      simp_rw [K, mul_assoc, integral_const_mul]
    _ = ∫ w, ∫ z, K (z, w) := integral_integral_swap hi
    _ = _ := by
      simp_rw [K, integral_mul_const, integral_heatKernel_mul_heatKernel hu hv]

/-- Restart a Duhamel source with an integrable time majorant and a
point-source Gaussian spatial envelope. -/
theorem heatFlow_heatDuhamel_pointMass {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {a c s y : ℝ} (hac : a < c) (hcs : c < s) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioo a c))
    (h : ∀ r ∈ Ioo a c, ∀ z, |g (r, z)| ≤ b r * heatKernel (r - a) (z - y))
    (x : ℝ) :
    heatFlow (heatDuhamel g a c) (s - c) x =
      ∫ r in Ioo a c, heatFlow (fun z => g (r, z)) (s - r) x := by
  let G (p : ℝ × ℝ) := heatFlow (fun z => g (p.2, z)) (c - p.2) p.1
  let K (p : ℝ × ℝ) := heatKernel (s - c) (x - p.1) * G p
  let ν : Measure ℝ := volume.restrict (Ioo a c)
  have hm : Measurable K :=
    (measurable_heatKernel_parameters.comp
      (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
      (measurable_heatFlow_source_varying hg c)
  have hbG (r : ℝ) (hr : r ∈ Ioo a c) (z : ℝ) :
      |G (z, r)| ≤ b r * heatKernel (c - a) (z - y) :=
    (pointMassHeat_source_integrable hg hb h z).2.2 r hr
  have hi : Integrable K ((volume : Measure ℝ).prod ν) := by
    refine ((integrable_heatKernel_mul_heatKernel (sub_pos.mpr hcs) (sub_pos.mpr hac) x y).mul_prod
      hb).mono' hm.aestronglyMeasurable ?_
    exact (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioo)).mono fun p hp => by
        dsimp only [K]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
        exact (mul_le_mul_of_nonneg_left (hbG _ hp _) (heatKernel_nonneg _ _)).trans_eq (by ring)
  rw [heatFlow, if_pos (sub_pos.mpr hcs)]
  calc
    _ = ∫ z, ∫ r in Ioo a c, K (z, r) := by
      simp_rw [K, G, heatDuhamel, integral_const_mul]
    _ = ∫ r in Ioo a c, ∫ z, K (z, r) := integral_integral_swap hi
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hm' : Measurable (fun z => g (r, z)) := hg.comp (measurable_const.prodMk measurable_id)
      have hi' : Integrable (fun z => g (r, z)) := by
        have hh : Integrable (fun z => heatKernel (r - a) (z - y)) := by
          simp_rw [show ∀ z : ℝ, z - y = -(y - z) by intro z; ring, heatKernel_neg]
          exact integrable_heatKernel_sub (sub_pos.mpr hr.1) _
        exact (hh.const_mul (b r)).mono' hm'.aestronglyMeasurable (ae_of_all _ fun z => by
          simpa only [Real.norm_eq_abs] using h r hr z)
      have hh := heatFlow_semigroup_integrable hi' hm' (sub_pos.mpr hcs) (sub_pos.mpr hr.2) x
      rw [heatFlow, if_pos (sub_pos.mpr hcs), sub_add_sub_cancel] at hh
      exact hh

/-- The mild equation for a signed point-mass solution restarts after its
initial singularity, provided the source has an integrable heat envelope. -/
theorem pointMass_mild_restart {g w : ℝ × ℝ → ℝ} (hg : Measurable g)
    {a c s y : ℝ} (hac : a < c) (hcs : c < s) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioo a s))
    (h : ∀ r ∈ Ioo a s, ∀ z, |g (r, z)| ≤ b r * heatKernel (r - a) (z - y))
    (hc : ∀ z, w (c, z) = heatKernel (c - a) (z - y) + heatDuhamel g a c z)
    (hs : ∀ z, w (s, z) = heatKernel (s - a) (z - y) + heatDuhamel g a s z)
    (x : ℝ) :
    w (s, x) = heatFlow (fun z => w (c, z)) (s - c) x + heatDuhamel g c s x := by
  have hbc : IntegrableOn b (Ioo a c) := hb.mono_set (Ioo_subset_Ioo_right hcs.le)
  have hgc (r : ℝ) (hr : r ∈ Ioo a c) (z : ℝ) :
      |g (r, z)| ≤ b r * heatKernel (r - a) (z - y) :=
    h r ⟨hr.1, hr.2.trans hcs⟩ z
  let p (z : ℝ) := heatKernel (c - a) (z - y)
  have hp : Measurable p :=
    (continuous_heatKernel (sub_pos.mpr hac)).measurable.comp (measurable_id.sub_const y)
  have hg' : Measurable (heatDuhamel g a c) := by
    have hm : Measurable (fun p : ℝ × ℝ => heatDuhamel g a p.1 p.2) :=
      measurable_heatDuhamel hg a
    change Measurable ((fun p : ℝ × ℝ => heatDuhamel g a p.1 p.2) ∘ (fun z : ℝ => (c, z)))
    exact hm.comp (show Measurable (fun z : ℝ => (c, z)) from measurable_const.prodMk measurable_id)
  have hpb (z : ℝ) : |p z| ≤ heatKernel (c - a) 0 := by
    rw [abs_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero (sub_pos.mpr hac) _
  have hBC : 0 ≤ ∫ r in Ioo a c, b r := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro r hr
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hgc r hr y))
      (heatKernel_pos (sub_pos.mpr hr.1) _)
  have hd (z : ℝ) : |heatDuhamel g a c z| ≤ (∫ r in Ioo a c, b r) * heatKernel (c - a) 0 :=
    (abs_heatDuhamel_le_pointMassEnvelope hg hbc hgc z).trans
      (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero (sub_pos.mpr hac) _) hBC)
  have hfree : heatFlow p (s - c) x = heatKernel (s - a) (x - y) := by
    rw [heatFlow, if_pos (sub_pos.mpr hcs)]
    exact (integral_heatKernel_mul_heatKernel (sub_pos.mpr hcs) (sub_pos.mpr hac) x y).trans
      (by rw [sub_add_sub_cancel])
  have he : (fun z => w (c, z)) = fun z => p z + heatDuhamel g a c z := funext hc
  have hsum := heatFlow_add_bounded hp hg' hpb hd (s - c) x
  have hsource := heatFlow_heatDuhamel_pointMass hg hac hcs hbc hgc x
  rw [hs x, he, hsum, hfree, hsource, add_assoc]
  congr 1
  let F (r : ℝ) := heatFlow (fun z => g (r, z)) (s - r) x
  have hInt : IntegrableOn F (Ioo a s) := (pointMassHeat_source_integrable hg hb h x).2.1
  have hLeft : IntervalIntegrable F volume a c := (intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).mpr
    (hInt.mono_set (Ioo_subset_Ioo_right hcs.le))
  have hRight : IntervalIntegrable F volume c s := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcs.le).mpr
    (hInt.mono_set (Ioo_subset_Ioo_left hac.le))
  change (∫ r in Ioo a s, F r) = (∫ r in Ioo a c, F r) + ∫ r in Ioo c s, F r
  simpa only [intervalIntegral.integral_of_le hac.le, intervalIntegral.integral_of_le hcs.le,
    intervalIntegral.integral_of_le (hac.le.trans hcs.le), integral_Ioc_eq_integral_Ioo] using
    (intervalIntegral.integral_add_adjacent_intervals hLeft hRight).symm

end SBM

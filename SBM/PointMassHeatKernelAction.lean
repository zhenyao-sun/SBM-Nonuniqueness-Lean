import SBM.PointMassHeatKernelMeasurability

open MeasureTheory Set

namespace SBM

private theorem integrable_freeWeighted {f : ℝ → ℝ} (hf : Integrable f) (hm : Measurable f)
    {t : ℝ} (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    Integrable (fun y => (C * heatKernel t (x - y)) * |f y|) := by
  refine (hf.abs.const_mul (C * heatKernel t 0)).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((((continuous_heatKernel ht).measurable.comp
      (measurable_const.sub measurable_id)).const_mul C).mul hm.abs).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC (heatKernel_nonneg _ _)) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero ht _) hC)
      (abs_nonneg _)

private theorem heatFlow_integrated_source {f : ℝ → ℝ} (hf : Integrable f) (hm : Measurable f)
    {G : ℝ × ℝ → ℝ} (hG : Measurable G)
    {u v C : ℝ} (hu : 0 < u) (hv : 0 < v) (hC : 0 ≤ C)
    (h : ∀ z y, |G (z, y)| ≤ C * heatKernel v (z - y)) (x : ℝ) :
    (∫ y, heatFlow (fun z => G (z, y)) u x * f y) =
      heatFlow (fun z => ∫ y, G (z, y) * f y) u x := by
  let K (p : ℝ × ℝ) := heatKernel u (x - p.1) * G p * f p.2
  have hmK : Measurable K :=
    ((measurable_heatKernel_parameters.comp
      (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul hG).mul
      (hm.comp measurable_snd)
  have hpoint (z y : ℝ) : |K (z, y)| ≤
      (C * |f y|) * (heatKernel u (x - z) * heatKernel v (z - y)) := by
    change |heatKernel u (x - z) * G (z, y) * f y| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h z y) (heatKernel_nonneg _ _))
      (abs_nonneg _)).trans_eq (by ring)
  have hi (y : ℝ) : Integrable (fun z => K (z, y)) :=
    ((integrable_heatKernel_mul_heatKernel hu hv x y).const_mul (C * |f y|)).mono'
      (hmK.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun z => hpoint z y)
  have hmaj (y : ℝ) : (∫ z, ‖K (z, y)‖) ≤ (C * heatKernel (u + v) (x - y)) * |f y| := by
    calc
      _ ≤ ∫ z, (C * |f y|) * (heatKernel u (x - z) * heatKernel v (z - y)) :=
        integral_mono (hi y).norm
          ((integrable_heatKernel_mul_heatKernel hu hv x y).const_mul (C * |f y|))
          (fun z => hpoint z y)
      _ = _ := by
        rw [integral_const_mul, integral_heatKernel_mul_heatKernel hu hv]
        ring
  have hK : Integrable K ((volume : Measure ℝ).prod volume) :=
    (integrable_prod_iff' hmK.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,
      (integrable_freeWeighted hf hm (add_pos hu hv) hC x).mono'
        hmK.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hmaj y)⟩
  simp only [heatFlow, if_pos hu]
  calc
    _ = ∫ y, ∫ z, K (z, y) := by simp_rw [K, integral_mul_const]
    _ = ∫ z, ∫ y, K (z, y) := (integral_integral_swap hK).symm
    _ = _ := by simp_rw [K, mul_assoc, integral_const_mul]

/-- Forward heat insertion commutes with integrating the initial endpoint
against a signed integrable density. The Gaussian bound applies to every
interior time. -/
theorem heatDuhamel_integrated_kernel {f : ℝ → ℝ} (hf : Integrable f) (hm : Measurable f)
    {G : ℝ × ℝ × ℝ → ℝ} (hG : Measurable G)
    {c s C : ℝ} (hcs : c < s) (hC : 0 ≤ C)
    (h : ∀ r ∈ Ioo c s, ∀ z y, |G (r, z, y)| ≤ C * heatKernel (r - c) (z - y))
    (x : ℝ) :
    (∫ y, heatDuhamel (fun p => G (p.1, p.2, y)) c s x * f y) =
      heatDuhamel (fun p => ∫ y, G (p.1, p.2, y) * f y) c s x := by
  let ν := volume.restrict (Ioo c s)
  let L (p : (ℝ × ℝ) × ℝ) := heatKernel (s - p.1.2) (x - p.2) *
      G (p.1.2, p.2, p.1.1)
  have hmL : Measurable L :=
    (measurable_heatKernel_parameters.comp
      ((measurable_const.sub measurable_fst.snd).prodMk (measurable_const.sub measurable_snd))).mul
      (hG.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst)))
  let H (p : ℝ × ℝ) := (∫ z, L (p, z)) * f p.1
  have hmH : Measurable H := hmL.stronglyMeasurable.integral_prod_right'.measurable.mul
    (hm.comp measurable_fst)
  have he (y r : ℝ) (hr : r ∈ Ioo c s) :
      H (y, r) = heatFlow (fun z => G (r, z, y)) (s - r) x * f y := by
    rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
  have hi : Integrable H ((volume : Measure ℝ).prod ν) := by
    refine ((integrable_freeWeighted hf hm (sub_pos.mpr hcs) hC x).mul_prod
      (integrableOn_const (C := (1 : ℝ)) (by simp))).mono' hmH.aestronglyMeasurable ?_
    exact (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_restrict_mem measurableSet_Ioo)).mono fun p hp => by
      rw [Real.norm_eq_abs, he _ _ hp, abs_mul, mul_one]
      have hm' : Measurable (fun q : ℝ × ℝ => G (q.1, q.2, p.1)) :=
        hG.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      have hC' : IntegrableOn (fun _ : ℝ => C) (Ioo c s) := integrableOn_const (by simp)
      exact mul_le_mul_of_nonneg_right
        ((pointMassHeat_source_integrable hm' hC' (fun r hr z => h r hr z p.1) x).2.2 p.2 hp)
        (abs_nonneg _)
  unfold heatDuhamel
  calc
    _ = ∫ y, ∫ r in Ioo c s, H (y, r) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        dsimp only
        rw [← integral_mul_const]
        exact setIntegral_congr_fun measurableSet_Ioo fun r hr => (he y r hr).symm
    _ = ∫ r in Ioo c s, ∫ y, H (y, r) := integral_integral_swap hi
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hm' : Measurable (fun p : ℝ × ℝ => G (r, p.1, p.2)) :=
        hG.comp (measurable_const.prodMk (measurable_id : Measurable (id : ℝ × ℝ → ℝ × ℝ)))
      simp_rw [he _ _ hr]
      exact heatFlow_integrated_source hf hm hm' (sub_pos.mpr hr.2) (sub_pos.mpr hr.1) hC (h r hr) x

end SBM

import SBM.GaussianNoiseFiltration

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SBM

/-- Taking the completed law leaves the pushforward of every original
measurable function unchanged. -/
theorem gaussianNoiseMeasure_map {E : Type*} [MeasurableSpace E]
    (X : (Rectangle → ℝ) → E) (hX : Measurable X) :
    gaussianNoiseMeasure.map (fun ω : GaussianNoiseSample => X ω) = gaussianRectangleNoiseLaw.map X := by
  ext B hB
  have hX' : Measurable (α := GaussianNoiseSample) X := hX.mono le_eventuallyMeasurableSpace le_rfl
  rw [Measure.map_apply hX' hB, Measure.map_apply hX hB]
  rfl

/-- The completed law has the same centered Gaussian linear combinations. -/
theorem map_gaussianNoiseMeasure_sum (n : ℕ) (R : Fin n → Rectangle) (a : Fin n → ℝ) :
    gaussianNoiseMeasure.map (fun ω => ∑ i, a i * ω (R i)) =
      gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j))) := by
  rw [gaussianNoiseMeasure_map _ (Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul (measurable_pi_apply (R i)))), map_gaussianRectangleNoiseLaw_sum]

private theorem integral_sq_gaussianNoiseMeasure_difference (r q : Rectangle)
    (hqr : q.region ⊆ r.region) :
    (∫ ω, (ω r - ω q) ^ 2 ∂gaussianNoiseMeasure) =
      (intensity r.region).toReal - (intensity q.region).toReal := by
  let R : Fin 2 → Rectangle := ![r, q]
  let a : Fin 2 → ℝ := ![1, -1]
  let v := (intensity r.region).toReal - (intensity q.region).toReal
  have hv : 0 ≤ v := sub_nonneg.mpr
    (ENNReal.toReal_mono r.intensity_region_lt_top.ne (measure_mono hqr))
  have hcov : (∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)) = v := by
    simp [R, a, Fin.sum_univ_two, rectangleCovariance,
      inter_eq_right.mpr hqr, inter_eq_left.mpr hqr, v]
    ring
  have hmap : gaussianNoiseMeasure.map (fun ω => ω r - ω q) = gaussianReal 0 v.toNNReal := by
    have h := map_gaussianNoiseMeasure_sum 2 R a
    rw [hcov] at h
    simpa [R, a, Fin.sum_univ_two, sub_eq_add_neg] using h
  have hmem : Measurable (fun (ω : GaussianNoiseSample) => ω r - ω q) :=
    ((measurable_pi_apply r).sub (measurable_pi_apply q)).mono le_eventuallyMeasurableSpace le_rfl
  have hnorm : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v.toNNReal) = v := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v.toNNReal)
    rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) (gaussianReal 0 v.toNNReal) from
      measurable_id.aemeasurable), integral_id_gaussianReal,
      Real.coe_toNNReal _ hv] at h
    simpa only [sub_zero] using h
  calc
    _ = ∫ x : ℝ, x ^ 2 ∂gaussianNoiseMeasure.map (fun ω => ω r - ω q) :=
      (integral_map hmem.aemeasurable ((measurable_id.pow_const 2).aestronglyMeasurable)).symm
    _ = _ := by rw [hmap, hnorm]

/-- The part of a rectangle after a deterministic time, using an empty
time interval if that time is already past its end. -/
def Rectangle.after (r : Rectangle) (s : ℝ) : Rectangle :=
  { r with
    start := max r.start s
    stop := max r.stop s
    nonneg_start := r.nonneg_start.trans (le_max_left _ _)
    start_le_stop := max_le_max_right _ r.start_le_stop }

theorem Rectangle.after_region_subset (r : Rectangle) (s : ℝ) :
    (r.after s).region ⊆ r.region := by
  intro z hz
  have h : max r.start s < z.1 ∧ z.1 ≤ max r.stop s := hz.1
  refine ⟨⟨(le_max_left _ _).trans_lt h.1, ?_⟩, hz.2⟩
  rcases le_total s r.stop with hs | hs
  · simpa only [max_eq_left hs] using h.2
  · exact (h.1.not_ge (h.2.trans (by rw [max_eq_right hs]; exact le_max_right _ _))).elim

theorem integral_sq_gaussianNoiseMeasure_after_le (r : Rectangle) {t s : ℝ}
    (hts : t ≤ s) (hr : t ≤ r.start) :
    (∫ ω, (ω (r.after s) - ω r) ^ 2 ∂gaussianNoiseMeasure) ≤
      (s - t) * (volume r.spatial).toReal := by
  have heq : (fun ω : GaussianNoiseSample => (ω (r.after s) - ω r) ^ 2) =
      fun ω => (ω r - ω (r.after s)) ^ 2 := funext fun _ => sub_sq_comm _ _
  rw [heq, integral_sq_gaussianNoiseMeasure_difference r (r.after s) (r.after_region_subset s),
    r.intensity_region, (r.after s).intensity_region]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr r.start_le_stop), Rectangle.after]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le_max_right s r.start_le_stop))]
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  by_cases h : s ≤ r.start
  · rw [max_eq_left h, max_eq_left (h.trans r.start_le_stop), sub_self]
    exact sub_nonneg.mpr hts
  · rw [max_eq_right (le_of_not_ge h)]
    have hbound := le_max_left r.stop s
    linarith

theorem measurable_gaussianNoise_eval (r : Rectangle) :
    Measurable (fun (ω : GaussianNoiseSample) => ω r) :=
  (measurable_gaussianNoiseBasis_eval r.stop r le_rfl).mono (gaussianNoiseBasis.filtration.le _) le_rfl

private theorem memLp_gaussianNoise_eval (r : Rectangle) :
    MemLp (fun (ω : GaussianNoiseSample) => ω r) 2 gaussianNoiseMeasure := by
  have h := map_gaussianNoiseMeasure_sum 1 (fun _ => r) (fun _ => 1)
  simp only [Fin.sum_univ_one, one_mul] at h
  have hLp : MemLp id 2 (gaussianNoiseMeasure.map (fun ω => ω r)) := by
    rw [h]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_gaussianNoise_eval r).aemeasurable).mp hLp

/-- Geometrically clipping the left endpoint to a strictly later time
converges almost surely back to the original future coordinate. -/
theorem ae_tendsto_gaussianNoise_after (r : Rectangle) {t : ℝ} (hr : t ≤ r.start) :
    ∀ᵐ ω ∂gaussianNoiseMeasure, Tendsto (fun n : ℕ => ω (r.after (t + (1 / 2 : ℝ) ^ n)))
      atTop (𝓝 (ω r)) := by
  let D (n : ℕ) (ω : GaussianNoiseSample) := (ω (r.after (t + (1 / 2 : ℝ) ^ n)) - ω r) ^ 2
  let v := (volume r.spatial).toReal
  have hDn (n : ℕ) (ω : GaussianNoiseSample) : 0 ≤ D n ω := sq_nonneg _
  have hD (n : ℕ) : Measurable (D n) :=
    ((measurable_gaussianNoise_eval (r.after (t + (1 / 2 : ℝ) ^ n))).sub
      (measurable_gaussianNoise_eval r)).pow_const 2
  have hbound (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (D n ω) ∂gaussianNoiseMeasure) ≤
      ENNReal.ofReal v * (2⁻¹ : ℝ≥0∞) ^ n := by
    have hi : Integrable (D n) gaussianNoiseMeasure :=
      ((memLp_gaussianNoise_eval _).sub (memLp_gaussianNoise_eval r)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _))]
    have h := ENNReal.ofReal_le_ofReal
      (integral_sq_gaussianNoiseMeasure_after_le r (s := t + (1 / 2 : ℝ) ^ n)
        (le_add_of_nonneg_right (by positivity)) hr)
    rwa [add_sub_cancel_left, mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num] at h
  have hsum : (∫⁻ ω, ∑' n, ENNReal.ofReal (D n ω) ∂gaussianNoiseMeasure) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hD n).ennreal_ofReal.aemeasurable)]
    exact ((ENNReal.tsum_le_tsum hbound).trans_lt (by
      simpa [ENNReal.tsum_mul_left] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by norm_num : (2 : ℝ≥0∞) < ∞))).ne
  have hAE (n : ℕ) := (hD n).ennreal_ofReal.aemeasurable (μ := gaussianNoiseMeasure)
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hAE) hsum] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hd := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hd' : Tendsto (fun n => D n ω) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hDn _ _), ENNReal.toReal_zero] using hd
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [D, Real.dist_eq, Real.sqrt_sq_eq_abs] using hd'.sqrt

end SBM

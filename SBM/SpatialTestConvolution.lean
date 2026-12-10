import SBM.CompactSmoothTest
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology

namespace SBM

/-- Spatial convolution of a field with a deterministic test kernel. -/
noncomputable def spatialTestConvolution (u : ℝ → ℝ → ℝ) (θ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, θ (x - y) * u t y

theorem spatialTestConvolution_eq_shift (u : ℝ → ℝ → ℝ) {θ : ℝ → ℝ}
    (hθ : Continuous θ) {t : ℝ} (hu : Continuous (u t)) (x : ℝ) :
    spatialTestConvolution u θ t x = ∫ y, θ y * u t (x - y) := by
  let f (y : ℝ) := θ y * u t (x - y)
  have hf : Continuous f := hθ.mul (hu.comp (continuous_const.sub continuous_id))
  have hMP := (volume : Measure ℝ).measurePreserving_sub_left x
  have h := integral_map hMP.measurable.aemeasurable
    (μ := (volume : Measure ℝ)) (f := f) (by rw [hMP.map_eq]; exact hf.aestronglyMeasurable)
  rw [hMP.map_eq] at h
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h.symm
  change θ (x - y) * u t y = θ (x - y) * u t (x - (x - y))
  rw [sub_sub_cancel]

theorem continuous_spatialTestConvolution {u : ℝ → ℝ → ℝ} {θ : ℝ → ℝ}
    (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hθ : Continuous θ) (hi : Integrable θ) {M : ℝ} (hB : ∀ t x, |u t x| ≤ M) :
    Continuous (fun p : ℝ × ℝ => spatialTestConvolution u θ p.1 p.2) := by
  have ht (t : ℝ) : Continuous (u t) := hu.comp (continuous_const.prodMk continuous_id)
  simp_rw [spatialTestConvolution_eq_shift u hθ (ht _)]
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_integral_filter_of_dominated_convergence (fun y => |θ y| * M)
  · exact Eventually.of_forall fun q => (hθ.mul
      ((ht q.1).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun q => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _ _) (abs_nonneg _)
  · exact hi.abs.mul_const M
  · exact ae_of_all _ fun y => by
      have h : Continuous (fun q : ℝ × ℝ => u q.1 (q.2 - y)) :=
        hu.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
      exact (continuous_const.mul h : Continuous (fun q => θ y * u q.1 (q.2 - y))).tendsto p

theorem abs_spatialTestConvolution_le {u : ℝ → ℝ → ℝ} {θ : ℝ → ℝ}
    (hθ : Continuous θ) (hi : Integrable θ) {t x M : ℝ} (hu : Continuous (u t))
    (hB : ∀ y, |u t y| ≤ M) :
    |spatialTestConvolution u θ t x| ≤ (∫ y, |θ y|) * M := by
  rw [spatialTestConvolution_eq_shift u hθ hu, ← Real.norm_eq_abs, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.abs.mul_const M) (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _))

set_option maxHeartbeats 800000 in
theorem hasDerivAt_spatialTestConvolution {u : ℝ → ℝ → ℝ} {θ θ' : ℝ → ℝ}
    {t : ℝ} (hu : Continuous (u t)) {M : ℝ} (hB : ∀ y, |u t y| ≤ M)
    (hθ : Continuous θ) (hθ' : Continuous θ') (hd : ∀ x, HasDerivAt θ (θ' x) x)
    (hs : HasCompactSupport θ) (hs' : HasCompactSupport θ') (x : ℝ) :
    HasDerivAt (spatialTestConvolution u θ t) (spatialTestConvolution u θ' t x) x := by
  obtain ⟨R, hR⟩ := (hs.union hs').isBounded.subset_closedBall (0 : ℝ)
  have hsupp : tsupport θ ∪ tsupport θ' ⊆ Icc (-max R 0) (max R 0) := by
    intro y hy
    have h := (Metric.closedBall_subset_closedBall (le_max_left R 0)) (hR hy)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    exact abs_le.mp h
  let S := max R 0
  let A := Icc (x - S - 1) (x + S + 1)
  obtain ⟨D, hD⟩ := (hs'.image hθ'.abs).bddAbove
  have hD' (y : ℝ) : |θ' y| ≤ max D 0 := by
    by_cases hy : y ∈ tsupport θ'
    · exact (hD (mem_image_of_mem _ hy)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
      exact le_max_right _ _
  have hz (r : ℝ) (hr : r ∈ Metric.ball x 1) (y : ℝ) (hy : y ∉ A) :
      r - y ∉ tsupport θ ∪ tsupport θ' := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    intro h
    have hh := hsupp h
    exact hy ⟨by dsimp [S]; linarith [hr.1, hh.2], by dsimp [S]; linarith [hr.2, hh.1]⟩
  let bound (y : ℝ) := A.indicator (fun _ => max D 0 * M) y
  have hm (r : ℝ) : Continuous (fun y => θ (r - y) * u t y) :=
    (hθ.comp (continuous_const.sub continuous_id)).mul hu
  have hx : x ∈ Metric.ball x (1 : ℝ) := Metric.mem_ball_self zero_lt_one
  have hI : Integrable (fun y => θ (x - y) * u t y) := by
    have hi : IntegrableOn (fun y => θ (x - y) * u t y) A :=
      (hm x).integrableOn_Icc
    apply (integrable_indicator_iff measurableSet_Icc).mpr hi |>.congr
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
      · change A.indicator (fun y => θ (x - y) * u t y) y = θ (x - y) * u t y
        rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport
          (fun h => hz x hx y hy (Or.inl h)), zero_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => θ (r - y) * u t y) (F' := fun r y => θ' (r - y) * u t y) (bound := bound)
    (show (0 : ℝ) < 1 from zero_lt_one) (Eventually.of_forall fun r => (hm r).aestronglyMeasurable)
    hI ((hθ'.comp (continuous_const.sub continuous_id)).mul hu).aestronglyMeasurable
    ?_ ?_ ?_).2
  · exact ae_of_all _ fun y r hr => by
      by_cases hy : y ∈ A
      · rw [Real.norm_eq_abs, abs_mul, show bound y = max D 0 * M from indicator_of_mem hy _]
        exact mul_le_mul (hD' _) (hB _) (abs_nonneg _) (le_max_right _ _)
      · change ‖θ' (r - y) * u t y‖ ≤ bound y
        rw [show bound y = 0 from indicator_of_notMem hy _, image_eq_zero_of_notMem_tsupport
          (fun h => hz r hr y hy (Or.inr h)), zero_mul, norm_zero]
  · exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  · exact ae_of_all _ fun y r _ => by
      have he := (hd (r - y)).comp r ((hasDerivAt_id r).sub_const y)
      simpa only [id_eq, mul_one] using he.mul_const (u t y)

end SBM

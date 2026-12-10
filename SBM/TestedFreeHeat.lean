import SBM.FreeHeatTestIntegral
import SBM.HeatFlowMass

open MeasureTheory Set Filter

namespace SBM

private theorem tested_heatFlow_symm {f φ : ℝ → ℝ} (hf : Measurable f) (hI : Integrable f)
    (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (t : ℝ) :
    (∫ x, φ x * heatFlow f t x) = ∫ y, heatFlow φ t y * f y := by
  by_cases ht : 0 < t
  · let K (a : ℝ × ℝ) := (heatKernel t (a.2 - a.1) * φ a.2) * f a.1
    have hK : Measurable K :=
      (((continuous_heatKernel ht).comp (continuous_snd.sub continuous_fst)).measurable.mul
        (hφ.comp measurable_snd)).mul (hf.comp measurable_fst)
    have hki (y : ℝ) : Integrable (fun x => heatKernel t (x - y)) := by
      simpa only [show ∀ x : ℝ, x - y = -(y - x) by intro x; ring, heatKernel_neg] using integrable_heatKernel_sub ht y
    have hk₁ (y : ℝ) : (∫ x, heatKernel t (x - y)) = 1 := by
      simpa only [show ∀ x : ℝ, x - y = -(y - x) by intro x; ring, heatKernel_neg] using integral_heatKernel_sub ht y
    have hbound (y x : ℝ) : ‖K (y, x)‖ ≤ B * |f y| * heatKernel t (x - y) := by
      rw [Real.norm_eq_abs]
      calc
        _ = |φ x| * |f y| * heatKernel t (x - y) := by
          simp only [K, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
          (heatKernel_nonneg _ _)
    have hSlice (y : ℝ) : Integrable (fun x => K (y, x)) :=
      ((hki y).const_mul (B * |f y|)).mono' (hK.comp ((measurable_const (a := y)).prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ (hbound y))
    have hInt : Integrable K ((volume : Measure ℝ).prod volume) := by
      refine (integrable_prod_iff hK.aestronglyMeasurable).2 ⟨ae_of_all _ hSlice, ?_⟩
      apply (hI.abs.const_mul B).mono' hK.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc
        _ ≤ ∫ x, B * |f y| * heatKernel t (x - y) :=
          integral_mono (hSlice y).norm ((hki y).const_mul _) (hbound y)
        _ = _ := by rw [integral_const_mul, hk₁, mul_one]
    have hsym (x y : ℝ) : heatKernel t (x - y) = heatKernel t (y - x) := by
      rw [show x - y = -(y - x) by ring, heatKernel_neg]
    calc
      _ = ∫ x : ℝ, ∫ y : ℝ, K (y, x) := by
        simp only [K, heatFlow, if_pos ht, ← integral_const_mul]
        congr 1
        funext x
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change φ x * (heatKernel t (x - y) * f y) = heatKernel t (x - y) * φ x * f y
          ring
      _ = ∫ y : ℝ, ∫ x : ℝ, K (y, x) := (integral_prod_symm _ hInt).symm.trans (integral_prod _ hInt)
      _ = _ := by simp only [K, integral_mul_const, heatFlow, if_pos ht]; simp_rw [hsym]
  · simp [heatFlow, ht]

/-- A bounded measurable spatial test is integrable against the free
heat evolution of integrable data. -/
theorem integrable_testedFreeHeat {f φ : ℝ → ℝ} (hI : Integrable f) (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (t : ℝ) : Integrable (fun x => φ x * heatFlow f t x) := by
  have h := integrable_heatFlow_L1 hI t
  apply (h.abs.const_mul B).mono' (hφ.aestronglyMeasurable.mul h.aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖φ x * heatFlow f t x‖ ≤ B * |heatFlow f t x|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)

/-- The tested deterministic initial heat flow is time integrable on
finite intervals. -/
theorem intervalIntegrable_testedFreeHeat {f φ : ℝ → ℝ} (hf : Measurable f) (hI : Integrable f)
    (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => ∫ x, φ x * heatFlow f s x) volume 0 t := by
  simp_rw [tested_heatFlow_symm hf hI hφ hB]
  have hm : Measurable (fun a : ℝ × ℝ => heatFlow φ a.1 a.2 * f a.2) :=
    (measurable_heatFlow_pair hφ).mul (hf.comp measurable_snd)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 t)) := ⟨by simp [Real.volume_Ioc]⟩
  apply (integrable_const (B * ∫ x, |f x|)).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  apply ae_of_all
  intro s
  rw [Real.norm_eq_abs, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hI.abs.const_mul B)
  exact ae_of_all _ fun x => by
    change |heatFlow φ s x * f x| ≤ B * |f x|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_heatFlow_le hφ hB s x) (abs_nonneg _)

/-- The initial condition contribution satisfies the integrated tested
heat equation. -/
theorem testedFreeHeat_eq_initial_add_generator {f φ : ℝ → ℝ} (hf : Measurable f) (hI : Integrable f)
    (hφ : ContDiff ℝ 2 φ) {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, φ x * heatFlow f t x) = (∫ x, φ x * f x) +
      (1 / 2) * ∫ s in 0..t, ∫ x, deriv (deriv φ) x * heatFlow f s x := by
  let ψ := deriv (deriv φ)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let K (a : ℝ × ℝ) := (heatFlow ψ a.1 a.2 / 2) * f a.2
  have hψ : Measurable ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
  have hKi : Integrable K (μ.prod volume) := by
    letI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    refine ((integrable_const (1 : ℝ)).mul_prod (hI.abs.const_mul (E / 2))).mono'
      (((measurable_heatFlow_pair hψ).div_const 2).mul (hf.comp measurable_snd)).aestronglyMeasurable ?_
    apply ae_of_all
    intro a
    change |heatFlow ψ a.1 a.2 / 2 * f a.2| ≤ 1 * ((E / 2) * |f a.2|)
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (abs_heatFlow_le hψ hE a.1 a.2) (by norm_num)) (abs_nonneg _)
  have hIφ : Integrable (fun x => φ x * f x) := by
    refine (hI.abs.const_mul B).mono' (hφ.continuous.measurable.mul hf).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
  rw [tested_heatFlow_symm hf hI hφ.continuous.measurable hB]
  have h (x : ℝ) : heatFlow φ t x * f x = φ x * f x + ∫ s, K (s, x) ∂μ := by
    rw [heatFlow_eq_add_integral_generator hφ hB hD hE ht x, add_mul,
      intervalIntegral.integral_of_le ht, ← integral_mul_const]
  simp_rw [h]
  rw [integral_add hIφ hKi.integral_prod_right, ← integral_prod_symm _ hKi, integral_prod _ hKi,
    intervalIntegral.integral_of_le ht, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    change (∫ x, K (s, x)) = (1 / 2) * ∫ x, ψ x * heatFlow f s x
    rw [tested_heatFlow_symm hf hI hψ hE s, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by unfold K; ring

end SBM

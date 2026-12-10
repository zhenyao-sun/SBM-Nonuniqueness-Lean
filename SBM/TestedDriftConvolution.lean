import SBM.WalshTestedHeat
import SBM.PointMassHeatRestart
import SBM.PredictableDuhamel

open MeasureTheory Set Filter

namespace SBM

private theorem integrable_spatial_convolutionKernel (t : ℝ) (p : SpaceTime) :
    Integrable (fun x => convolutionKernel t x p) := by
  by_cases hp : 0 < p.1 ∧ p.1 < t
  · simpa only [convolutionKernel, if_pos hp,
      show ∀ x : ℝ, x - p.2 = -(p.2 - x) by intro x; ring, heatKernel_neg] using
      integrable_heatKernel_sub (sub_pos.mpr hp.2) p.2
  · simp [convolutionKernel, hp]

private theorem integral_spatial_convolutionKernel_le_one (t : ℝ) (p : SpaceTime) :
    (∫ x, convolutionKernel t x p) ≤ 1 := by
  by_cases hp : 0 < p.1 ∧ p.1 < t
  · have he : (∫ x, convolutionKernel t x p) = 1 := by
      simpa only [convolutionKernel, if_pos hp,
        show ∀ x : ℝ, x - p.2 = -(p.2 - x) by intro x; ring, heatKernel_neg] using
        integral_heatKernel_sub (sub_pos.mpr hp.2) p.2
    exact he.le
  · simp [convolutionKernel, hp]

private theorem testedDriftConvolution_integrable_eq_kernel {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (t : ℝ)
    {D : SpaceTime → ℝ} (hD : Measurable D) (hI : Integrable D intensity) :
    Integrable (fun x => φ x * ∫ p, convolutionKernel t x p * D p ∂intensity) ∧
      (∫ x, φ x * ∫ p, convolutionKernel t x p * D p ∂intensity) =
        ∫ p, testedHeatKernel φ t p * D p ∂intensity := by
  let K (a : SpaceTime × ℝ) := (φ a.2 * convolutionKernel t a.2 a.1) * D a.1
  have hK : Measurable K := by
    have hK₀ : Measurable (fun a : SpaceTime × ℝ => convolutionKernel t a.2 a.1) := by
      have hm : Measurable (fun a : SpaceTime × ℝ => (t - a.1.1, a.2 - a.1.2)) := by fun_prop
      exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst.fst).inter
        (measurableSet_lt measurable_fst.fst measurable_const))
        (measurable_heatKernel_parameters.comp hm) measurable_const
    exact ((hφ.comp measurable_snd).mul hK₀).mul (hD.comp measurable_fst)
  have hB₀ := (abs_nonneg (φ 0)).trans (hB 0)
  have hpair (p : SpaceTime) (x : ℝ) : ‖K (p, x)‖ ≤ B * |D p| * convolutionKernel t x p := by
    rw [Real.norm_eq_abs]
    calc
      _ = |φ x| * |D p| * convolutionKernel t x p := by
        simp only [K, abs_mul, abs_of_nonneg (convolutionKernel_nonneg t x p)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)) (convolutionKernel_nonneg t x p)
  have hJ (p : SpaceTime) : Integrable (fun x => K (p, x)) :=
    ((integrable_spatial_convolutionKernel t p).const_mul (B * |D p|)).mono'
      ((hK.comp ((measurable_const (a := p)).prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ (hpair p))
  have hKer : Integrable K (intensity.prod volume) := by
    refine (integrable_prod_iff hK.aestronglyMeasurable).2 ⟨ae_of_all _ hJ, ?_⟩
    apply (hI.abs.const_mul B).mono' hK.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ x, B * |D p| * convolutionKernel t x p :=
        integral_mono (hJ p).norm ((integrable_spatial_convolutionKernel t p).const_mul _) (hpair p)
      _ ≤ _ := by
        rw [integral_const_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (integral_spatial_convolutionKernel_le_one t p)
          (mul_nonneg hB₀ (abs_nonneg _))
  refine ⟨?_, ?_⟩
  · simpa only [K, mul_assoc, integral_const_mul] using hKer.integral_prod_right
  calc
    _ = ∫ x : ℝ, ∫ p, K (p, x) ∂intensity := by simp only [K, mul_assoc, integral_const_mul]
    _ = ∫ p, (∫ x : ℝ, K (p, x)) ∂intensity := (integral_prod_symm _ hKer).symm.trans (integral_prod _ hKer)
    _ = _ := by simp only [K, integral_mul_const, integral_mul_convolutionKernel_eq_testedHeatKernel]

/-- The spatial pairing of a bounded test and an integrable source's
deterministic heat convolution is integrable. -/
theorem integrable_testedDriftConvolution {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (t : ℝ)
    {D : SpaceTime → ℝ} (hD : Measurable D) (hI : Integrable D intensity) :
    Integrable (fun x => φ x * ∫ p, convolutionKernel t x p * D p ∂intensity) :=
  (testedDriftConvolution_integrable_eq_kernel hφ hB t hD hI).1

/-- Spatial testing commutes with deterministic convolution for an
integrable source and bounded measurable test. -/
theorem testedDriftConvolution_eq_kernel {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (t : ℝ)
    {D : SpaceTime → ℝ} (hD : Measurable D) (hI : Integrable D intensity) :
    (∫ x, φ x * ∫ p, convolutionKernel t x p * D p ∂intensity) =
      ∫ p, testedHeatKernel φ t p * D p ∂intensity :=
  (testedDriftConvolution_integrable_eq_kernel hφ hB t hD hI).2

/-- The tested deterministic convolution is time integrable on every
finite horizon when its source is integrable. -/
theorem intervalIntegrable_testedDriftConvolution {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) {t : ℝ} (ht : 0 ≤ t)
    {D : SpaceTime → ℝ} (hD : Measurable D) (hI : Integrable D intensity) :
    IntervalIntegrable (fun s => ∫ x, φ x * ∫ p, convolutionKernel s x p * D p ∂intensity) volume 0 t := by
  simp_rw [testedDriftConvolution_eq_kernel hφ hB _ hD hI]
  have hm : Measurable (fun a : ℝ × SpaceTime => testedHeatKernel φ a.1 a.2 * D a.2) :=
    (measurable_testedHeatKernel_joint hφ).mul (hD.comp measurable_snd)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 t)) := ⟨by simp [Real.volume_Ioc]⟩
  apply (integrable_const (B * ∫ p, |D p| ∂intensity)).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  apply ae_of_all
  intro s
  rw [Real.norm_eq_abs, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hI.abs.const_mul B)
  apply ae_of_all
  intro p
  change |testedHeatKernel φ s p * D p| ≤ B * |D p|
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases hp : 0 < p.1 ∧ p.1 < s
  · simpa only [testedHeatKernel, if_pos hp] using abs_heatFlow_le hφ hB (s - p.1) p.2
  · simpa only [testedHeatKernel, if_neg hp, abs_zero] using (abs_nonneg (φ 0)).trans (hB 0)

set_option maxHeartbeats 850000 in
/-- The deterministic source contribution satisfies the weak heat
identity with the directly tested accumulated source. -/
theorem testedDriftConvolution_eq_source_add_generator {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 ≤ t)
    {q : SpaceTime → ℝ} (hq : Measurable q) (hI : Integrable q intensity) :
    let Z (s x : ℝ) := ∫ p, convolutionKernel s x p * q p ∂intensity
    (∫ x, φ x * Z t x) =
      (∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * q p ∂intensity) +
      (1 / 2) * ∫ s in 0..t, ∫ x, deriv (deriv φ) x * Z s x := by
  intro Z
  let ψ := deriv (deriv φ)
  have hψ : Measurable ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
  have hE₀ : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let L (p : SpaceTime) : ℝ := if 0 < p.1 ∧ p.1 < t then φ p.2 else 0
  let K (a : ℝ × SpaceTime) : ℝ := (testedHeatKernel ψ a.1 a.2 / 2) * q a.2
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hK : Measurable K := by
    have hm : Measurable (fun a : ℝ × SpaceTime => (a.1 - a.2.1, a.2.2)) := by fun_prop
    have hs : Measurable (fun a : ℝ × SpaceTime => testedHeatKernel ψ a.1 a.2) :=
      Measurable.ite ((measurableSet_lt measurable_const measurable_snd.fst).inter
        (measurableSet_lt measurable_snd.fst measurable_fst))
        ((measurable_heatFlow_pair hψ).comp hm) measurable_const
    exact (hs.div_const 2).mul (hq.comp measurable_snd)
  have hLi : Integrable (fun p => L p * q p) intensity := by
    have hm : Measurable L := Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)) (hφ.continuous.measurable.comp measurable_snd) measurable_const
    refine (hI.abs.const_mul B).mono' (hm.mul hq).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · simpa only [L, if_pos hp] using hB p.2
    · simpa only [L, if_neg hp, abs_zero] using hB₀
  have hKbound (z : ℝ × SpaceTime) : ‖K z‖ ≤ (E / 2) * |q z.2| := by
    rw [Real.norm_eq_abs, show K z = (testedHeatKernel ψ z.1 z.2 / 2) * q z.2 from rfl,
      abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    by_cases hz : 0 < z.2.1 ∧ z.2.1 < z.1
    · simpa only [testedHeatKernel, if_pos hz] using abs_heatFlow_le hψ hE (z.1 - z.2.1) z.2.2
    · simpa only [testedHeatKernel, if_neg hz, abs_zero] using hE₀
  have hKi : Integrable K (μ.prod intensity) := by
    letI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    refine ((integrable_const (1 : ℝ)).mul_prod (hI.abs.const_mul (E / 2))).mono' hK.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by simpa only [one_mul] using hKbound z
  have hA (p : SpaceTime) : testedHeatKernel φ t p * q p = L p * q p + ∫ s, K (s, p) ∂μ := by
    rw [testedHeatKernel_eq_test_add_integral_generator hφ hB hD hE ht p, add_mul,
      intervalIntegral.integral_of_le ht, ← integral_mul_const]
  change (∫ x, φ x * Z t x) = (∫ p, L p * q p ∂intensity) + _
  rw [testedDriftConvolution_eq_kernel hφ.continuous.measurable hB t hq hI]
  simp_rw [hA]
  rw [integral_add hLi hKi.integral_prod_right]
  rw [← integral_prod_symm _ hKi, integral_prod _ hKi, intervalIntegral.integral_of_le ht, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    change (∫ p, K (s, p) ∂intensity) = (1 / 2) * ∫ x, ψ x * ∫ p,
      convolutionKernel s x p * q p ∂intensity
    rw [testedDriftConvolution_eq_kernel hψ hE s hq hI, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by unfold K; ring

end SBM

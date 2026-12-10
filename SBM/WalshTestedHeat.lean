import SBM.WalshSemigroup
import SBM.HeatFlowMass
import SBM.FreeHeatTestIntegral

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

/-- A deterministic Borel weight vanishing at nonpositive times is
measurable for the stochastic predictable sigma algebra. -/
theorem StochasticBasis.predictable_of_deterministic_weight (F : StochasticBasis Ω P)
    {w : SpaceTime → ℝ} (hw : Measurable w) (hzero : ∀ p, p.1 ≤ 0 → w p = 0) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => w z.2) := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  intro B hB
  let S : Set (Ω × SpaceTime) := {z | 0 < z.2.1}
  have hS : MeasurableSet S := by
    simpa only [S, mem_univ, and_true] using F.predictable_spaceTime (B := univ) MeasurableSet.univ
  have heq : (fun z : Ω × SpaceTime => w z.2) ⁻¹' B =
      {z | 0 < z.2.1 ∧ z.2 ∈ w ⁻¹' B} ∪ (if (0 : ℝ) ∈ B then Sᶜ else ∅) := by
    ext z
    by_cases hz : 0 < z.2.1
    · by_cases hB₀ : (0 : ℝ) ∈ B <;> simp [S, hz, hB₀]
    · by_cases hB₀ : (0 : ℝ) ∈ B <;> simp [S, hz, hB₀, hzero z.2 (le_of_not_gt hz)]
  rw [heq]
  apply (F.predictable_spaceTime (hw hB)).union
  split
  · exact hS.compl
  · exact MeasurableSet.empty

/-- The deterministic heat kernel integrated against a spatial test. -/
noncomputable def testedHeatKernel (φ : ℝ → ℝ) (t : ℝ) (p : SpaceTime) : ℝ :=
  if 0 < p.1 ∧ p.1 < t then heatFlow φ (t - p.1) p.2 else 0

theorem measurable_testedHeatKernel {φ : ℝ → ℝ} (hφ : Measurable φ) (t : ℝ) :
    Measurable (testedHeatKernel φ t) := by
  have h : Measurable (fun p : SpaceTime => (t - p.1, p.2)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_snd
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const))
    ((measurable_heatFlow_pair hφ).comp h) measurable_const

theorem measurable_testedHeatKernel_joint {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun a : ℝ × SpaceTime => testedHeatKernel φ a.1 a.2) := by
  have h : Measurable (fun a : ℝ × SpaceTime => (a.1 - a.2.1, a.2.2)) := by fun_prop
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_lt measurable_snd.fst measurable_fst))
    ((measurable_heatFlow_pair hφ).comp h) measurable_const

theorem integral_mul_convolutionKernel_eq_testedHeatKernel
    (φ : ℝ → ℝ) (t : ℝ) (p : SpaceTime) :
    (∫ x, φ x * convolutionKernel t x p) = testedHeatKernel φ t p := by
  by_cases hp : 0 < p.1 ∧ p.1 < t
  · simp only [convolutionKernel, testedHeatKernel, if_pos hp, heatFlow, if_pos (sub_pos.mpr hp.2)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change φ x * heatKernel (t - p.1) (x - p.2) = heatKernel (t - p.1) (p.2 - x) * φ x
      rw [mul_comm, show x - p.2 = -(p.2 - x) by ring, heatKernel_neg]
  · simp [testedHeatKernel, convolutionKernel, hp]

/-- The kernel form of the tested free heat identity. A positive-time
noise point contributes the original test plus its integrated generator. -/
theorem testedHeatKernel_eq_test_add_integral_generator {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M D E : ℝ} (hM : ∀ x, |φ x| ≤ M) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 ≤ t) (p : SpaceTime) :
    testedHeatKernel φ t p = (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) +
      ∫ s in 0..t, testedHeatKernel (deriv (deriv φ)) s p / 2 := by
  let ψ := deriv (deriv φ)
  let G (s : ℝ) := testedHeatKernel ψ s p / 2
  by_cases hp : 0 < p.1 ∧ p.1 < t
  · have hψ : Continuous ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2
    have hGm : Measurable G := by
      have he : G = (fun s => if p.1 < s then heatFlow ψ (s - p.1) p.2 / 2 else 0) := by
        funext s
        by_cases hs : p.1 < s <;> simp [G, testedHeatKernel, hp.1, hs]
      rw [he]
      have hm : Measurable (fun s : ℝ => (s - p.1, p.2)) := by fun_prop
      exact Measurable.ite (measurableSet_Ioi (a := p.1))
        (((measurable_heatFlow_pair hψ.measurable).comp hm).div_const 2) measurable_const
    have hGb (s : ℝ) : |G s| ≤ E / 2 := by
      have hE₀ := (abs_nonneg _).trans (hE 0)
      by_cases hs : p.1 < s
      · have hpos : 0 < p.1 ∧ p.1 < s := ⟨hp.1, hs⟩
        simpa only [G, testedHeatKernel, if_pos hpos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
          div_le_div_of_nonneg_right (abs_heatFlow_le hψ.measurable hE (s - p.1) p.2) (by norm_num : (0 : ℝ) ≤ 2)
      · simpa [G, testedHeatKernel, hs] using div_nonneg hE₀ (by norm_num : (0 : ℝ) ≤ 2)
    have hGi (a b : ℝ) : IntervalIntegrable G volume a b := by
      letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) := ⟨by simp [uIoc, Real.volume_Ioc]⟩
      apply (intervalIntegrable_iff).2
      exact (integrable_const (E / 2)).mono' hGm.aestronglyMeasurable
        (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs] using hGb s)
    have hzero : ∫ s in 0..p.1, G s = 0 := by
      rw [intervalIntegral.integral_of_le hp.1.le]
      refine setIntegral_eq_zero_of_forall_eq_zero ?_
      intro s hs
      simp [G, testedHeatKernel, hs.2.not_gt]
    have hpart : (∫ s in p.1..t, G s) = ∫ v in 0..(t - p.1), heatFlow ψ v p.2 / 2 := by
      calc
        _ = ∫ s in p.1..t, heatFlow ψ (s - p.1) p.2 / 2 := by
          rw [intervalIntegral.integral_of_le hp.2.le, intervalIntegral.integral_of_le hp.2.le]
          exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => by simp [G, testedHeatKernel, hp.1, hs.1])
        _ = _ := by
          simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
            (a := p.1) (b := t) (f := fun v => heatFlow ψ v p.2 / 2) p.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hGi 0 p.1) (hGi p.1 t)
    rw [hzero, zero_add, hpart] at hsplit
    change testedHeatKernel φ t p = _ + ∫ s in 0..t, G s
    rw [testedHeatKernel, if_pos hp, if_pos hp, ← hsplit]
    exact heatFlow_eq_add_integral_generator hφ hM hD hE (sub_nonneg.mpr hp.2.le) p.2
  · have he (s : ℝ) (hs : s ∈ Icc 0 t) : G s = 0 := by
      have hn : ¬ (0 < p.1 ∧ p.1 < s) := fun h => hp ⟨h.1, h.2.trans_le hs.2⟩
      simp [G, testedHeatKernel, hn]
    have hzero : ∫ s in 0..t, G s = 0 := by
      calc
        _ = ∫ s in 0..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le ht]
          exact he
        _ = _ := by simp
    change testedHeatKernel φ t p = _ + ∫ s in 0..t, G s
    simp [testedHeatKernel, hp, hzero]

theorem integrable_sq_testedHeatKernel {φ : ℝ → ℝ} (hφ : Measurable φ) (hI : Integrable φ)
    {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (t : ℝ) :
    Integrable (fun p => testedHeatKernel φ t p ^ 2) intensity := by
  have hL1 (r : ℝ) : Integrable (fun x => (heatFlow φ (t - r) x) ^ 2) := by
    have h := integrable_heatFlow_L1 hI (t - r)
    have hφHeat : Measurable (heatFlow φ (t - r)) :=
      (measurable_heatFlow_pair hφ).comp ((measurable_const (a := t - r)).prodMk measurable_id)
    refine (h.abs.const_mul M).mono' (hφHeat.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (heatFlow φ (t - r) x), pow_two]
    exact mul_le_mul_of_nonneg_right (abs_heatFlow_le hφ hM (t - r) x) (abs_nonneg _)
  have hm : Measurable (fun p => testedHeatKernel φ t p ^ 2) := (measurable_testedHeatKernel hφ t).pow_const 2
  have hSlice (r : ℝ) : Integrable (fun x => testedHeatKernel φ t (r, x) ^ 2) := by
    by_cases hr : 0 < r ∧ r < t
    · simpa only [testedHeatKernel, if_pos hr] using hL1 r
    · simp [testedHeatKernel, hr]
  have hBound (r : ℝ) : (∫ x, ‖testedHeatKernel φ t (r, x) ^ 2‖) ≤
      (Ioo 0 t).indicator (fun _ => M * ∫ x, |φ x|) r := by
    by_cases hr : r ∈ Ioo 0 t
    · have hr' : 0 < r ∧ r < t := hr
      simp only [testedHeatKernel, if_pos hr', indicator_of_mem hr, Real.norm_of_nonneg (sq_nonneg _)]
      have hhi := (integrable_heatFlow_L1 hI (t - r)).abs.const_mul M
      calc
        _ ≤ ∫ x, M * |heatFlow φ (t - r) x| := integral_mono (hL1 r) hhi (fun x => by
          rw [← sq_abs (heatFlow φ (t - r) x), pow_two]
          exact mul_le_mul_of_nonneg_right (abs_heatFlow_le hφ hM (t - r) x) (abs_nonneg _))
        _ ≤ _ := by
          simpa only [integral_const_mul] using
            mul_le_mul_of_nonneg_left (integral_abs_heatFlow_le hI (t - r)) ((abs_nonneg (φ 0)).trans (hM 0))
    · simp [testedHeatKernel, show ¬(0 < r ∧ r < t) from hr, hr]
  have hB : Integrable ((Ioo 0 t).indicator (fun _ : ℝ => M * ∫ x, |φ x|)) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t)) := ⟨by simp [Real.volume_Ioo]⟩
    exact integrable_const _
  have hProd : Integrable (fun p => testedHeatKernel φ t p ^ 2) ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ hSlice, ?_⟩
    apply hB.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine ae_of_all _ fun r => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hBound r
  exact hProd.mono_measure Measure.restrict_le_self

variable [IsProbabilityMeasure P]

private noncomputable def PredictableL2.ofDeterministicWeight {w : SpaceTime → ℝ} (hw : Measurable w)
    (hzero : ∀ p, p.1 ≤ 0 → w p = 0) (hW : Integrable (fun p => w p ^ 2) intensity)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) : PredictableL2 F where
  val z := w z.2 * c z
  predictable := (F.predictable_of_deterministic_weight hw hzero).mul hc
  squareIntegrable := by
    have hm : Measurable (fun z : Ω × SpaceTime => w z.2 * c z) :=
      (hw.comp measurable_snd).mul (hc.mono F.predictable_le le_rfl)
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    simp_rw [mul_pow]
    exact (integral_noise_weight_mul_le _ (hw.pow_const 2) (fun _ => sq_nonneg _) hW
      (fun z => c z ^ 2) ((hc.mono F.predictable_le le_rfl).pow_const 2) (fun _ => sq_nonneg _) hi hb).1

/-- A predictably weighted heat kernel, using a uniform bound on the
coefficient's pointwise second moments. -/
noncomputable def PredictableL2.ofHeatWeight {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) : PredictableL2 F :=
  ofDeterministicWeight (measurable_convolutionKernel t x) (fun p hp => by simp [convolutionKernel, hp.not_gt])
    (integrable_sq_convolutionKernel ht x) c hc hi hb

/-- Walsh integrand for a spatially tested stochastic heat convolution. -/
noncomputable def PredictableL2.ofTestedHeat (φ : ℝ → ℝ) (hφ : Measurable φ) (hI : Integrable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (t : ℝ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) : PredictableL2 F :=
  ofDeterministicWeight (measurable_testedHeatKernel hφ t) (fun p hp => by simp [testedHeatKernel, hp.not_gt])
    (integrable_sq_testedHeatKernel hφ hI hB t) c hc hi hb

/-- Walsh integrand of the noise tested directly against a fixed spatial
function on one finite initial time interval. -/
noncomputable def PredictableL2.ofDirectSpatialTest (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hI : Integrable (fun x => φ x ^ 2)) (t : ℝ) (c : Ω × SpaceTime → ℝ)
    (hc : Measurable[F.predictable] c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) : PredictableL2 F := by
  let w (p : SpaceTime) := if 0 < p.1 ∧ p.1 < t then φ p.2 else 0
  have hw : Measurable w := Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)) (hφ.comp measurable_snd) measurable_const
  apply ofDeterministicWeight hw (fun p hp => by simp [w, hp.not_gt]) _ c hc hi hb
  have htI : Integrable ((Ioo 0 t).indicator (fun _ : ℝ => (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t)) := ⟨by simp [Real.volume_Ioo]⟩
    exact integrable_const _
  apply ((htI.mul_prod hI).mono_measure Measure.restrict_le_self).congr
  exact ae_of_all _ fun p => by
    by_cases hp : p.1 ∈ Ioo 0 t
    · have hp' : 0 < p.1 ∧ p.1 < t := hp
      simp [w, hp', hp]
    · simp [w, show ¬(0 < p.1 ∧ p.1 < t) from hp, hp]

/-- The explicit tested kernel implements spatial stochastic Fubini. -/
theorem WhiteNoise.integral_testedHeat (W : WhiteNoise F)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hI : Integrable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (g : ℝ → PredictableL2 F) (hg : ∀ x z, (g x).val z = convolutionKernel t x z.2 * c z) :
    W.walshIntegral.integral (PredictableL2.ofTestedHeat φ hφ.measurable hI hB t c hc hi hb) =
      ∫ x, φ x • W.walshIntegral.integral (g x) :=
  W.integral_weight_smul_walshConvolution c (hc.mono F.predictable_le le_rfl) hi hb ht hφ hI g hg _
    (fun z => congrArg (fun k => k * c z) (integral_mul_convolutionKernel_eq_testedHeatKernel φ t z.2).symm)

private theorem WhiteNoise.norm_walshConvolution_le (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (g : PredictableL2 F) (hg : ∀ z, g.val z = convolutionKernel t x z.2 * c z) :
    ‖W.walshIntegral.integral g‖ ≤ Real.sqrt (M * (Real.sqrt t / Real.sqrt Real.pi)) := by
  apply Real.le_sqrt_of_sq_le
  rw [← dist_zero_right, dist_sq_L2_eq_integral]
  have hnorm : (∫ ω, (W.walshIntegral.integral g ω - (0 : Lp ℝ 2 P) ω) ^ 2 ∂P) =
      ∫ ω, W.walshIntegral.integral g ω ^ 2 ∂P := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω, Pi.zero_apply, sub_zero]
  rw [hnorm, W.integral_sq_walshIntegral]
  simp_rw [hg, mul_pow]
  exact (integral_convolutionEnergy_le ht x (fun z => c z ^ 2) (hc.pow_const 2)
    (fun _ => sq_nonneg _) hi hb).2

/-- Integrated stochastic heat observations are continuous in time
as L² random variables for any bounded continuous integrable test. -/
theorem WhiteNoise.continuous_walshTestedHeat (W : WhiteNoise F)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hI : Integrable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (g : ℝ≥0 × ℝ → PredictableL2 F) (hg : ∀ p z, (g p).val z = convolutionKernel p.1 p.2 z.2 * c z) :
    Continuous (fun t : ℝ≥0 => W.walshIntegral.integral
      (PredictableL2.ofTestedHeat φ hφ.measurable hI hB t c hc hi hb)) := by
  have hc' := hc.mono F.predictable_le le_rfl
  have hCont := W.continuous_walshConvolution c hc' hM hi hb g hg
  have hEq (t : ℝ≥0) : W.walshIntegral.integral
      (PredictableL2.ofTestedHeat φ hφ.measurable hI hB t c hc hi hb) =
        ∫ x, φ x • W.walshIntegral.integral (g (t, x)) :=
    W.integral_testedHeat hφ hI hB t.coe_nonneg c hc hi hb (fun x => g (t, x)) (fun x z => hg (t, x) z)
  simp_rw [hEq]
  rw [continuous_iff_continuousAt]
  intro t
  let bound := Real.sqrt (M * (Real.sqrt (t + 1 : ℝ≥0) / Real.sqrt Real.pi))
  apply continuousAt_of_dominated (bound := fun x => |φ x| * bound)
  · apply Eventually.of_forall
    intro s
    exact (hφ.smul (hCont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [gt_mem_nhds (lt_add_of_pos_right t (by norm_num : (0 : ℝ≥0) < 1))] with s hs
    apply ae_of_all
    intro x
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (W.norm_walshConvolution_le c hc' hi hb s.coe_nonneg x (g (s, x)) (hg (s, x))).trans ?_
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hs.le)) (Real.sqrt_nonneg _)) hM)
  · exact hI.abs.mul_const bound
  · exact ae_of_all _ fun x => ((hCont.comp (continuous_id.prodMk continuous_const)).const_smul (φ x)).continuousAt

set_option maxHeartbeats 1200000 in
/-- The weak time identity for the tested stochastic convolution in L².
The test's heat evolution contributes exactly the directly tested
noise and the generator integrated in time. -/
theorem WhiteNoise.walshTestedHeat_eq_direct_add_generator (W : WhiteNoise F)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 ≤ t)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (g : ℝ≥0 × ℝ → PredictableL2 F) (hg : ∀ p z, (g p).val z = convolutionKernel p.1 p.2 z.2 * c z) :
    let test (s : ℝ) := PredictableL2.ofTestedHeat (deriv (deriv φ))
      (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
      hΔ hE s c hc hi hb
    W.walshIntegral.integral (PredictableL2.ofTestedHeat φ hφ.continuous.measurable hφ₁ hB t c hc hi hb) =
      W.walshIntegral.integral (PredictableL2.ofDirectSpatialTest φ hφ.continuous.measurable hφ₂ t c hc hi hb) +
      (1 / 2 : ℝ) • ∫ s in 0..t, W.walshIntegral.integral (test s) := by
  have hΔc : Continuous (deriv (deriv φ)) := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2
  let ψ := deriv (deriv φ)
  let test (s : ℝ) := PredictableL2.ofTestedHeat ψ hΔc.measurable hΔ hE s c hc hi hb
  let T := PredictableL2.ofTestedHeat φ hφ.continuous.measurable hφ₁ hB t c hc hi hb
  let N := PredictableL2.ofDirectSpatialTest φ hφ.continuous.measurable hφ₂ t c hc hi hb
  let H : PredictableL2 F :=
    { val := fun z => T.val z - N.val z
      predictable := T.predictable.sub N.predictable
      squareIntegrable := T.squareIntegrable.sub N.squareIntegrable }
  let G (s : ℝ) : PredictableL2 F :=
    { val := fun z => (1 / 2 : ℝ) * (test s).val z
      predictable := (test s).predictable.const_mul _
      squareIntegrable := (test s).squareIntegrable.const_mul _ }
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hCont := W.continuous_walshTestedHeat hΔc hΔ hE c hc hM hi hb g hg
  have hOn : ContinuousOn (fun s => W.walshIntegral.integral (test s)) (Icc 0 t) := by
    have h := (hCont.comp continuous_real_toNNReal).continuousOn (s := Icc 0 t)
    refine h.congr fun s hs => ?_
    change W.walshIntegral.integral (test s) = W.walshIntegral.integral (test s.toNNReal)
    rw [Real.coe_toNNReal _ hs.1]
  have hLin (s : ℝ) : W.walshIntegral.integral (G s) = (1 / 2 : ℝ) • W.walshIntegral.integral (test s) := by
    simpa only [zero_smul, add_zero] using
      W.walshIntegral.linear (1 / 2) 0 (test s) (test s) (G s) (ae_of_all _ fun z => by simp [G])
  have hCG : ContinuousOn (fun s => W.walshDomainElement (G s)) (Icc 0 t) := by
    apply W.walshLinearIsometry.isometry.comp_continuousOn_iff.mp
    change ContinuousOn (fun s => W.walshLinearIsometry (W.walshDomainElement (G s))) (Icc 0 t)
    simp_rw [W.walshLinearIsometry_domainElement, hLin]
    exact hOn.const_smul _
  have hGI : Integrable (fun s => W.walshDomainElement (G s)) μ :=
    (hCG.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let f (a : ℝ × (Ω × SpaceTime)) := (1 / 2 : ℝ) * testedHeatKernel ψ a.1 a.2.2 * c a.2
  have hf : Measurable f := by
    have hs : Measurable (fun a : ℝ × (Ω × SpaceTime) => testedHeatKernel ψ a.1 a.2.2) :=
      (measurable_testedHeatKernel_joint hΔc.measurable).comp (measurable_fst.prodMk measurable_snd.snd)
    exact (hs.const_mul _).mul ((hc.mono F.predictable_le le_rfl).comp measurable_snd)
  have hF (z : Ω × SpaceTime) : H.val z = ∫ s, f (s, z) ∂μ := by
    change testedHeatKernel φ t z.2 * c z - (if 0 < z.2.1 ∧ z.2.1 < t then φ z.2.2 else 0) * c z = _
    rw [testedHeatKernel_eq_test_add_integral_generator hφ hB hD hE ht z.2, add_mul, add_sub_cancel_left]
    rw [intervalIntegral.integral_of_le ht, ← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by unfold f ψ; ring
  have he := W.walshIntegral_parameter_integral G hGI f hf.aestronglyMeasurable
    (ae_of_all _ fun s => ae_of_all _ fun z => by change (1 / 2 : ℝ) * (testedHeatKernel ψ s z.2 * c z) = _; unfold f; ring)
    H (funext hF)
  have hT := W.walshIntegral.linear 1 1 N H T (ae_of_all _ fun z => by simp [H])
  change W.walshIntegral.integral T = W.walshIntegral.integral N +
    (1 / 2 : ℝ) • ∫ s in 0..t, W.walshIntegral.integral (test s)
  simp only [one_smul] at hT
  rw [hT, he, intervalIntegral.integral_of_le ht]
  simp only [hLin, integral_smul, μ]

end SBM

import SBM.HeatKernelEstimates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped Topology

namespace SBM

/-- The time integral of the heat evolution of a space-time source. -/
noncomputable def heatDuhamel (g : ℝ × ℝ → ℝ) (a s x : ℝ) : ℝ :=
  ∫ v in Ioo a s, heatFlow (fun y => g (v, y)) (s - v) x

/-- Convolution with the first spatial derivative of the heat kernel. -/
noncomputable def heatFlowSpatialDerivative (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, deriv (heatKernel t) (x - y) * f y

/-- The time integral of the spatially differentiated kernel against a source. -/
noncomputable def heatDuhamelSpatialDerivative (g : ℝ × ℝ → ℝ) (a s x : ℝ) : ℝ :=
  ∫ v in Ioo a s, heatFlowSpatialDerivative (fun y => g (v, y)) (s - v) x

private theorem measurable_heatKernel_pair : Measurable fun p : ℝ × ℝ => heatKernel p.1 p.2 := by
  unfold heatKernel
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
  · fun_prop
  · exact measurable_const

private theorem deriv_heatKernel_all (t x : ℝ) :
    deriv (heatKernel t) x = -(x / t) * heatKernel t x := by
  by_cases ht : 0 < t
  · exact deriv_heatKernel ht x
  · have heq : heatKernel t = fun _ => 0 := funext fun y => by simp [heatKernel, ht]
    simp [heq]

private theorem measurable_deriv_heatKernel_pair :
    Measurable fun p : ℝ × ℝ => deriv (heatKernel p.1) p.2 := by
  simp only [deriv_heatKernel_all]
  exact ((measurable_snd.div measurable_fst).neg).mul measurable_heatKernel_pair

private theorem measurable_source_slice {g : ℝ × ℝ → ℝ} (hg : Measurable g) (v : ℝ) :
    Measurable (fun y => g (v, y)) :=
  hg.comp (measurable_const.prodMk measurable_id)

private theorem measurable_heatFlow_source_pair {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => heatFlow (fun y => g (p.2, y)) (p.1.1 - p.2) p.1.2) := by
  have ht : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1 - p.2) :=
    measurable_fst.fst.sub measurable_snd
  have hm : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      heatKernel (p.1.1.1 - p.1.2) (p.1.1.2 - p.2) * g (p.1.2, p.2)) :=
    (measurable_heatKernel_pair.comp
      ((ht.comp measurable_fst).prodMk (measurable_fst.fst.snd.sub measurable_snd))).mul
      (hg.comp (measurable_fst.snd.prodMk measurable_snd))
  unfold heatFlow
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    hm.stronglyMeasurable.integral_prod_right'.measurable
    (hg.comp (measurable_snd.prodMk measurable_fst.snd))

private theorem measurable_heatFlow_source {g : ℝ × ℝ → ℝ} (hg : Measurable g) (s x : ℝ) :
    Measurable (fun v => heatFlow (fun y => g (v, y)) (s - v) x) := by
  have hm : Measurable (fun v : ℝ => ((s, x), v)) := measurable_const.prodMk measurable_id
  exact (measurable_heatFlow_source_pair hg).comp hm

/-- Heat flow of measurable data is jointly measurable in time and space. -/
theorem measurable_heatFlow_pair {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ => heatFlow f p.1 p.2) := by
  have h := (measurable_heatFlow_source_pair (hf.comp measurable_snd)).comp
    (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  change Measurable (fun p : ℝ × ℝ => heatFlow f (p.1 - 0) p.2) at h
  simpa only [sub_zero] using h

/-- Duhamel integration of a jointly measurable source is jointly measurable. -/
theorem measurable_heatDuhamel {g : ℝ × ℝ → ℝ} (hg : Measurable g) (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => heatDuhamel g a p.1 p.2) := by
  have hs : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ Ioo a p.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      if p.2 ∈ Ioo a p.1.1 then heatFlow (fun y => g (p.2, y)) (p.1.1 - p.2) p.1.2 else 0) :=
    Measurable.ite hs (measurable_heatFlow_source_pair hg) measurable_const
  have hEq (p : ℝ × ℝ) :
      (∫ v, if v ∈ Ioo a p.1 then heatFlow (fun y => g (v, y)) (p.1 - v) p.2 else 0) =
        heatDuhamel g a p.1 p.2 :=
    by simpa only [Set.indicator, heatDuhamel] using
      (integral_indicator (f := fun v => heatFlow (fun y => g (v, y)) (p.1 - v) p.2)
        (measurableSet_Ioo (a := a) (b := p.1)))
  have heq := funext hEq
  rw [← heq]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_heatFlowSpatialDerivative_source {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) (s x : ℝ) :
    Measurable (fun v => heatFlowSpatialDerivative (fun y => g (v, y)) (s - v) x) := by
  have hm : Measurable (fun p : ℝ × ℝ => deriv (heatKernel (s - p.1)) (x - p.2) * g p) :=
    (measurable_deriv_heatKernel_pair.comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul hg
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The heat flow preserves a uniform absolute bound for measurable data. -/
theorem abs_heatFlow_le {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (t x : ℝ) : |heatFlow f t x| ≤ M := by
  by_cases ht : 0 < t
  · rw [heatFlow, if_pos ht]
    have hker := integrable_heatKernel_sub ht x
    have hm : Integrable (fun y => |heatKernel t (x - y) * f y|) := by
      refine (hker.mul_const M).mono' ?_ ?_
      · have hc : Continuous (fun y : ℝ => heatKernel t (x - y)) :=
          (continuous_heatKernel ht).comp (continuous_const.sub continuous_id)
        simpa only [Real.norm_eq_abs] using (hc.measurable.mul hf).aestronglyMeasurable.norm
      · exact ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hM y) (heatKernel_nonneg _ _)
    calc
      _ ≤ ∫ y, |heatKernel t (x - y) * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, heatKernel t (x - y) * M := by
        apply integral_mono hm (hker.mul_const M)
        intro y
        dsimp only
        rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hM y) (heatKernel_nonneg _ _)
      _ = M := by rw [integral_mul_const, integral_heatKernel_sub ht x, one_mul]
  · simpa [heatFlow, ht] using hM x

private theorem invSqrt_sub_integrableOn {a s : ℝ} (has : a ≤ s) :
    IntegrableOn (fun v => (Real.sqrt (s - v))⁻¹) (Ioo a s) := by
  have hp : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume 0 (s - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi : IntegrableOn (fun v => (s - v) ^ (-(1 / 2) : ℝ)) (Ioo a s) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le has).mp (by
    simpa only [sub_zero, sub_sub_cancel] using (hp.comp_sub_left s).symm)
  refine hi.congr ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_)
  dsimp only
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (sub_nonneg.mpr hv.2.le)]

private theorem integral_invSqrt_sub {a s : ℝ} (has : a ≤ s) :
    (∫ v in Ioo a s, (Real.sqrt (s - v))⁻¹) = 2 * Real.sqrt (s - a) := by
  calc
    _ = ∫ v in Ioo a s, (s - v) ^ (-(1 / 2) : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only
      rw [Real.rpow_neg (sub_nonneg.mpr hv.2.le), ← Real.sqrt_eq_rpow]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le has,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2) : ℝ)), sub_self,
        integral_rpow (Or.inl (by norm_num : -1 < (-(1 / 2) : ℝ)))]
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
        sub_zero, ← Real.sqrt_eq_rpow]
      ring

private theorem hasDerivAt_heatFlowSpatialDerivative {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatFlow f t) (heatFlowSpatialDerivative f t x) x :=
  hasDerivAt_heatFlow hf hM ht x

private theorem abs_heatFlowSpatialDerivative_le {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |heatFlowSpatialDerivative f t x| ≤ (M * Real.sqrt 2) * (Real.sqrt t)⁻¹ := by
  rw [← (hasDerivAt_heatFlowSpatialDerivative hf hM ht x).deriv]
  simpa only [div_eq_mul_inv, mul_assoc] using abs_deriv_heatFlow_le hf hM ht x

private theorem ae_restrict_time {a s : ℝ} :
    ∀ᵐ v ∂(volume : Measure ℝ).restrict (Ioo a s), v ∈ Ioo a s :=
  ae_restrict_mem measurableSet_Ioo

theorem integrableOn_heatFlow_source {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {a s M : ℝ} (hM : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ M) (x : ℝ) :
    IntegrableOn (fun v => heatFlow (fun y => g (v, y)) (s - v) x) (Ioo a s) := by
  refine (integrableOn_const (C := M) (by simp [Real.volume_Ioo])).mono'
    (measurable_heatFlow_source hg s x).aestronglyMeasurable ?_
  exact ae_restrict_time.mono fun v hv => by
    simpa only [Real.norm_eq_abs] using
      abs_heatFlow_le (measurable_source_slice hg v) (hM v hv) (s - v) x

private theorem integrableOn_heatFlowSpatialDerivative_source {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {a s M : ℝ} (has : a ≤ s)
    (hM : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ M) (x : ℝ) :
    IntegrableOn (fun v => heatFlowSpatialDerivative (fun y => g (v, y)) (s - v) x)
      (Ioo a s) := by
  refine ((invSqrt_sub_integrableOn has).const_mul (M * Real.sqrt 2)).mono'
    (measurable_heatFlowSpatialDerivative_source hg s x).aestronglyMeasurable ?_
  exact ae_restrict_time.mono fun v hv => by
    simpa only [Real.norm_eq_abs] using abs_heatFlowSpatialDerivative_le
      (measurable_source_slice hg v) (hM v hv) (sub_pos.mpr hv.2) x

/-- Spatial differentiation passes under the Duhamel time integral for a bounded
measurable source. The terminal time is a Lebesgue-null endpoint. -/
theorem hasDerivAt_heatDuhamel {g : ℝ × ℝ → ℝ} (hg : Measurable g) {a s M : ℝ}
    (has : a ≤ s) (hM : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ M) (x : ℝ) :
    HasDerivAt (heatDuhamel g a s) (heatDuhamelSpatialDerivative g a s x) x := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z v => heatFlow (fun y => g (v, y)) (s - v) z)
    (F' := fun z v => heatFlowSpatialDerivative (fun y => g (v, y)) (s - v) z)
    (μ := (volume : Measure ℝ).restrict (Ioo a s)) (show (0 : ℝ) < 1 by norm_num)
    (Filter.Eventually.of_forall fun z => (measurable_heatFlow_source hg s z).aestronglyMeasurable)
    (integrableOn_heatFlow_source hg hM x)
    (measurable_heatFlowSpatialDerivative_source hg s x).aestronglyMeasurable
    (ae_restrict_time.mono fun v hv z _ => by
      simpa only [Real.norm_eq_abs] using abs_heatFlowSpatialDerivative_le
        (measurable_source_slice hg v) (hM v hv) (sub_pos.mpr hv.2) z)
    ((invSqrt_sub_integrableOn has).const_mul (M * Real.sqrt 2))
    (ae_restrict_time.mono fun v hv z _ => hasDerivAt_heatFlowSpatialDerivative
      (measurable_source_slice hg v) (hM v hv) (sub_pos.mpr hv.2) z)).2

/-- The Duhamel term over a bounded source has a linear time bound. -/
theorem abs_heatDuhamel_le {g : ℝ × ℝ → ℝ} (hg : Measurable g) {a s M : ℝ}
    (has : a ≤ s) (hM : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ M) (x : ℝ) :
    |heatDuhamel g a s x| ≤ M * (s - a) := by
  calc
    _ ≤ ∫ v in Ioo a s, |heatFlow (fun y => g (v, y)) (s - v) x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _v in Ioo a s, M := by
      apply integral_mono_ae (integrableOn_heatFlow_source hg hM x).abs
        (integrableOn_const (by simp [Real.volume_Ioo]))
      exact ae_restrict_time.mono fun v hv =>
        abs_heatFlow_le (measurable_source_slice hg v) (hM v hv) (s - v) x
    _ = _ := by simp [Real.volume_Ioo, measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.mpr has), mul_comm]

/-- The first spatial derivative of the Duhamel term has a square-root time bound. -/
theorem abs_heatDuhamelSpatialDerivative_le {g : ℝ × ℝ → ℝ} (hg : Measurable g) {a s M : ℝ}
    (has : a ≤ s) (hM : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ M) (x : ℝ) :
    |heatDuhamelSpatialDerivative g a s x| ≤ 2 * M * Real.sqrt 2 * Real.sqrt (s - a) := by
  calc
    _ ≤ ∫ v in Ioo a s, |heatFlowSpatialDerivative (fun y => g (v, y)) (s - v) x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ v in Ioo a s, (M * Real.sqrt 2) * (Real.sqrt (s - v))⁻¹ := by
      apply integral_mono_ae (integrableOn_heatFlowSpatialDerivative_source hg has hM x).abs
        ((invSqrt_sub_integrableOn has).const_mul _)
      exact ae_restrict_time.mono fun v hv =>
        abs_heatFlowSpatialDerivative_le (measurable_source_slice hg v) (hM v hv) (sub_pos.mpr hv.2) x
    _ = _ := by
      rw [integral_const_mul, integral_invSqrt_sub has]
      ring

private theorem continuousAt_heatKernel_pair (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => heatKernel q.1 q.2) p := by
  have hk : ContinuousAt (fun q : ℝ × ℝ =>
      (Real.sqrt (2 * Real.pi * q.1))⁻¹ * Real.exp (-(q.2 ^ 2) / (2 * q.1))) p := by
    fun_prop (disch := positivity)
  apply hk.congr
  filter_upwards [continuousAt_fst.eventually (eventually_gt_nhds hp)] with q hq
  simp [heatKernel, hq]

private theorem continuousAt_deriv_heatKernel_pair (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (heatKernel q.1) q.2) p := by
  simp only [deriv_heatKernel_all]
  have h : ContinuousAt (fun q : ℝ × ℝ => -(q.2 / q.1)) p := by
    fun_prop (disch := exact hp.ne')
  exact h.mul (continuousAt_heatKernel_pair p hp)

private theorem heatKernel_local_majorant {e B : ℝ} (he : 0 < e) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {r u v : ℝ}, e ≤ r → r ≤ B → |u - v| ≤ 1 →
      heatKernel r u ≤ C * heatKernel (2 * B) v := by
  let C := (Real.sqrt (2 * Real.pi * (2 * B)) / Real.sqrt (2 * Real.pi * e)) *
    Real.exp (1 / (2 * B))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro r u v her hrB huv
  have hr := he.trans_le her
  have hsquare : (u - v) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) huv 2
  have hv : v ^ 2 ≤ 2 * u ^ 2 + 2 := by nlinarith [sq_nonneg (2 * u - v)]
  have hpower : -(u ^ 2) / (2 * r) ≤ 1 / (2 * B) + -(v ^ 2) / (2 * (2 * B)) := by
    calc
      _ ≤ -(u ^ 2) / (2 * B) := by
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr))
      _ ≤ _ := by
        apply (mul_le_mul_iff_left₀ (show 0 < 4 * B by positivity)).mp
        convert (show -(2 * u ^ 2) ≤ 2 - v ^ 2 by linarith) using 1 <;>
          field_simp [hB.ne'] <;> ring
  have hnorm : (Real.sqrt (2 * Real.pi * r))⁻¹ ≤ (Real.sqrt (2 * Real.pi * e))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (Real.sqrt_le_sqrt (by gcongr))
  rw [heatKernel, if_pos hr]
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * e))⁻¹ *
        Real.exp (1 / (2 * B) + -(v ^ 2) / (2 * (2 * B))) :=
      mul_le_mul hnorm (Real.exp_le_exp.mpr hpower) (by positivity) (by positivity)
    _ = _ := by
      rw [heatKernel, if_pos (show 0 < 2 * B by positivity), Real.exp_add]
      dsimp [C]
      field_simp

private theorem continuousAt_heatConvolution {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) (K : ℝ → ℝ → ℝ)
    (hK : Measurable fun p : ℝ × ℝ => K p.1 p.2)
    (hc : ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt (fun q : ℝ × ℝ => K q.1 q.2) p)
    (p : ℝ × ℝ) (hp : 0 < p.1) {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hbound : ∀ {r u v : ℝ}, p.1 / 2 ≤ r → r ≤ 2 * p.1 → |u - v| ≤ 1 →
      |K r u| ≤ C * heatKernel B v) :
    ContinuousAt (fun q : ℝ × ℝ => ∫ y, K q.1 (q.2 - y) * f y) p := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => C * M * heatKernel B (p.2 - y))
  · exact Filter.Eventually.of_forall fun q =>
      ((hK.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
        hf).aestronglyMeasurable
  · have he : ∀ᶠ q : ℝ × ℝ in 𝓝 p, p.1 / 2 ≤ q.1 := by
      exact (continuousAt_fst.eventually (eventually_gt_nhds (by linarith : p.1 / 2 < p.1))).mono
        fun _ h => h.le
    have hupper : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ≤ 2 * p.1 := by
      exact (continuousAt_fst.eventually (eventually_lt_nhds (by linarith : p.1 < 2 * p.1))).mono
        fun _ h => h.le
    have hshift : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2 - p.2| ≤ 1 := by
      have hevent := (continuousAt_snd : ContinuousAt Prod.snd p).eventually
        (Metric.ball_mem_nhds p.2 (show 0 < (1 : ℝ) by norm_num))
      exact hevent.mono fun q h => by
        simpa only [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp h).le
    filter_upwards [he, hupper, hshift] with q hq hq' hq''
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      have hs : |(q.2 - y) - (p.2 - y)| ≤ 1 := by
        rwa [show (q.2 - y) - (p.2 - y) = q.2 - p.2 by ring]
      calc
        _ ≤ (C * heatKernel B (p.2 - y)) * M :=
          mul_le_mul (hbound hq hq' hs) (hM y) (abs_nonneg _)
            (mul_nonneg hC (heatKernel_nonneg _ _))
        _ = _ := by ring
  · exact (integrable_heatKernel_sub hB p.2).const_mul (C * M)
  · exact ae_of_all _ fun y => by
      have harg : ContinuousAt (fun q : ℝ × ℝ => (q.1, q.2 - y)) p := by fun_prop
      exact ((hc (p.1, p.2 - y) hp).comp_of_eq harg rfl).mul continuousAt_const

/-- Free heat flow with bounded measurable data is jointly continuous at positive time. -/
theorem continuousAt_heatFlow_pos {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => heatFlow f q.1 q.2) p := by
  obtain ⟨C, hC, hbound⟩ := heatKernel_local_majorant
    (show 0 < p.1 / 2 by positivity) (show 0 < 2 * p.1 by positivity)
  apply (continuousAt_heatConvolution hf hM heatKernel measurable_heatKernel_pair
    continuousAt_heatKernel_pair p hp (show 0 < 2 * (2 * p.1) by positivity) hC.le
    (fun he hB hs => by
      rw [abs_of_nonneg (heatKernel_nonneg _ _)]
      exact hbound he hB hs)).congr
  filter_upwards [continuousAt_fst.eventually (eventually_gt_nhds hp)] with q hq
  simp [heatFlow, hq]

/-- The first spatial derivative convolution is jointly continuous at positive time. -/
theorem continuousAt_heatFlowSpatialDerivative_pos {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => heatFlowSpatialDerivative f q.1 q.2) p := by
  obtain ⟨C, hC, hbound⟩ := heatKernel_local_majorant hp (show 0 < 4 * p.1 by positivity)
  let D := Real.sqrt 2 / Real.sqrt (p.1 / 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply continuousAt_heatConvolution hf hM (fun t => deriv (heatKernel t))
    measurable_deriv_heatKernel_pair continuousAt_deriv_heatKernel_pair p hp
    (show 0 < 2 * (4 * p.1) by positivity) (show 0 ≤ D * C by positivity)
  intro r u v he hB hs
  have hr : 0 < r := (show 0 < p.1 / 2 by positivity).trans_le he
  have hcoeff : Real.sqrt 2 / Real.sqrt r ≤ D := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt he)
  calc
    _ ≤ (Real.sqrt 2 / Real.sqrt r) * heatKernel (2 * r) u := abs_deriv_heatKernel_le hr _
    _ ≤ D * (C * heatKernel (2 * (4 * p.1)) v) :=
      mul_le_mul hcoeff (hbound (by linarith) (by linarith) hs)
        (heatKernel_nonneg _ _) hD
    _ = _ := by rw [mul_assoc]

private theorem continuousOn_volterra {a T K : ℝ}
    (F : (ℝ × ℝ) → ℝ → ℝ) (hm : ∀ q, Measurable (F q))
    (hc : ∀ v ∈ Ioo a T, ∀ q : ℝ × ℝ, v < q.1 →
      ContinuousAt (fun r => F r v) q)
    (hK : 0 ≤ K)
    (hb : ∀ q : ℝ × ℝ, q.1 ≤ T → ∀ v ∈ Ioo a q.1,
      |F q v| ≤ K * (Real.sqrt (q.1 - v))⁻¹) :
    ContinuousOn (fun q : ℝ × ℝ => ∫ v in Ioo a q.1, F q v)
      (Ioc a T ×ˢ (univ : Set ℝ)) := by
  let S := Ioc a T ×ˢ (univ : Set ℝ)
  let J : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun q c d => ∫ v in Ioo c d, F q v
  have hInt {q : ℝ × ℝ} (hq : q.1 ≤ T) {c : ℝ} (hac : a ≤ c) (hcq : c ≤ q.1) :
      IntegrableOn (F q) (Ioo c q.1) := by
    refine ((invSqrt_sub_integrableOn hcq).const_mul K).mono' (hm q).aestronglyMeasurable ?_
    exact ae_restrict_time.mono fun v hv => by
      simpa only [Real.norm_eq_abs] using hb q hq v ⟨hac.trans_lt hv.1, hv.2⟩
  have hTail {q : ℝ × ℝ} (hq : q.1 ≤ T) {c : ℝ} (hac : a ≤ c) (hcq : c ≤ q.1) :
      |J q c q.1| ≤ 2 * K * Real.sqrt (q.1 - c) := by
    calc
      _ ≤ ∫ v in Ioo c q.1, |F q v| := abs_integral_le_integral_abs
      _ ≤ ∫ v in Ioo c q.1, K * (Real.sqrt (q.1 - v))⁻¹ := by
        apply integral_mono_ae (hInt hq hac hcq).abs
          ((invSqrt_sub_integrableOn hcq).const_mul K)
        exact ae_restrict_time.mono fun v hv => hb q hq v ⟨hac.trans_lt hv.1, hv.2⟩
      _ = _ := by rw [integral_const_mul, integral_invSqrt_sub hcq]; ring
  have hSplit {q : ℝ × ℝ} (hq : q.1 ≤ T) {c : ℝ} (hac : a ≤ c) (hcq : c ≤ q.1) :
      J q a q.1 = J q a c + J q c q.1 := by
    have hint := hInt hq le_rfl (hac.trans hcq)
    have hleft := (intervalIntegrable_iff_integrableOn_Ioo_of_le hac).mpr
      (hint.mono_set (Ioo_subset_Ioo_right hcq))
    have hright := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcq).mpr (hInt hq hac hcq)
    simpa only [J, intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hcq,
      intervalIntegral.integral_of_le (hac.trans hcq), integral_Ioc_eq_integral_Ioo] using
      (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm
  intro p hp
  change p ∈ S at hp
  change Filter.Tendsto (fun q : ℝ × ℝ => J q a q.1) (𝓝[S] p) (𝓝 (J p a p.1))
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hsmall : ∀ᶠ c : ℝ in 𝓝 p.1, 2 * K * Real.sqrt (p.1 - c) < ε / 3 := by
    have h : Continuous (fun c : ℝ => 2 * K * Real.sqrt (p.1 - c)) := by fun_prop
    exact h.continuousAt.eventually (eventually_lt_nhds (by simpa using (show 0 < ε / 3 by positivity)))
  have hcut : ∀ᶠ c : ℝ in 𝓝[<] p.1,
      a < c ∧ c < p.1 ∧ 2 * K * Real.sqrt (p.1 - c) < ε / 3 := by
    filter_upwards [(eventually_gt_nhds hp.1.1).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with c h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨c, hac, hcp, hctail⟩ := hcut.exists
  let d := (p.1 - c) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝[S] p, c + d < q.1 := by
    have hp' : c + d < p.1 := by dsimp [d]; linarith
    exact (continuousAt_fst.eventually (eventually_gt_nhds hp')).filter_mono nhdsWithin_le_nhds
  have hJ : ContinuousWithinAt (fun q => J q a c) S p := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => K * (Real.sqrt d)⁻¹)
    · exact Filter.Eventually.of_forall (fun q => (hm q).aestronglyMeasurable)
    · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
      exact ae_restrict_time.mono fun v hv => by
        rw [Real.norm_eq_abs]
        have hvq : v < q.1 := by linarith [hv.2]
        have hdv : d ≤ q.1 - v := by linarith [hv.2]
        exact (hb q hqS.1.2 v ⟨hv.1, hvq⟩).trans
          (mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (Real.sqrt_pos.mpr (sub_pos.mpr hvq)) (Real.sqrt_pos.mpr hd)).mpr
              (Real.sqrt_le_sqrt hdv)) hK)
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · exact ae_restrict_time.mono fun v hv =>
        (hc v ⟨hv.1, hv.2.trans (hcp.trans_le hp.1.2)⟩ p (hv.2.trans hcp)).continuousWithinAt
  have hterm : ∀ᶠ q : ℝ × ℝ in 𝓝[S] p, |J q a c - J p a c| < ε / 3 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hJ (ε / 3) (by positivity)
  have htail : ∀ᶠ q : ℝ × ℝ in 𝓝[S] p, 2 * K * Real.sqrt (q.1 - c) < ε / 3 := by
    have hh : Continuous (fun q : ℝ × ℝ => 2 * K * Real.sqrt (q.1 - c)) := by fun_prop
    exact (hh.continuousAt.eventually (eventually_lt_nhds hctail)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hterm, htail, hnear, self_mem_nhdsWithin] with q hq hqt hqn hqS
  have hcq : c ≤ q.1 := by linarith
  have htq := (hTail hqS.1.2 hac.le hcq).trans_lt hqt
  have htp := (hTail hp.1.2 hac.le hcp.le).trans_lt hctail
  rw [Real.dist_eq, hSplit hqS.1.2 hac.le hcq, hSplit hp.1.2 hac.le hcp.le]
  calc
    _ = |(J q a c - J p a c) + (J q c q.1 - J p c p.1)| := by congr 1; ring
    _ ≤ |J q a c - J p a c| + (|J q c q.1| + |J p c p.1|) := by
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (J q c q.1) (-J p c p.1)
    _ < ε := by linarith

/-- The inhomogeneous heat evolution is jointly continuous on positive-time slabs. -/
theorem continuousOn_heatDuhamel {g : ℝ × ℝ → ℝ} (hg : Measurable g) {a T M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ v ∈ Icc a T, ∀ y, |g (v, y)| ≤ M) :
    ContinuousOn (fun q : ℝ × ℝ => heatDuhamel g a q.1 q.2)
      (Ioc a T ×ˢ (univ : Set ℝ)) := by
  refine continuousOn_volterra (fun q v => heatFlow (fun y => g (v, y)) (q.1 - v) q.2)
    (fun q => measurable_heatFlow_source hg q.1 q.2) ?_
    (K := M * Real.sqrt (T - a)) (by positivity) ?_
  · intro v hv q hq
    have harg : ContinuousAt (fun r : ℝ × ℝ => (r.1 - v, r.2)) q := by fun_prop
    exact (continuousAt_heatFlow_pos (measurable_source_slice hg v) (hM v ⟨hv.1.le, hv.2.le⟩)
      (q.1 - v, q.2) (sub_pos.mpr hq)).comp_of_eq harg rfl
  · intro q hq v hv
    have hlag : 0 < q.1 - v := sub_pos.mpr hv.2
    have hsqrt := Real.sqrt_pos.mpr hlag
    have hvr : v ∈ Icc a T := ⟨hv.1.le, hv.2.le.trans hq⟩
    calc
      _ ≤ M := abs_heatFlow_le (measurable_source_slice hg v) (hM v hvr) _ _
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hsqrt).mpr (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith [hv.1])) hM₀)

/-- The differentiated Duhamel convolution is jointly continuous on positive-time slabs. -/
theorem continuousOn_heatDuhamelSpatialDerivative {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {a T M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ v ∈ Icc a T, ∀ y, |g (v, y)| ≤ M) :
    ContinuousOn (fun q : ℝ × ℝ => heatDuhamelSpatialDerivative g a q.1 q.2)
      (Ioc a T ×ˢ (univ : Set ℝ)) := by
  refine continuousOn_volterra
    (fun q v => heatFlowSpatialDerivative (fun y => g (v, y)) (q.1 - v) q.2)
    (fun q => measurable_heatFlowSpatialDerivative_source hg q.1 q.2) ?_
    (K := M * Real.sqrt 2) (by positivity) ?_
  · intro v hv q hq
    have harg : ContinuousAt (fun r : ℝ × ℝ => (r.1 - v, r.2)) q := by fun_prop
    exact (continuousAt_heatFlowSpatialDerivative_pos (measurable_source_slice hg v)
      (hM v ⟨hv.1.le, hv.2.le⟩) (q.1 - v, q.2) (sub_pos.mpr hq)).comp_of_eq harg rfl
  · intro q hq v hv
    exact abs_heatFlowSpatialDerivative_le (measurable_source_slice hg v)
      (hM v ⟨hv.1.le, hv.2.le.trans hq⟩) (sub_pos.mpr hv.2) q.2

/-- Zero extension of a source given on the time slab of the mild equation. -/
noncomputable def extendSlabSource {a T : ℝ}
    (g : ↥(Icc a T ×ˢ (univ : Set ℝ)) → ℝ) : ℝ × ℝ → ℝ :=
  Function.extend Subtype.val g (fun _ => 0)

@[simp] theorem extendSlabSource_apply {a T : ℝ}
    (g : ↥(Icc a T ×ˢ (univ : Set ℝ)) → ℝ) (p : ↥(Icc a T ×ˢ (univ : Set ℝ))) :
    extendSlabSource g p.val = g p :=
  Subtype.val_injective.extend_apply _ _ p

/-- The open integration interval in `heatDuhamel` agrees with the usual
forward interval integral, since both endpoints have Lebesgue measure zero. -/
theorem heatDuhamel_eq_intervalIntegral (g : ℝ × ℝ → ℝ) {a s : ℝ} (has : a ≤ s) (x : ℝ) :
    heatDuhamel g a s x = ∫ v in a..s, heatFlow (fun y => g (v, y)) (s - v) x := by
  rw [heatDuhamel, intervalIntegral.integral_of_le has, integral_Ioc_eq_integral_Ioo]

/-- The archived first-heat-derivative component. Bounded measurable initial
data and a bounded measurable source on `[a,T] × ℝ` give a mild evolution
whose value and first spatial derivative are bounded and jointly continuous
on every interior slab `[b,T] × ℝ`. -/
theorem firstHeatDerivative {a b T Mf Mg : ℝ} (hab : a < b) (hbT : b ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hMf : ∀ y, |f y| ≤ Mf)
    {g : ↥(Icc a T ×ˢ (univ : Set ℝ)) → ℝ} (hg : Measurable g)
    (hMg : ∀ p, |g p| ≤ Mg) :
    let w : ℝ × ℝ → ℝ := fun p =>
      heatFlow f (p.1 - a) p.2 + heatDuhamel (extendSlabSource g) a p.1 p.2
    let w₁ : ℝ × ℝ → ℝ := fun p =>
      heatFlowSpatialDerivative f (p.1 - a) p.2 +
        heatDuhamelSpatialDerivative (extendSlabSource g) a p.1 p.2
    let S := Icc b T ×ˢ (univ : Set ℝ)
    ContinuousOn w S ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun x => w (p.1, x)) p.2) S ∧
      ∀ p ∈ S, HasDerivAt (fun x => w (p.1, x)) (w₁ p) p.2 ∧
        |w p| ≤ Mf + Mg * (T - a) ∧
        |w₁ p| ≤ (Mf * Real.sqrt 2) * (Real.sqrt (b - a))⁻¹ +
          2 * Mg * Real.sqrt 2 * Real.sqrt (T - a) := by
  let g₀ := extendSlabSource g
  let S := Icc b T ×ˢ (univ : Set ℝ)
  let w : ℝ × ℝ → ℝ := fun p =>
    heatFlow f (p.1 - a) p.2 + heatDuhamel g₀ a p.1 p.2
  let w₁ : ℝ × ℝ → ℝ := fun p =>
    heatFlowSpatialDerivative f (p.1 - a) p.2 + heatDuhamelSpatialDerivative g₀ a p.1 p.2
  change ContinuousOn w S ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun x => w (p.1, x)) p.2) S ∧
    ∀ p ∈ S, HasDerivAt (fun x => w (p.1, x)) (w₁ p) p.2 ∧
      |w p| ≤ Mf + Mg * (T - a) ∧
      |w₁ p| ≤ (Mf * Real.sqrt 2) * (Real.sqrt (b - a))⁻¹ +
        2 * Mg * Real.sqrt 2 * Real.sqrt (T - a)
  have hmeas : Measurable g₀ :=
    (MeasurableEmbedding.subtype_coe (measurableSet_Icc.prod MeasurableSet.univ)).measurable_extend
      hg measurable_const
  have hMf₀ := (abs_nonneg (f 0)).trans (hMf 0)
  have hsource : ∀ v ∈ Icc a T, ∀ y, |g₀ (v, y)| ≤ Mg := by
    intro v hv y
    let p : ↥(Icc a T ×ˢ (univ : Set ℝ)) := ⟨(v, y), hv, mem_univ y⟩
    simpa only [← extendSlabSource_apply g p] using hMg p
  have hMg₀ : 0 ≤ Mg := (abs_nonneg _).trans (hsource a ⟨le_rfl, hab.le.trans hbT⟩ 0)
  have hS : S ⊆ Ioc a T ×ˢ (univ : Set ℝ) :=
    fun _ hp => ⟨⟨hab.trans_le hp.1.1, hp.1.2⟩, hp.2⟩
  have hd (p : ℝ × ℝ) (hp : p ∈ S) : HasDerivAt (fun x => w (p.1, x)) (w₁ p) p.2 := by
    have has := hab.trans_le hp.1.1
    have hM : ∀ v ∈ Ioo a p.1, ∀ y, |g₀ (v, y)| ≤ Mg :=
      fun v hv => hsource v ⟨hv.1.le, hv.2.le.trans hp.1.2⟩
    exact (hasDerivAt_heatFlowSpatialDerivative hf hMf (sub_pos.mpr has) p.2).add
      (hasDerivAt_heatDuhamel hmeas has.le hM p.2)
  have hF : ContinuousOn (fun p : ℝ × ℝ => heatFlow f (p.1 - a) p.2) S := by
    intro p hp
    have harg : ContinuousAt (fun q : ℝ × ℝ => (q.1 - a, q.2)) p := by fun_prop
    exact ((continuousAt_heatFlow_pos hf hMf (p.1 - a, p.2)
      (sub_pos.mpr (hab.trans_le hp.1.1))).comp_of_eq harg rfl).continuousWithinAt
  have hF₁ : ContinuousOn (fun p : ℝ × ℝ => heatFlowSpatialDerivative f (p.1 - a) p.2) S := by
    intro p hp
    have harg : ContinuousAt (fun q : ℝ × ℝ => (q.1 - a, q.2)) p := by fun_prop
    exact ((continuousAt_heatFlowSpatialDerivative_pos hf hMf (p.1 - a, p.2)
      (sub_pos.mpr (hab.trans_le hp.1.1))).comp_of_eq harg rfl).continuousWithinAt
  have hw : ContinuousOn w S :=
    hF.add ((continuousOn_heatDuhamel hmeas hMg₀ hsource).mono hS)
  have hw₁ : ContinuousOn w₁ S :=
    hF₁.add ((continuousOn_heatDuhamelSpatialDerivative hmeas hMg₀ hsource).mono hS)
  refine ⟨hw, hw₁.congr (fun p hp => (hd p hp).deriv), ?_⟩
  intro p hp
  have has := hab.trans_le hp.1.1
  have hM : ∀ v ∈ Ioo a p.1, ∀ y, |g₀ (v, y)| ≤ Mg :=
    fun v hv => hsource v ⟨hv.1.le, hv.2.le.trans hp.1.2⟩
  refine ⟨hd p hp, ?_, ?_⟩
  · calc
      _ ≤ |heatFlow f (p.1 - a) p.2| + |heatDuhamel g₀ a p.1 p.2| := abs_add_le _ _
      _ ≤ Mf + Mg * (p.1 - a) :=
        add_le_add (abs_heatFlow_le hf hMf _ _) (abs_heatDuhamel_le hmeas has.le hM p.2)
      _ ≤ _ := add_le_add_left
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hp.1.2 a) hMg₀) _
  · calc
      _ ≤ |heatFlowSpatialDerivative f (p.1 - a) p.2| +
          |heatDuhamelSpatialDerivative g₀ a p.1 p.2| := abs_add_le _ _
      _ ≤ (Mf * Real.sqrt 2) * (Real.sqrt (p.1 - a))⁻¹ +
          2 * Mg * Real.sqrt 2 * Real.sqrt (p.1 - a) :=
        add_le_add (abs_heatFlowSpatialDerivative_le hf hMf (sub_pos.mpr has) p.2)
          (abs_heatDuhamelSpatialDerivative_le hmeas has.le hM p.2)
      _ ≤ _ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (Real.sqrt_pos.mpr (sub_pos.mpr has))
              (Real.sqrt_pos.mpr (sub_pos.mpr hab))).mpr
              (Real.sqrt_le_sqrt (sub_le_sub_right hp.1.1 a))) (by positivity)
        · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hp.1.2 a))
            (by positivity)

end SBM

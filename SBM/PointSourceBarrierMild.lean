import SBM.PointSourceMild

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

noncomputable def pointSourceGaussianAmplitude (C d r : ℝ) : ℝ :=
  (C * Real.sqrt (Real.pi / d)) / Real.sqrt r

private noncomputable def barrierTimeRate (C d r x : ℝ) : ℝ :=
  pointSourceGaussianBarrier C d r x / r * (-1 + d * x ^ 2 / r)

private noncomputable def gaussianVarianceRate (r x : ℝ) : ℝ :=
  heatKernel r x * (-(1 : ℝ) / (2 * r) + x ^ 2 / (2 * r ^ 2))

private theorem barrier_eq_kernel (C : ℝ) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (x : ℝ) :
    pointSourceGaussianBarrier C d r x = pointSourceGaussianAmplitude C d r * heatKernel (r / (2 * d)) x := by
  have h := show Real.sqrt (2 * Real.pi * (r / (2 * d))) =
      Real.sqrt (Real.pi / d) * Real.sqrt r from by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hd.ne']
  have h₁ : 0 < Real.sqrt (Real.pi / d) := by positivity
  have h₂ : 0 < Real.sqrt r := by positivity
  have hexp : -(x ^ 2) / (2 * (r / (2 * d))) = -d * x ^ 2 / r := by
    field_simp [hr.ne', hd.ne']
  rw [heatKernel, if_pos (show 0 < r / (2 * d) by positivity), h, hexp,
    pointSourceGaussianBarrier, pointSourceGaussianAmplitude]
  field_simp [h₁.ne', h₂.ne', hr.ne']
  rw [Real.sq_sqrt hr.le]

/-- Explicit propagation of the Gaussian supersolution profile by the free
heat semigroup on a positive-time slab. -/
theorem heatFlow_pointSourceGaussianBarrier (C : ℝ) {d r t : ℝ}
    (hd : 0 < d) (hr : 0 < r) (ht : 0 ≤ t) (x : ℝ) :
    heatFlow (pointSourceGaussianBarrier C d r) t x =
      pointSourceGaussianAmplitude C d r * heatKernel (t + r / (2 * d)) x := by
  rw [show pointSourceGaussianBarrier C d r = fun z =>
      pointSourceGaussianAmplitude C d r * heatKernel (r / (2 * d)) (z - 0) from
    funext fun z => by simpa only [sub_zero] using barrier_eq_kernel C hd hr z]
  rw [heatFlow_const_mul, heatFlow_heatKernel_translate (by positivity) ht, sub_zero]

private theorem barrier_nonneg (C d : ℝ) (hC : 0 ≤ C) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ pointSourceGaussianBarrier C d r x := by
  unfold pointSourceGaussianBarrier
  positivity

private theorem barrier_le_amplitude (C : ℝ) {d r : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (hr : 0 < r) (x : ℝ) : pointSourceGaussianBarrier C d r x ≤ C / r := by
  unfold pointSourceGaussianBarrier
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg x)) hr.le))
    (show 0 ≤ C / r by positivity)

private theorem abs_barrierTimeRate_le (C : ℝ) {d r : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (hr : 0 < r) (x : ℝ) : |barrierTimeRate C d r x| ≤ C / r ^ 2 := by
  let w := d * x ^ 2 / r
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have he : |(-1 : ℝ) + w| ≤ Real.exp w := by
    calc
      _ ≤ 1 + w := by
        simpa only [abs_neg, abs_one, abs_of_nonneg hw] using abs_add_le (-1 : ℝ) w
      _ ≤ _ := by linarith [Real.add_one_le_exp w]
  have hB : 0 ≤ pointSourceGaussianBarrier C d r x / r :=
    div_nonneg (barrier_nonneg C d hC hr x) hr.le
  change |pointSourceGaussianBarrier C d r x / r * (-1 + w)| ≤ _
  rw [abs_mul, abs_of_nonneg hB]
  calc
    _ ≤ (pointSourceGaussianBarrier C d r x / r) * Real.exp w := mul_le_mul_of_nonneg_left he hB
    _ = _ := by
      have hE : Real.exp (-w) * Real.exp w = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hform : pointSourceGaussianBarrier C d r x = C / r * Real.exp (-w) := by
        dsimp [pointSourceGaussianBarrier, w]
        congr 2
        ring
      rw [hform]
      calc
        _ = (C / r ^ 2) * (Real.exp (-w) * Real.exp w) := by ring
        _ = _ := by rw [hE, mul_one]

private theorem hasDerivAt_pointSourceGaussianAmplitude (C d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pointSourceGaussianAmplitude C d) (-(pointSourceGaussianAmplitude C d r) / (2 * r)) r := by
  have hS : 0 < Real.sqrt r := by positivity
  have h := (hasDerivAt_const r (C * Real.sqrt (Real.pi / d))).div
    (Real.hasDerivAt_sqrt hr.ne') hS.ne'
  refine h.congr_deriv ?_
  dsimp only [pointSourceGaussianAmplitude]
  field_simp [hS.ne', hr.ne']
  rw [Real.sq_sqrt hr.le]
  ring

private theorem hasDerivAt_heatKernel_variance {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t => heatKernel t x) (gaussianVarianceRate r x) r := by
  let A : ℝ := 2 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  have hAr : 0 < A * r := mul_pos hA hr
  have hS : 0 < Real.sqrt (A * r) := by positivity
  have hlin : HasDerivAt (fun t : ℝ => A * t) A r := by
    simpa [id] using (hasDerivAt_id r).const_mul A
  have hinv : HasDerivAt (fun t => (Real.sqrt (A * t))⁻¹)
      (-(Real.sqrt (A * r))⁻¹ / (2 * r)) r := by
    refine (((Real.hasDerivAt_sqrt hAr.ne').comp r hlin).inv hS.ne').congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp [hS.ne', hr.ne']
    rw [Real.sq_sqrt hAr.le]
  have he : HasDerivAt (fun t : ℝ => -(x ^ 2) / (2 * t)) (x ^ 2 / (2 * r ^ 2)) r := by
    have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 r :=
      by simpa [id] using (hasDerivAt_id r).const_mul 2
    refine ((hasDerivAt_const r (-(x ^ 2))).div hden (by positivity)).congr_deriv ?_
    field_simp [hr.ne']
    ring
  have h := hinv.mul he.exp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [gaussianVarianceRate, heatKernel, if_pos hr]
    dsimp only [A]
    ring
  · filter_upwards [eventually_gt_nhds hr] with t ht
    simp [heatKernel, ht, A]

private theorem hasDerivAt_heatFlow_barrier_time (C : ℝ) {d r t : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun v => heatFlow (pointSourceGaussianBarrier C d v) t x)
      (heatFlow (barrierTimeRate C d r) t x) r := by
  let D := C / (r / 2) ^ 2
  have hhalf : 0 < r / 2 := by positivity
  have hk : Continuous (fun y : ℝ => heatKernel t (x - y)) :=
    (continuous_heatKernel ht).comp (by fun_prop)
  have hB (v : ℝ) : Continuous (pointSourceGaussianBarrier C d v) := by
    unfold pointSourceGaussianBarrier
    fun_prop
  have hR : Continuous (barrierTimeRate C d r) := by
    unfold barrierTimeRate
    exact ((hB r).div_const r).mul (by fun_prop)
  have hInt : Integrable (fun y => heatKernel t (x - y) * pointSourceGaussianBarrier C d r y) := by
    refine ((integrable_heatKernel_sub ht x).mul_const (C / r)).mono'
      (hk.measurable.mul (hB r).measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (barrier_nonneg C d hC hr _))]
      exact mul_le_mul_of_nonneg_left (barrier_le_amplitude C hC hd hr _) (heatKernel_nonneg _ _)
  have hderiv (v z : ℝ) (hv : 0 < v) :
      HasDerivAt (fun w => heatKernel t (x - z) * pointSourceGaussianBarrier C d w z)
        (heatKernel t (x - z) * barrierTimeRate C d v z) v :=
    (hasDerivAt_pointSourceGaussianBarrier_time C d hv z).const_mul _
  have hball (v : ℝ) (hv : v ∈ Metric.ball r (r / 2)) : r / 2 ≤ v := by
    have h := (abs_lt.mp (by simpa only [Real.dist_eq] using Metric.mem_ball.mp hv)).1
    linarith
  have hbound : ∀ᵐ z ∂(volume : Measure ℝ), ∀ v ∈ Metric.ball r (r / 2),
      ‖heatKernel t (x - z) * barrierTimeRate C d v z‖ ≤ D * heatKernel t (x - z) :=
    ae_of_all _ fun z v hv => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm D]
      apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
      exact (abs_barrierTimeRate_le C hC hd (hhalf.trans_le (hball v hv)) z).trans
        (div_le_div_of_nonneg_left hC (by positivity)
          (pow_le_pow_left₀ hhalf.le (hball v hv) 2))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v y => heatKernel t (x - y) * pointSourceGaussianBarrier C d v y)
    (F' := fun v y => heatKernel t (x - y) * barrierTimeRate C d v y) hhalf
    (Filter.Eventually.of_forall fun v => (hk.measurable.mul (hB v).measurable).aestronglyMeasurable)
    hInt (hk.measurable.mul hR.measurable).aestronglyMeasurable hbound
    ((integrable_heatKernel_sub ht x).const_mul D)
    (ae_of_all _ fun y v hv => hderiv v y (hhalf.trans_le (hball v hv)))).2
  have he : (fun v => heatFlow (pointSourceGaussianBarrier C d v) t x) =
      fun v => ∫ y, heatKernel t (x - y) * pointSourceGaussianBarrier C d v y :=
    funext fun v => by rw [heatFlow, if_pos ht]
  rw [he, heatFlow, if_pos ht]
  exact h

/-- The source term obtained by subtracting the heat operator from the time
derivative of the Gaussian barrier. -/
noncomputable def pointSourceGaussianResidual (C d r x : ℝ) : ℝ :=
  (1 - 2 * d) * barrierTimeRate C d r x +
    (-d / r) * pointSourceGaussianBarrier C d r x

theorem measurable_pointSourceGaussianBarrier (C d : ℝ) :
    Measurable (fun p : ℝ × ℝ => pointSourceGaussianBarrier C d p.1 p.2) := by
  unfold pointSourceGaussianBarrier
  fun_prop

theorem measurable_pointSourceGaussianResidual (C d : ℝ) :
    Measurable (fun p : ℝ × ℝ => pointSourceGaussianResidual C d p.1 p.2) := by
  unfold pointSourceGaussianResidual barrierTimeRate pointSourceGaussianBarrier
  fun_prop

theorem pointSourceGaussianResidual_eq_deriv (C d : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    pointSourceGaussianResidual C d r x =
      deriv (fun v => pointSourceGaussianBarrier C d v x) r -
        (1 / 2 : ℝ) * deriv (deriv (pointSourceGaussianBarrier C d r)) x := by
  rw [(hasDerivAt_pointSourceGaussianBarrier_time C d hr x).deriv,
    deriv_deriv_pointSourceGaussianBarrier_space C d hr x]
  dsimp only [pointSourceGaussianResidual, barrierTimeRate]
  ring

private noncomputable def barrierPropagatedRate (C d s x r : ℝ) : ℝ :=
  let τ := s - r + r / (2 * d)
  (-(pointSourceGaussianAmplitude C d r) / (2 * r)) * heatKernel τ x +
    pointSourceGaussianAmplitude C d r * ((1 / (2 * d) - 1) * gaussianVarianceRate τ x)

private theorem hasDerivAt_barrierPropagated (C : ℝ) {d s r : ℝ}
    (hr : 0 < r) (hτ : 0 < s - r + r / (2 * d)) (x : ℝ) :
    HasDerivAt (fun v => pointSourceGaussianAmplitude C d v *
      heatKernel (s - v + v / (2 * d)) x) (barrierPropagatedRate C d s x r) r := by
  have ha : HasDerivAt (fun v : ℝ => s - v + v / (2 * d))
      (1 / (2 * d) - 1) r := by
    have hh := ((hasDerivAt_const r s).sub (hasDerivAt_id r)).add
      ((hasDerivAt_id r).div_const (2 * d))
    refine hh.congr_deriv ?_
    simp [sub_eq_add_neg, add_comm]
  refine ((hasDerivAt_pointSourceGaussianAmplitude C d hr).mul
    ((hasDerivAt_heatKernel_variance hτ x).comp r ha)).congr_deriv ?_
  dsimp only [barrierPropagatedRate, Function.comp_apply]
  ring

private theorem heatFlow_barrierTimeRate_eq (C : ℝ) {d r t : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    heatFlow (barrierTimeRate C d r) t x =
      (-(pointSourceGaussianAmplitude C d r) / (2 * r)) * heatKernel (t + r / (2 * d)) x +
        pointSourceGaussianAmplitude C d r * (gaussianVarianceRate (t + r / (2 * d)) x /
          (2 * d)) := by
  have hτ : 0 < t + r / (2 * d) := by positivity
  have ha : HasDerivAt (fun v : ℝ => t + v / (2 * d)) (1 / (2 * d)) r := by
    simpa [id] using ((hasDerivAt_id r).div_const (2 * d)).const_add t
  have hg := (hasDerivAt_pointSourceGaussianAmplitude C d hr).mul
    ((hasDerivAt_heatKernel_variance hτ x).comp r ha)
  have he : HasDerivAt (fun v => heatFlow (pointSourceGaussianBarrier C d v) t x)
      (-(pointSourceGaussianAmplitude C d r) / (2 * r) * heatKernel (t + r / (2 * d)) x +
        pointSourceGaussianAmplitude C d r * (gaussianVarianceRate (t + r / (2 * d)) x /
          (2 * d))) r := by
    refine (hg.congr_deriv ?_).congr_of_eventuallyEq ?_
    · dsimp only [Function.comp_apply]
      ring
    · filter_upwards [eventually_gt_nhds hr] with v hv
      rw [heatFlow_pointSourceGaussianBarrier C hd hv ht.le]
      rfl
  exact (hasDerivAt_heatFlow_barrier_time C hC hd hr ht x).unique he

private theorem heatFlow_gaussianResidual_eq (C : ℝ) {d r s : ℝ} (hC : 0 ≤ C)
    (hd : 0 < d) (hr : 0 < r) (hrs : r < s) (x : ℝ) :
    heatFlow (pointSourceGaussianResidual C d r) (s - r) x =
      barrierPropagatedRate C d s x r := by
  have hτ : 0 < s - r := sub_pos.mpr hrs
  have hm₁ : Measurable (fun y => (1 - 2 * d) * barrierTimeRate C d r y) := by
    unfold barrierTimeRate pointSourceGaussianBarrier
    fun_prop
  have hm₂ : Measurable (fun y => (-d / r) * pointSourceGaussianBarrier C d r y) := by
    unfold pointSourceGaussianBarrier
    fun_prop
  have hB₁ (y : ℝ) : |(1 - 2 * d) * barrierTimeRate C d r y| ≤ |1 - 2 * d| * (C / r ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_barrierTimeRate_le C hC hd hr y) (abs_nonneg _)
  have hB₂ (y : ℝ) :
       |(-d / r) * pointSourceGaussianBarrier C d r y| ≤ |-d / r| * (C / r) := by
    rw [abs_mul, abs_of_nonneg (barrier_nonneg C d hC hr _)]
    exact mul_le_mul_of_nonneg_left (barrier_le_amplitude C hC hd hr _) (abs_nonneg _)
  unfold pointSourceGaussianResidual
  rw [heatFlow_add_bounded hm₁ hm₂ hB₁ hB₂, heatFlow_const_mul,
    heatFlow_const_mul, heatFlow_barrierTimeRate_eq C hC hd hr hτ,
    heatFlow_pointSourceGaussianBarrier C hd hr hτ.le]
  dsimp only [barrierPropagatedRate]
  field_simp [hd.ne', hr.ne']
  ring

private theorem continuousOn_barrierPropagatedRate (C : ℝ) {a d s : ℝ}
    (ha : 0 < a) (hd : 0 < d) (x : ℝ) :
    ContinuousOn (barrierPropagatedRate C d s x) (Icc a s) := by
  intro r hr
  have hr₀ := ha.trans_le hr.1
  have hτ : 0 < s - r + r / (2 * d) :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) (by positivity)
  have hA : ContinuousAt (pointSourceGaussianAmplitude C d) r :=
    (hasDerivAt_pointSourceGaussianAmplitude C d hr₀).continuousAt
  have ht : ContinuousAt (fun v : ℝ => s - v + v / (2 * d)) r := by fun_prop
  have hK : ContinuousAt (fun v : ℝ => heatKernel (s - v + v / (2 * d)) x) r :=
    (continuousAt_heatKernel_variance hτ x).comp_of_eq ht rfl
  have hτ₁ : ContinuousAt (fun v : ℝ => -(1 : ℝ) / (2 * (s - v + v / (2 * d)))) r :=
    continuousAt_const.div (continuousAt_const.mul ht) (by positivity)
  have hτ₂ : ContinuousAt (fun v : ℝ => x ^ 2 / (2 * (s - v + v / (2 * d)) ^ 2)) r :=
    continuousAt_const.div (continuousAt_const.mul (ht.pow 2)) (by positivity)
  have hA' : ContinuousAt (fun v : ℝ => -(pointSourceGaussianAmplitude C d v) / (2 * v)) r :=
    hA.neg.div (continuousAt_const.mul continuousAt_id) (by positivity)
  exact ((hA'.mul hK).add
    (hA.mul (continuousAt_const.mul (hK.mul (hτ₁.add hτ₂))))).continuousWithinAt

/-- On a positive-time slab the classical Gaussian barrier satisfies the
mild heat equation with its computed heat residual as source. -/
theorem pointSourceGaussianBarrier_mild (C : ℝ) {a d s : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hd : 0 < d) (has : a ≤ s) (x : ℝ) :
    pointSourceGaussianBarrier C d s x =
      heatFlow (pointSourceGaussianBarrier C d a) (s - a) x +
        heatDuhamel (fun p => pointSourceGaussianResidual C d p.1 p.2) a s x := by
  let G : ℝ → ℝ := fun v => pointSourceGaussianAmplitude C d v *
    heatKernel (s - v + v / (2 * d)) x
  have hderiv (r : ℝ) (hr : r ∈ Icc a s) :
      HasDerivAt G (barrierPropagatedRate C d s x r) r := by
    apply hasDerivAt_barrierPropagated C (ha.trans_le hr.1) _ x
    have hr₀ := ha.trans_le hr.1
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) (by positivity)
  have hint : IntervalIntegrable (barrierPropagatedRate C d s x) volume a s :=
    (continuousOn_barrierPropagatedRate C ha hd x).intervalIntegrable_of_Icc has
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hderiv r (by simpa only [uIcc_of_le has] using hr)) hint
  have hright : G s = pointSourceGaussianBarrier C d s x := by
    simpa only [G, sub_self, zero_add] using (barrier_eq_kernel C hd (ha.trans_le has) x).symm
  have hleft : G a = heatFlow (pointSourceGaussianBarrier C d a) (s - a) x :=
    (heatFlow_pointSourceGaussianBarrier C hd ha (sub_nonneg.mpr has) x).symm
  have hEq :
      heatDuhamel (fun p => pointSourceGaussianResidual C d p.1 p.2) a s x =
        ∫ v in Ioo a s, barrierPropagatedRate C d s x v := by
    unfold heatDuhamel
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun r hr => heatFlow_gaussianResidual_eq C hC hd (ha.trans hr.1) hr.2 x)
  rw [intervalIntegral.integral_of_le has, integral_Ioc_eq_integral_Ioo, ← hEq,
    hright, hleft] at he
  linarith

private theorem abs_gaussianResidual_le (C : ℝ) {d a r : ℝ} (hC : 0 ≤ C)
    (hd : 0 < d) (ha : 0 < a) (har : a ≤ r) (x : ℝ) :
    |pointSourceGaussianResidual C d r x| ≤ |1 - 2 * d| * (C / a ^ 2) + (d / a) * (C / a) := by
  have hr := ha.trans_le har
  have hc : C / r ≤ C / a := div_le_div_of_nonneg_left hC ha har
  have hd' : d / r ≤ d / a := div_le_div_of_nonneg_left hd.le ha har
  have h := abs_add_le ((1 - 2 * d) * barrierTimeRate C d r x)
    ((-d / r) * pointSourceGaussianBarrier C d r x)
  unfold pointSourceGaussianResidual
  refine h.trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_barrierTimeRate_le C hC hd hr x).trans
      (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ ha.le har _))) (abs_nonneg _)
  · rw [abs_mul, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ d / r),
      abs_of_nonneg (barrier_nonneg C d hC hr x)]
    exact mul_le_mul hd' ((barrier_le_amplitude C hC hd hr x).trans hc)
      (barrier_nonneg C d hC hr x) (by positivity)

private theorem heatDuhamel_translate_time (g : ℝ × ℝ → ℝ) (a : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (x : ℝ) :
    heatDuhamel (fun p => g (p.1 + a, p.2)) 0 s x = heatDuhamel g a (s + a) x := by
  rw [heatDuhamel_eq_intervalIntegral _ hs,
    heatDuhamel_eq_intervalIntegral _ (by linarith : a ≤ s + a)]
  have h := intervalIntegral.integral_comp_add_right
    (fun r => heatFlow (fun z => g (r, z)) (s + a - r) x) (a := 0) (b := s) a
  simpa only [zero_add, show ∀ v : ℝ, s + a - (v + a) = s - v by intro v; ring,
    Function.comp_apply] using h

private theorem heatFlow_sub_forBarrier {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) (t x : ℝ) :
    heatFlow (fun y => f y - g y) t x = heatFlow f t x - heatFlow g t x := by
  have hneg : heatFlow (fun y => -g y) t x = -heatFlow g t x := by
    simpa only [neg_one_mul] using heatFlow_const_mul g (-1) t x
  have hN' : ∀ y, |-g y| ≤ N := fun y => by rw [abs_neg]; exact hN y
  simpa only [sub_eq_add_neg, hneg] using heatFlow_add_bounded hf hg.neg hM hN' t x

/-- A shifted Gaussian supersolution dominates a Gaussian-regularized
point-source solution whenever it dominates the initial mollification. -/
theorem IsRegularizedPointSource.le_shiftedGaussianBarrier {q ε C d : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε 0 u) (hq : 0 ≤ q) (hε : 0 < ε)
    (hC : 0 < C) (hd : 0 < d) (hd₁ : d ≤ 1 / 2)
    (hscale : q * Real.sqrt ε ≤ C * Real.sqrt (2 * Real.pi))
    (hSuper : ∀ {r : ℝ}, 0 < r → ∀ x,
      0 ≤ pointSourceGaussianResidual C d r x + (1 / 2 : ℝ) * pointSourceGaussianBarrier C d r x ^ 2)
    {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : u (s, x) ≤ pointSourceGaussianBarrier C d (s + ε) x := by
  let b : ℝ × ℝ → ℝ := fun p => pointSourceGaussianBarrier C d (p.1 + ε) p.2
  let R : ℝ × ℝ → ℝ := fun p => pointSourceGaussianResidual C d (p.1 + ε) p.2
  let F : ℝ → ℝ := fun z => b (0, z)
  let f : ℝ → ℝ := fun z => q * heatKernel ε z
  let w : ℝ × ℝ → ℝ := fun p => b p - u p
  let g : ℝ × ℝ → ℝ := fun p => R p - (-(1 / 2 : ℝ) * u p ^ 2)
  let c : ℝ × ℝ → ℝ := fun p => (b p + u p) / 2
  let B := C / ε
  let U := q * heatKernel ε 0
  let N := |1 - 2 * d| * (C / ε ^ 2) + (d / ε) * (C / ε)
  let κ := 1 + (B + U) / 2
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hU₀ : 0 ≤ U := mul_nonneg hq (heatKernel_nonneg _ _)
  have hN₀ : 0 ≤ N := by dsimp [N]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have harg : Measurable (fun p : ℝ × ℝ => (p.1 + ε, p.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  have hb : Measurable b := by
    change Measurable ((fun p : ℝ × ℝ => pointSourceGaussianBarrier C d p.1 p.2) ∘
      (fun p : ℝ × ℝ => (p.1 + ε, p.2)))
    exact (measurable_pointSourceGaussianBarrier C d).comp harg
  have hR : Measurable R := by
    change Measurable ((fun p : ℝ × ℝ => pointSourceGaussianResidual C d p.1 p.2) ∘
      (fun p : ℝ × ℝ => (p.1 + ε, p.2)))
    exact (measurable_pointSourceGaussianResidual C d).comp harg
  have harg' : Measurable (fun z : ℝ => ((0 : ℝ), z)) := measurable_const.prodMk measurable_id
  have hF : Measurable F := hb.comp harg'
  have hf : Measurable f := (continuous_heatKernel hε).measurable.const_mul q
  have hB (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : b (r, z) ∈ Icc 0 B := by
    have hp : 0 < r + ε := by positivity
    exact ⟨barrier_nonneg C d hC.le hp z,
      (barrier_le_amplitude C hC.le hd hp z).trans
        (div_le_div_of_nonneg_left hC.le hε (by linarith))⟩
  have hU (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : u (r, z) ∈ Icc 0 U :=
    hu.uniform_bound hq hε hr z
  have hFB (z : ℝ) : |F z| ≤ B := by
    simpa only [F, abs_of_nonneg (hB 0 le_rfl z).1] using (hB 0 le_rfl z).2
  have hfB (z : ℝ) : |f z| ≤ U := by
    dsimp [f, U]
    rw [abs_of_nonneg (mul_nonneg hq (heatKernel_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hε _) hq
  have hRB (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : |R (r, z)| ≤ N :=
    abs_gaussianResidual_le C hC.le hd hε (by linarith) z
  have hSq (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : |-(1 / 2 : ℝ) * u (r, z) ^ 2| ≤ (1 / 2 : ℝ) * U ^ 2 := by
    rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num, abs_of_nonneg (sq_nonneg (u (r, z)))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hU r hr z).1 (hU r hr z).2 2) (by norm_num)
  have hInit (z : ℝ) : 0 ≤ F z - f z := by
    apply sub_nonneg.mpr
    simpa only [F, b, f, zero_add] using pointSourceHeatKernel_le_gaussianBarrier hq hε hd₁ hscale z
  have hDb (r : ℝ) (hr : 0 ≤ r) (z : ℝ) :
      b (r, z) = heatFlow F r z + heatDuhamel R 0 r z := by
    have h := pointSourceGaussianBarrier_mild C hC.le hε hd (show ε ≤ r + ε by linarith) z
    rw [show r + ε - ε = r by ring] at h
    have he := heatDuhamel_translate_time (fun p => pointSourceGaussianResidual C d p.1 p.2) ε hr z
    simpa only [b, F, R, zero_add, he] using h
  have hDu (r : ℝ) (hr : 0 ≤ r) (z : ℝ) :
      u (r, z) = heatFlow f r z +
        heatDuhamel (fun p => -(1 / 2 : ℝ) * u p ^ 2) 0 r z := by
    rw [(hu.2 r hr z).2.2, quadraticAbsorptionMap, heatDuhamel_const_mul, sub_zero]
    simp only [f, sub_eq_add_neg, neg_mul, neg_zero, add_zero]
  have hDw (r : ℝ) (hr : r ∈ Icc 0 s) (z : ℝ) :
      w (r, z) = heatFlow (fun y => F y - f y) r z + heatDuhamel g 0 r z := by
    dsimp only [w, g]
    rw [hDb r hr.1 z, hDu r hr.1 z, heatFlow_sub_forBarrier hF hf hFB hfB,
      heatDuhamel_sub_bounded hR ((hu.1.pow_const 2).const_mul (-(1 / 2 : ℝ)))
        (fun v hv => hRB v hv.1.le) (fun v hv => hSq v hv.1.le)]
    ring
  have hSmall : κ * ((1 - Real.exp (κ * (0 - s))) / κ) < 1 := by
    calc
      _ = 1 - Real.exp (κ * (0 - s)) := by field_simp [hκ.ne']
      _ < _ := by linarith [Real.exp_pos (κ * (0 - s))]
  have hw₀ := mildHeat_nonneg_of_dampedKilling (hF.sub hf) hInit (hb.sub hu.1)
    (hR.sub ((hu.1.pow_const 2).const_mul (-(1 / 2 : ℝ)))) (c := c) hs hκ hκ.le
    (N := N + (1 / 2 : ℝ) * U ^ 2) (by positivity) hSmall
    (fun z => (abs_sub _ _).trans (add_le_add (hFB z) (hfB z)))
    (fun v hv z => (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (hB v hv.1 z).1]; exact (hB v hv.1 z).2)
      (by rw [abs_of_nonneg (hU v hv.1 z).1]; exact (hU v hv.1 z).2)))
    (fun v hv z => (abs_sub _ _).trans (add_le_add (hRB v hv.1.le z) (hSq v hv.1.le z)))
    (fun v hv z => by simpa only [sub_zero] using hDw v hv z)
    (fun v hv z => by
      have hb₀ := hB v hv.1.le z
      have hu₀ := hU v hv.1.le z
      constructor <;> dsimp [c, κ] <;> linarith [hb₀.1, hb₀.2, hu₀.1, hu₀.2])
    (fun v hv z => by
      have h := hSuper (show 0 < v + ε by linarith [hv.1]) z
      dsimp only [c, w, g, R, b]
      nlinarith)
  exact sub_nonneg.mp (hw₀ s ⟨hs, le_rfl⟩ x)

/-- The archived uniform Gaussian upper envelope for the positive-time
point-source limit, with a constant independent of the mass parameter. -/
theorem exists_pointSourceLimit_gaussianEnvelope {d : ℝ} (hd : 0 < d) (hd₁ : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∀ {q : ℝ}, 0 ≤ q → ∀ {u : ℝ × ℝ → ℝ},
      IsPointSourceLimit q 0 u → ∀ s > 0, ∀ x, u (s, x) ≤ pointSourceGaussianBarrier C d s x := by
  obtain ⟨C, hC, hSuper⟩ := exists_pointSourceGaussianBarrier_supersolution hd hd₁
  refine ⟨C, hC, ?_⟩
  intro q hq u hu s hs x
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose V hV using fun n : ℕ => exists_isRegularizedPointSource hq (hr n) 0
  have hScale : ∀ᶠ n in atTop, q * Real.sqrt (r n) ≤ C * Real.sqrt (2 * Real.pi) := by
    have hconv : Tendsto (fun n => q * Real.sqrt (r n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using hr₀.sqrt.const_mul q
    exact (hconv.eventually (eventually_lt_nhds (by positivity : 0 < C * Real.sqrt (2 * Real.pi)))).mono
      (fun _ h => h.le)
  have harg : Tendsto (fun n => s + r n) atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add hr₀ (a := s)
  apply le_of_tendsto_of_tendsto (hu.tendsto_of_sequence hr hr₀ hV hs x)
    ((hasDerivAt_pointSourceGaussianBarrier_time C d hs x).continuousAt.tendsto.comp harg)
  exact hScale.mono fun n hn => (hV n).le_shiftedGaussianBarrier hq (hr n) hC hd hd₁.le hn
    (fun hr x => by rw [pointSourceGaussianResidual_eq_deriv C d hr]; exact hSuper hr x) hs.le x

end SBM

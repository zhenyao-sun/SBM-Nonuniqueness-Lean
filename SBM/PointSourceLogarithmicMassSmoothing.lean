import SBM.HeatFlowLogarithmicConjugation

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- The spatial Jacobian and the Gaussian reference density cancel in the
relative integral. -/
theorem integral_logarithmicHeatProfile (w : ℝ × ℝ → ℝ) {s : ℝ}
    (hs : 0 < s) :
    (∫ x, logarithmicHeatProfile w s x ∂pointSourceStandardGaussian) = ∫ y, w (s, y) := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  rw [integral_pointSourceStandardGaussian]
  have he (x : ℝ) : heatKernel 1 x * logarithmicHeatProfile w s x = r * w (s, r * x) := by
    change heatKernel 1 x * (r * w (s, r * x) / heatKernel 1 x) = _
    field_simp [(heatKernel_pos zero_lt_one x).ne']
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => w (s, y)),
    abs_of_pos (inv_pos.mpr hr), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- Relative Gaussian L² controls physical mass with constant one. -/
theorem abs_integral_le_norm_logarithmicHeatProfile {w : ℝ × ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hw : MemLp (logarithmicHeatProfile w s) 2 pointSourceStandardGaussian) :
    |∫ y, w (s, y)| ≤ ‖hw.toLp (logarithmicHeatProfile w s)‖ := by
  let U := hw.toLp (logarithmicHeatProfile w s)
  let one := (memLp_const (p := 2) (μ := pointSourceStandardGaussian) (1 : ℝ)).toLp (fun _ => 1)
  have hone : ∀ᵐ x ∂pointSourceStandardGaussian, one x = 1 :=
    (memLp_const (p := 2) (μ := pointSourceStandardGaussian) (1 : ℝ)).coeFn_toLp
  have hsquare : ‖one‖ ^ 2 = 1 := by
    rw [gaussianL2_norm_sq, integral_congr_ae (f := fun x => one x ^ 2) (g := fun _ => 1)
      (hone.mono fun x hx => by change one x ^ 2 = 1; rw [hx, one_pow])]
    simp
  have honen : ‖one‖ = 1 := by nlinarith [norm_nonneg one]
  have hinner : ⟪U, one⟫_ℝ = ∫ x, logarithmicHeatProfile w s x ∂pointSourceStandardGaussian := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hone] with x hx hx'
    change U x = logarithmicHeatProfile w s x at hx
    rw [hx, hx']
    simp [RCLike.inner_apply]
  rw [← integral_logarithmicHeatProfile w hs, ← hinner]
  simpa only [Real.norm_eq_abs, honen, mul_one] using norm_inner_le_norm (𝕜 := ℝ) U one

/-- Free heat smoothing for the actual finite/infinite difference from an
arbitrary positive intermediate time. -/
theorem pointSource_difference_le_heatFlow {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    {q : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    {a s : ℝ} (ha : 0 < a) (has : a < s) (x : ℝ) :
    let w := fun p => infinitePointSource F p - v p
    w (s, x) ≤ heatFlow (fun y => w (a, y)) (s - a) x := by
  let U := infinitePointSource F
  let w := fun p => U p - v p
  let A := fun p => (U p + v p) / 2
  have h := pointSource_difference_linear_mild hF hFB hconv hq hv ha has x
  change w (s, x) = heatFlow (fun y => w (a, y)) (s - a) x -
    heatDuhamel (fun p => A p * w p) a s x at h
  have hsource : 0 ≤ heatDuhamel (fun p => A p * w p) a s x := by
    unfold heatDuhamel
    apply integral_nonneg_of_ae
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
    apply heatFlow_nonneg_of_nonneg
    intro y
    have hr₀ := ha.trans hr.1
    have hU : 0 ≤ U (r, y) := div_nonneg (hFB _).1 hr₀.le
    have hV := (hv.2.1 r hr₀ y).1
    have hw : 0 ≤ w (r, y) := sub_nonneg.mpr (finitePointSource_le_infinite hconv hq hv hr₀ y)
    exact mul_nonneg (div_nonneg (add_nonneg hU hV) (by norm_num)) hw
  change w (s, x) ≤ heatFlow (fun y => w (a, y)) (s - a) x
  rw [h]
  exact sub_le_self _ hsource

/-- The terminal half-step reduces the uniform point-source profile error
to the Gaussian L² norm at the preceding half-time. -/
theorem pointSource_timeOneError_le_relativeHalfTime {F : ℝ → ℝ} (hF : Continuous F)
    {B C d : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B) (hd : 1 / 4 < d)
    (hbar : ∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit 1 0 v) {s : ℝ} (hs : 0 < s)
    {u : ℝ × ℝ → ℝ} (hu : IsPointSourceLimit (Real.sqrt s) 0 u) :
    let w := fun p => infinitePointSource F p - v p
    ∃ hw : MemLp (logarithmicHeatProfile w (s / 2)) 2 pointSourceStandardGaussian,
      ∀ x, F x - u (1, x) ∈
        Icc 0 ((s * heatKernel (s / 2) 0) * ‖hw.toLp (logarithmicHeatProfile w (s / 2))‖) := by
  let w := fun p => infinitePointSource F p - v p
  let a := s / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have has : a < s := by dsimp [a]; linarith
  have hr := Real.sqrt_pos.mpr hs
  have hw : MemLp (logarithmicHeatProfile w a) 2 pointSourceStandardGaussian :=
    memLp_pointSource_difference_relative hF hd hbar hconv zero_le_one hv ha
  refine ⟨hw, fun x => ?_⟩
  have hW (r : ℝ) (hr : 0 < r) (y : ℝ) : 0 ≤ w (r, y) :=
    sub_nonneg.mpr (finitePointSource_le_infinite hconv zero_le_one hv hr y)
  have hEq : F x - u (1, x) = s * w (s, Real.sqrt s * x) := by
    have hscale := hv.parabolic_scale (by simpa only [one_mul] using hu) zero_le_one hr zero_lt_one x
    rw [mul_one, Real.sq_sqrt hs.le] at hscale
    change _ = s * (infinitePointSource F (s, Real.sqrt s * x) - v (s, Real.sqrt s * x))
    rw [mul_sub, hscale, infinitePointSource]
    change F x - u (1, x) = s * (F (Real.sqrt s * x / Real.sqrt s) / s) - u (1, x)
    rw [mul_div_cancel_left₀ _ hr.ne']
    field_simp
  rw [hEq]
  refine ⟨mul_nonneg hs.le (hW s hs _), ?_⟩
  have hmass := abs_integral_le_norm_logarithmicHeatProfile ha hw
  have hstep := pointSource_difference_le_heatFlow hF hFB hconv zero_le_one hv ha has (Real.sqrt s * x)
  have hmeas : Measurable (fun y => w (a, y)) := by
    exact ((hF.measurable.comp (measurable_id.div_const (Real.sqrt a))).div_const a).sub
      (hv.1.comp (measurable_const.prodMk measurable_id))
  have hInt : Integrable (fun y => w (a, y)) := by
    have hd₀ : 0 < d := by linarith
    refine ((integrable_exp_neg_mul_sq (div_pos hd₀ ha)).const_mul (C / a)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hW a ha y)]
    have hV := (hv.2.1 a ha y).1
    change infinitePointSource F (a, y) - v (a, y) ≤ _
    refine (sub_le_self _ hV).trans ?_
    change F (y / Real.sqrt a) / a ≤ (C / a) * Real.exp (-(d / a) * y ^ 2)
    have h := (hbar (y / Real.sqrt a)).2
    simp only [pointSourceGaussianBarrier, div_one] at h
    rw [div_pow, Real.sq_sqrt ha.le, show -d * (y ^ 2 / a) = -(d / a) * y ^ 2 by ring] at h
    exact (div_le_div_of_nonneg_right h ha.le).trans_eq (by ring)
  have hheat := abs_heatFlow_le_L1 (sub_pos.mpr has) (Real.sqrt s * x) hInt
  calc
    s * w (s, Real.sqrt s * x) ≤ s * heatFlow (fun y => w (a, y)) (s - a) (Real.sqrt s * x) :=
      mul_le_mul_of_nonneg_left hstep hs.le
    _ ≤ s * (heatKernel (s - a) 0 * (∫ y, |w (a, y)|)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hheat) hs.le
    _ ≤ _ := by
      have hn (y : ℝ) : |w (a, y)| = w (a, y) := abs_of_nonneg (hW a ha y)
      simp_rw [hn]
      rw [← mul_assoc, show s - a = s / 2 by dsimp [a]; ring]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmass)
        (mul_nonneg hs.le (heatKernel_nonneg _ _))

end SBM

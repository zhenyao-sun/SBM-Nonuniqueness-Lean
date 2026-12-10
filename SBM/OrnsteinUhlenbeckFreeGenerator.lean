import SBM.OrnsteinUhlenbeckStrongContinuity
import SBM.OrnsteinUhlenbeckTaylor

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

/-- The differential expression for the free OU generator in Gaussian
measure. -/
noncomputable def ouFreeDifferential (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (iteratedDeriv 2 f x - x * deriv f x) / 2

private theorem ouCoefficient_bounds {t : ℝ} (ht : 0 < t) :
    |ouMean t - 1| ≤ t / 2 ∧ ouVariance t ≤ t := by
  have hm : ouMean t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hm)]
  exact ⟨by unfold ouMean; linarith [Real.add_one_le_exp (-(t / 2))],
    by unfold ouVariance; linarith [Real.add_one_le_exp (-t)]⟩

private theorem abs_ou_affine_displacement_le {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (x z : ℝ) :
    |Real.sqrt (ouVariance t) * z + ouMean t * x - x| ≤ Real.sqrt t * (|x| + |z|) := by
  have ha := (ouCoefficient_bounds ht).1
  have hb := Real.sqrt_le_sqrt (ouCoefficient_bounds ht).2
  have hs : t ≤ Real.sqrt t := by
    have h := Real.sqrt_le_sqrt ht₁
    rw [Real.sqrt_one] at h
    calc
      t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht.le).symm
      _ ≤ Real.sqrt t := by rw [pow_two]; exact mul_le_of_le_one_left (Real.sqrt_nonneg _) h
  rw [show Real.sqrt (ouVariance t) * z + ouMean t * x - x =
    (ouMean t - 1) * x + Real.sqrt (ouVariance t) * z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (ha.trans (by linarith)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

private theorem abs_cube_add_le (x z : ℝ) : (|x| + |z|) ^ 3 ≤ 4 * (|x| ^ 3 + |z| ^ 3) := by
  nlinarith [mul_nonneg (sq_nonneg (|x| - |z|))
    (add_nonneg (abs_nonneg x) (abs_nonneg z))]

private noncomputable def ouCubicMoment : ℝ :=
  ∫ z, |z| ^ 3 ∂pointSourceStandardGaussian

private theorem ouCubicMoment_nonneg : 0 ≤ ouCubicMoment :=
  integral_nonneg fun z => pow_nonneg (abs_nonneg z) _

private noncomputable def ouTaylorAverage (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  let d := (ouMean t - 1) * x
  f x + d * deriv f x + (d ^ 2 + ouVariance t) * iteratedDeriv 2 f x / 2

private theorem ouAffineAverage_taylor_error (f : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 3 (f : ℝ → ℝ))
    {M : ℝ} (hM : 0 ≤ M) (h₃ : ∀ x, |iteratedDeriv 3 (f : ℝ → ℝ) x| ≤ M)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (x : ℝ) :
    |(ouAffineAverage f t x - ouTaylorAverage f t x) / t| ≤
      (M / 6 * 4) * Real.sqrt t * (|x| ^ 3 + ouCubicMoment) := by
  let μ := ouTransitionMeasure t x
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ouTransitionMeasure t x))
  let d : ℝ → ℝ := fun y => y - x
  let r : ℝ → ℝ := fun y => f y - (f x + d y * deriv f x +
    d y ^ 2 * iteratedDeriv 2 f x / 2)
  let Y : ℝ → ℝ := fun z => Real.sqrt (ouVariance t) * z + ouMean t * x
  have hMap : μ = Measure.map Y pointSourceStandardGaussian := ouTransitionMeasure_eq_map ht x
  have hYm : Measurable Y := by dsimp [Y]; fun_prop
  have hR : Measurable r := by
    unfold r d
    exact f.continuous.measurable.sub (by fun_prop)
  have hId : MemLp (fun y : ℝ => y) 2 μ := by
    unfold μ ouTransitionMeasure
    exact memLp_id_gaussianReal 2
  have hd : MemLp d 2 μ := hId.sub (memLp_const x)
  have hi := hd.integrable (by norm_num)
  have hiSq := hd.integrable_sq
  have hI : Integrable (fun y => f y) μ :=
    integrable_ouTransitionMeasure ht x (f.integrable (μ := pointSourceStandardGaussian))
  have hJ : Integrable (fun y => f x + d y * deriv f x) μ :=
    (integrable_const _).add (hi.mul_const _)
  have hJ₂ : Integrable (fun y => d y ^ 2 * iteratedDeriv 2 f x / 2) μ :=
    (hiSq.mul_const _).div_const _
  have hRem : |(ouAffineAverage f t x - ouTaylorAverage f t x) / t| =
      |∫ z, r (Y z) / t ∂pointSourceStandardGaussian| := by
    have he : ouAffineAverage f t x = ∫ y, f y ∂μ := by
      rw [hMap, integral_map hYm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
      rfl
    have hMd : (∫ y, d y ∂μ) = (ouMean t - 1) * x :=
      (integral_ouTransition_displacement ht x).1
    have hMd₂ : (∫ y, d y ^ 2 ∂μ) = ((ouMean t - 1) * x) ^ 2 + ouVariance t :=
      (integral_ouTransition_displacement ht x).2
    have hpoly : (∫ y, f x + d y * deriv f x + d y ^ 2 * iteratedDeriv 2 f x / 2 ∂μ) =
        ouTaylorAverage f t x := by
      rw [integral_add hJ hJ₂, integral_add (integrable_const _) (hi.mul_const (deriv f x)),
        integral_const, measureReal_univ_eq_one, one_smul, integral_mul_const, integral_div,
        integral_mul_const, hMd, hMd₂]
      rfl
    have hRint : (∫ y, r y ∂μ) = ouAffineAverage f t x - ouTaylorAverage f t x := by
      dsimp only [r]
      have hiP : Integrable (fun y => f x + d y * deriv f x + d y ^ 2 * iteratedDeriv 2 f x / 2) μ :=
        hJ.add hJ₂
      rw [integral_sub hI hiP, hpoly, he]
    rw [← hRint, hMap, integral_map hYm.aemeasurable hR.aestronglyMeasurable, integral_div]
  rw [hRem]
  have hp (z : ℝ) : |r (Y z) / t| ≤
      ((M / 6 * 4) * Real.sqrt t) * (|x| ^ 3 + |z| ^ 3) := by
    have h₁ := abs_taylor_two_le_of_third_bound hf h₃ x (Y z - x)
    rw [add_sub_cancel] at h₁
    change |r (Y z)| ≤ _ at h₁
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_ou_affine_displacement_le ht ht₁ x z) 3
    have hs : Real.sqrt t ^ 3 / t = Real.sqrt t := by
      rw [pow_succ, Real.sq_sqrt ht.le, mul_comm, mul_div_cancel_right₀ _ ht.ne']
    rw [abs_div, abs_of_pos ht]
    calc
      _ ≤ (M / 6) * (Real.sqrt t * (|x| + |z|)) ^ 3 / t :=
        div_le_div_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) ht.le
      _ = (M / 6 * Real.sqrt t) * (|x| + |z|) ^ 3 := by
        rw [mul_pow]
        calc
          _ = (M / 6 * (|x| + |z|) ^ 3) * (Real.sqrt t ^ 3 / t) := by ring
          _ = _ := by rw [hs]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (abs_cube_add_le x z) (by positivity)).trans_eq (by ring)
  have hiB := ((integrable_const (|x| ^ 3)).add
    (integrable_abs_pow_pointSourceStandardGaussian 3)).const_mul ((M / 6 * 4) * Real.sqrt t)
  have hiR := hiB.mono' ((hR.comp hYm).div_const t).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hp z)
  calc
    _ ≤ ∫ z, |r (Y z) / t| ∂pointSourceStandardGaussian := abs_integral_le_integral_abs
    _ ≤ ∫ z, ((M / 6 * 4) * Real.sqrt t) * (|x| ^ 3 + |z| ^ 3) ∂pointSourceStandardGaussian :=
      integral_mono hiR.abs hiB hp
    _ = _ := by
      rw [integral_const_mul,
        integral_add (integrable_const _) (integrable_abs_pow_pointSourceStandardGaussian 3),
        integral_const, measureReal_univ_eq_one, one_smul]
      rfl

theorem norm_gaussianL2_le_of_ae_bound {u v : GaussianL2} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂pointSourceStandardGaussian, |u x| ≤ c * |v x|) :
    ‖u‖ ≤ c * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow, gaussianL2_norm_sq u, gaussianL2_norm_sq v, ← integral_const_mul]
  refine integral_mono_ae (Lp.memLp u).integrable_sq ((Lp.memLp v).integrable_sq.const_mul _) ?_
  exact h.mono fun x hx => by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2

private theorem memLp_ou_weighted_function {g : ℝ → ℝ} (hgm : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (n : ℕ) :
    MemLp (fun x => x ^ n * g x) 2 pointSourceStandardGaussian := by
  refine ((memLp_abs_pow_pointSourceStandardGaussian n).const_mul M).mono'
    (((measurable_id.pow_const n).mul hgm).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (hM x) (pow_nonneg (abs_nonneg _) _)).trans_eq (mul_comm _ _)

private theorem ouMean_slope_zero :
    Tendsto (fun t : ℝ => (ouMean t - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 2))) := by
  have h : HasDerivAt ouMean (-(1 / 2)) 0 := by
    have a := ((hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)).neg.exp
    simpa [ouMean] using a
  convert h.tendsto_slope_zero_right using 1
  funext t
  simp [ouMean, div_eq_mul_inv, mul_comm]

private theorem ouVariance_slope_zero :
    Tendsto (fun t : ℝ => ouVariance t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h : HasDerivAt ouVariance 1 0 := by
    have a := (hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1
    simpa [ouVariance] using a
  simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm, ouVariance, neg_zero,
    Real.exp_zero, sub_self, sub_zero] using h.tendsto_slope_zero_right

private theorem ouDrift_sq_div_zero :
    Tendsto (fun t : ℝ => (ouMean t - 1) ^ 2 / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ouMean t - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => ouMean t - 1) := by unfold ouMean; fun_prop
    simpa [ouMean] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [zero_mul, pow_two, mul_div_assoc] using h.mul ouMean_slope_zero

set_option maxHeartbeats 500000 in
/-- The free generator on bounded (C^3) tests with bounded first three
derivatives, as a strong right difference quotient in Gaussian (L^2). -/
theorem tendsto_ouFreeL2_generator (f : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 3 (f : ℝ → ℝ))
    {M : ℝ} (hM : 0 ≤ M) (h₁ : ∀ x, |deriv (f : ℝ → ℝ) x| ≤ M)
    (h₂ : ∀ x, |iteratedDeriv 2 (f : ℝ → ℝ) x| ≤ M)
    (h₃ : ∀ x, |iteratedDeriv 3 (f : ℝ → ℝ) x| ≤ M) :
    ∃ hL : MemLp (ouFreeDifferential f) 2 pointSourceStandardGaussian,
      Tendsto (fun t : ℝ => t⁻¹ • (ouFreeL2Semigroup (Real.toNNReal t) (ouBoundedToLp f) - ouBoundedToLp f))
        (𝓝[>] (0 : ℝ)) (𝓝 (hL.toLp (ouFreeDifferential f))) := by
  let u : GaussianL2 := ouBoundedToLp f
  let d₁ : ℝ → ℝ := fun x => x * deriv f x
  let d₂ : ℝ → ℝ := fun x => x ^ 2 * iteratedDeriv 2 f x
  let d₀ : ℝ → ℝ := iteratedDeriv 2 f
  have hm₁ : Measurable (deriv (f : ℝ → ℝ)) := by
    simpa only [iteratedDeriv_one] using
      (hf.continuous_iteratedDeriv 1 (by norm_num)).measurable
  have hm₂ : Measurable d₀ := (hf.continuous_iteratedDeriv 2 (by norm_num)).measurable
  have h₀p : MemLp d₀ 2 pointSourceStandardGaussian := by
    simpa only [pow_zero, one_mul] using memLp_ou_weighted_function hm₂ h₂ 0
  have h₁p : MemLp d₁ 2 pointSourceStandardGaussian := by
    simpa only [pow_one] using memLp_ou_weighted_function hm₁ h₁ 1
  have h₂p : MemLp d₂ 2 pointSourceStandardGaussian := memLp_ou_weighted_function hm₂ h₂ 2
  have hL : MemLp (ouFreeDifferential f) 2 pointSourceStandardGaussian := by
    have he : ouFreeDifferential f = (fun x => (2 : ℝ)⁻¹ * (d₀ x - d₁ x)) := by
      funext x
      unfold ouFreeDifferential d₀ d₁
      ring
    rw [he]
    exact (h₀p.sub h₁p).const_mul ((2 : ℝ)⁻¹)
  refine ⟨hL, ?_⟩
  let D₀ : GaussianL2 := h₀p.toLp d₀
  let D₁ : GaussianL2 := h₁p.toLp d₁
  let D₂ : GaussianL2 := h₂p.toLp d₂
  let a : ℝ → ℝ := fun t => (ouMean t - 1) / t
  let b : ℝ → ℝ := fun t => ouVariance t / t / 2
  let c : ℝ → ℝ := fun t => (ouMean t - 1) ^ 2 / t / 2
  let S : ℝ → GaussianL2 := fun t => (a t • D₁ + c t • D₂) + b t • D₀
  let Q : ℝ → GaussianL2 := fun t => t⁻¹ • (ouFreeL2Semigroup (Real.toNNReal t) u - u)
  have htarget : ((-(1 / 2 : ℝ)) • D₁ + (0 : ℝ) • D₂) + (1 / 2 : ℝ) • D₀ =
      hL.toLp (ouFreeDifferential f) := by
    rw [zero_smul, add_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((-(1 / 2 : ℝ)) • D₁) ((1 / 2 : ℝ) • D₀),
      Lp.coeFn_smul (-(1 / 2 : ℝ)) D₁, Lp.coeFn_smul (1 / 2 : ℝ) D₀,
      h₁p.coeFn_toLp, h₀p.coeFn_toLp, hL.coeFn_toLp] with x ha h₁s h₀s h₁e h₀e he
    rw [ha, Pi.add_apply, h₁s, h₀s, Pi.smul_apply, Pi.smul_apply,
      show D₁ x = d₁ x from h₁e, show D₀ x = d₀ x from h₀e, he]
    simp only [smul_eq_mul, ouFreeDifferential, d₀, d₁]
    ring
  have hS : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 (hL.toLp (ouFreeDifferential f))) := by
    rw [← htarget]
    have ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 2))) := ouMean_slope_zero
    have hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := ouVariance_slope_zero.div_const _
    have hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa only [zero_div] using ouDrift_sq_div_zero.div_const 2
    have ha' := ha.smul (tendsto_const_nhds (x := D₁))
    have hb' := hb.smul (tendsto_const_nhds (x := D₀))
    have hc' := hc.smul (tendsto_const_nhds (x := D₂))
    exact (ha'.add hc').add hb'
  let H : ℝ → ℝ := fun x => |x| ^ 3 + ouCubicMoment
  have hH : MemLp H 2 pointSourceStandardGaussian :=
    (memLp_abs_pow_pointSourceStandardGaussian 3).add (memLp_const _)
  let V : GaussianL2 := hH.toLp H
  have hNorm : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖Q t - S t‖ ≤ (M / 6 * 4) * Real.sqrt t * ‖V‖ := by
    have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
    filter_upwards [hp, hlt] with t ht ht₁
    apply norm_gaussianL2_le_of_ae_bound (by positivity)
    have hu := BoundedContinuousFunction.coeFn_toLp 2 pointSourceStandardGaussian ℝ f
    have hfree := ouFreeL2_affineAverage_ae (Real.toNNReal t) f
    rw [Real.coe_toNNReal _ ht.le] at hfree
    filter_upwards [Lp.coeFn_sub (Q t) (S t), Lp.coeFn_smul t⁻¹ (ouFreeL2Semigroup (Real.toNNReal t) u - u),
      Lp.coeFn_sub (ouFreeL2Semigroup (Real.toNNReal t) u) u, hu, hfree,
      Lp.coeFn_add (a t • D₁ + c t • D₂) (b t • D₀), Lp.coeFn_add (a t • D₁) (c t • D₂),
      Lp.coeFn_smul (a t) D₁, Lp.coeFn_smul (c t) D₂, Lp.coeFn_smul (b t) D₀,
      h₁p.coeFn_toLp, h₂p.coeFn_toLp, h₀p.coeFn_toLp, hH.coeFn_toLp]
      with x hDiff hQ hSub hu hfRep hS₁ hS₂ hA hC hB hD₁ hD₂ hD₀ hV
    have hQe : Q t x = t⁻¹ * (ouAffineAverage f t x - f x) := by
      change (t⁻¹ • (ouFreeL2Semigroup (Real.toNNReal t) u - u)) x = _
      rw [hQ, Pi.smul_apply, smul_eq_mul, hSub, Pi.sub_apply,
        show ouFreeL2Semigroup (Real.toNNReal t) u x = _ from hfRep, show u x = f x from hu]
    have hSe : S t x = (a t * d₁ x + c t * d₂ x) + b t * d₀ x := by
      change ((a t • D₁ + c t • D₂) + b t • D₀) x = _
      rw [hS₁, Pi.add_apply, hS₂, Pi.add_apply, hA, hC, hB, Pi.smul_apply, Pi.smul_apply,
        Pi.smul_apply, show D₁ x = d₁ x from hD₁, show D₂ x = d₂ x from hD₂,
        show D₀ x = d₀ x from hD₀]
      rfl
    rw [hDiff, Pi.sub_apply, hQe, hSe, show V x = H x from hV,
      abs_of_nonneg (add_nonneg (pow_nonneg (abs_nonneg _) _) ouCubicMoment_nonneg)]
    have heq : t⁻¹ * (ouAffineAverage f t x - f x) - ((a t * d₁ x + c t * d₂ x) + b t * d₀ x) =
        (ouAffineAverage f t x - ouTaylorAverage f t x) / t := by
      dsimp [a, b, c, d₁, d₂, d₀, ouTaylorAverage]
      ring
    rw [heq]
    exact ouAffineAverage_taylor_error f hf hM h₃ ht ht₁.le x
  have hc : Tendsto (fun t : ℝ => (M / 6 * 4) * Real.sqrt t * ‖V‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hC : Continuous (fun t : ℝ => (M / 6 * 4) * Real.sqrt t * ‖V‖) := by fun_prop
    simpa only [Real.sqrt_zero, mul_zero, zero_mul] using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
  have hErr : Tendsto (fun t : ℝ => Q t - S t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hNorm hc
  simpa only [sub_add_cancel, zero_add] using hErr.add hS

end SBM

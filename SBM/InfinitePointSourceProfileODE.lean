import SBM.HeatFlowInitialDerivative

open MeasureTheory Filter Set
open scoped Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem tendsto_short_heatDuhamel_div {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hc : ∀ x : ℝ, ContinuousAt g (1, x)) {M : ℝ}
    (hM : ∀ v ∈ Icc (1 : ℝ) 2, ∀ y, |g (v, y)| ≤ M) (x : ℝ) :
    Tendsto (fun t : ℝ => heatDuhamel g 1 (1 + t) x / t) (𝓝[>] 0)
      (𝓝 (g (1, x))) := by
  let A (t r : ℝ) := heatFlow (fun y => g (1 + t * r, y)) (1 + t - (1 + t * r)) x
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := by
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact hp.and ((eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds)
  have htime (t r : ℝ) (ht : 0 < t ∧ t < 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
      1 + t * r ∈ Icc (1 : ℝ) 2 := by
    refine ⟨by nlinarith [mul_pos ht.1 hr.1], ?_⟩
    have h := mul_lt_mul_of_pos_left hr.2 ht.1
    linarith
  have hAlim (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun t => A t r) (𝓝[>] 0) (𝓝 (g (1, x))) := by
    have hlag (t : ℝ) (ht : 0 < t) : 0 < 1 + t - (1 + t * r) := by
      have h := mul_lt_mul_of_pos_left hr.2 ht
      linarith
    let G (t z : ℝ) := g (1 + t * r, Real.sqrt (1 + t - (1 + t * r)) * z + x)
    have he : (∫ z, g (1, x) ∂pointSourceStandardGaussian) = g (1, x) := by simp
    rw [← he]
    refine (tendsto_integral_filter_of_dominated_convergence
      (μ := pointSourceStandardGaussian) (F := G) (f := fun _ => g (1, x)) (fun _ => M) ?_ ?_
        (integrable_const _) ?_).congr' ?_
    · exact Eventually.of_forall fun t => (hg.comp (by
        fun_prop)).aestronglyMeasurable
    · exact hsmall.mono fun t ht => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact hM _ (htime t r ht hr) _
    · refine ae_of_all _ fun z => ?_
      have hp : Continuous (fun t : ℝ =>
          (1 + t * r, Real.sqrt (1 + t - (1 + t * r)) * z + x)) := by fun_prop
      have h := hp.tendsto (0 : ℝ)
      simp only [zero_mul, add_zero, sub_self, Real.sqrt_zero, zero_add] at h
      exact ((hc x).tendsto.comp h).mono_left nhdsWithin_le_nhds
    · exact hsmall.mono fun t ht => (heatFlow_eq_standardGaussian (fun y => g (1 + t * r, y)) (hlag t ht.1) x).symm
  have hA : Tendsto (fun t => ∫ r in Ioo (0 : ℝ) 1, A t r) (𝓝[>] 0) (𝓝 (g (1, x))) := by
    have he : (∫ _r in Ioo (0 : ℝ) 1, g (1, x)) = g (1, x) := by simp
    rw [← he]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall fun t =>
        ((measurable_heatFlow_source_varying hg (1 + t)).comp
          (measurable_const.prodMk (show Measurable (fun r : ℝ => 1 + t * r) by fun_prop))).aestronglyMeasurable
    · exact hsmall.mono fun t ht => (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        rw [Real.norm_eq_abs]
        exact abs_heatFlow_le (hg.comp (measurable_const.prodMk measurable_id))
          (hM _ (htime t r ht hr)) _ _
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · exact (ae_restrict_mem measurableSet_Ioo).mono hAlim
  refine hA.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  let f (v : ℝ) := heatFlow (fun y => g (v, y)) (1 + t - v) x
  calc
    (∫ r in Ioo (0 : ℝ) 1, A t r) = ∫ r in (0 : ℝ)..1, f (1 + t * r) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = t⁻¹ * (∫ v in (1 : ℝ)..(1 + t), f v) := by
      rw [intervalIntegral.integral_comp_add_mul f ht₀.ne', mul_zero, mul_one, add_zero, smul_eq_mul]
    _ = heatDuhamel g 1 (1 + t) x / t := by
      rw [heatDuhamel_eq_intervalIntegral g (by linarith), div_eq_inv_mul]

private theorem hasDerivAt_infinitePointSource_time_one {F : ℝ → ℝ}
    (hf : Differentiable ℝ F) (x : ℝ) :
    HasDerivAt (fun s => infinitePointSource F (s, x)) (-F x - x * deriv F x / 2) 1 := by
  have h := Real.hasDerivAt_sqrt (x := 1) one_ne_zero
  have hr : HasDerivAt (fun s : ℝ => x / Real.sqrt s) (-x / 2) 1 := by
    convert (hasDerivAt_const (1 : ℝ) x).div h (by simp) using 1
    simp only [Real.sqrt_one, zero_mul, zero_sub, one_pow, div_one]
    ring
  have hF := (hf x).hasDerivAt
  have h₀ : x / Real.sqrt 1 = x := by simp
  rw [← h₀] at hF
  have ha := hF.comp (1 : ℝ) hr
  convert ha.div (hasDerivAt_id (1 : ℝ)) one_ne_zero using 1
  simp only [Function.comp_apply, id_eq, h₀, mul_one, one_pow, div_one]
  ring

/-- The nonlinear self-similar profile equation follows from the positive-time
restart and exact short-time heat and absorption derivatives. -/
theorem infinitePointSource_profile_ode {F : ℝ → ℝ}
    (hF : Continuous F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hrestart : ∀ a > 0, ∀ s > a, ∀ x, infinitePointSource F (s, x) =
      quadraticAbsorptionMap (fun z => infinitePointSource F (a, z))
        (infinitePointSource F) a s x) :
    ContDiff ℝ 2 F ∧ ∀ x, deriv (deriv F) x + x * deriv F x + 2 * F x - F x ^ 2 = 0 := by
  obtain ⟨hdF, _, D, _, hD⟩ := infinitePointSource_profile_firstDerivative hF hB hrestart
  obtain ⟨h₂, E, _, hE⟩ := infinitePointSource_profile_secondDerivative hF hB hrestart
  refine ⟨h₂, fun x => ?_⟩
  let u := infinitePointSource F
  have hu : Measurable u :=
    (hF.measurable.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst))).div
      measurable_fst
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let g : ℝ × ℝ → ℝ := fun p => u p ^ 2
  have hg : Measurable g := hu.pow_const 2
  have hgc (y : ℝ) : ContinuousAt g (1, y) := by
    change ContinuousAt (fun p : ℝ × ℝ => (F (p.2 / Real.sqrt p.1) / p.1) ^ 2) (1, y)
    have harg : ContinuousAt (fun p : ℝ × ℝ => p.2 / Real.sqrt p.1) (1, y) :=
      continuous_snd.continuousAt.div (Real.continuous_sqrt.comp continuous_fst).continuousAt (by simp)
    exact ((hF.continuousAt.comp harg).div continuous_fst.continuousAt (by simp)).pow 2
  have hgb (v : ℝ) (hv : v ∈ Icc (1 : ℝ) 2) (y : ℝ) : |g (v, y)| ≤ B ^ 2 := by
    have hv₀ : 0 < v := zero_lt_one.trans_le hv.1
    change |(F (y / Real.sqrt v) / v) ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (F (y / Real.sqrt v) / v), abs_div, abs_of_pos hv₀]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hv₀.le)
      ((div_le_div_of_nonneg_right (hB _) hv₀.le).trans (div_le_self hB₀ hv.1)) 2
  have hheat := tendsto_heatFlow_initialDerivative h₂ hB hD hE x
  have habs := tendsto_short_heatDuhamel_div hg hgc hgb x
  have htime : Tendsto (fun t : ℝ => (u (1 + t, x) - u (1, x)) / t) (𝓝[>] 0)
      (𝓝 (-F x - x * deriv F x / 2)) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_infinitePointSource_time_one hdF x).tendsto_slope_zero_right
  have h := hheat.sub (habs.const_mul (1 / 2 : ℝ))
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (heatFlow F t x - F x) / t -
      (1 / 2 : ℝ) * (heatDuhamel g 1 (1 + t) x / t) = (u (1 + t, x) - u (1, x)) / t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hval : ∀ y, u (1, y) = F y := fun y => by simp [u, infinitePointSource]
    have hEq := hrestart 1 zero_lt_one (1 + t) (by linarith [show 0 < t from ht]) x
    change u (1 + t, x) = quadraticAbsorptionMap (fun z => u (1, z)) u 1 (1 + t) x at hEq
    simp only [quadraticAbsorptionMap, hval, add_sub_cancel_left] at hEq
    rw [hEq, hval]
    ring
  have hEq := tendsto_nhds_unique htime (h.congr' he)
  change -F x - x * deriv F x / 2 = deriv (deriv F) x / 2 - (1 / 2 : ℝ) * g (1, x) at hEq
  have hg₁ : g (1, x) = F x ^ 2 := by simp [g, u, infinitePointSource]
  rw [hg₁] at hEq
  linarith

/-- The actual uniform infinite-strength limit has the nonlinear
self-similar profile ODE and retains the Gaussian envelope. -/
theorem exists_pointSourceProfile_ode {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ C * Real.exp (-d * x ^ 2)) ∧
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, F x - u (1, x) ∈ Icc 0 e) ∧
      ∀ x, deriv (deriv F) x + x * deriv F x + 2 * F x - F x ^ 2 = 0 := by
  obtain ⟨C, hC, L, F, hF, hbar, hconv, hrestart⟩ := exists_pointSourceProfile_restart hd hd'
  have hbar' (x : ℝ) : 0 ≤ F x ∧ F x ≤ C * Real.exp (-d * x ^ 2) := by
    simpa only [pointSourceGaussianBarrier, div_one] using hbar x
  have hB (x : ℝ) : |F x| ≤ C := by
    rw [abs_of_nonneg (hbar' x).1]
    exact (hbar' x).2.trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg x))))
  obtain ⟨h₂, hode⟩ := infinitePointSource_profile_ode hF.continuous hB hrestart
  exact ⟨C, hC, F, h₂, hbar', hconv, hode⟩

end SBM

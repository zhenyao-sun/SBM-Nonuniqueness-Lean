import SBM.QuadraticAbsorption
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace SBM

open private integrable_heatKernel_mul_bounded from SBM.QuadraticAbsorption

/-- The entropy test can be chosen to equal one on the central half
interval and to satisfy the square-root bound on its second derivative. -/
theorem exists_criticalWeightedEntropyTest :
    ∃ (φ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ φ ∧ 0 ≤ C ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, |x| ≤ 1 / 2 → φ x = 1) ∧
      (∀ x, 1 ≤ |x| → φ x = 0) ∧
      ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ (x : ℝ) := b x ^ 4
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hd₁ : ContDiff ℝ ∞ (deriv (b : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp hb).2
  have hd₂ : ContDiff ℝ ∞ (deriv (deriv (b : ℝ → ℝ))) := (contDiff_infty_iff_deriv.mp hd₁).2
  obtain ⟨B, hB⟩ := hd₁.continuous.abs.bddAbove_range_of_hasCompactSupport
    (b.hasCompactSupport.deriv.abs)
  obtain ⟨D, hD⟩ := hd₂.continuous.abs.bddAbove_range_of_hasCompactSupport
    (b.hasCompactSupport.deriv.deriv.abs)
  have hB' (x : ℝ) : |deriv (b : ℝ → ℝ) x| ≤ B := hB (mem_range_self x)
  have hD' (x : ℝ) : |deriv (deriv (b : ℝ → ℝ)) x| ≤ D := hD (mem_range_self x)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD' 0)
  refine ⟨φ, 12 * B ^ 2 + 4 * D, hb.pow 4, by positivity,
    fun x ↦ ⟨by dsimp [φ]; positivity, ?_⟩, ?_, ?_, ?_⟩
  · exact pow_le_one₀ (b.nonneg' x) b.le_one
  · intro x hx
    have he : b x = 1 := b.one_of_mem_closedBall (by simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx)
    simp [φ, he]
  · intro x hx
    have he : b x = 0 := b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hx)
    simp [φ, he]
  · intro x
    have hb₀ := b.nonneg' x
    have hb₁ : b x ≤ 1 := b.le_one
    have hdiff : ∀ y, DifferentiableAt ℝ (b : ℝ → ℝ) y := hb.differentiable (by simp)
    have hdiff' : DifferentiableAt ℝ (deriv (b : ℝ → ℝ)) x := hd₁.differentiable (by simp) x
    have hderiv : deriv φ = fun y ↦ 4 * (b y ^ 3 * deriv (b : ℝ → ℝ) y) := by
      funext y
      have h := ((hdiff y).hasDerivAt.pow 4).deriv
      simpa [φ, mul_assoc] using h
    have hd : deriv (deriv φ) x =
        b x ^ 2 * (12 * (deriv (b : ℝ → ℝ) x) ^ 2 +
          4 * b x * deriv (deriv (b : ℝ → ℝ)) x) := by
      rw [hderiv]
      have hr := ((((hdiff x).hasDerivAt.pow 3).mul hdiff'.hasDerivAt).const_mul (4 : ℝ)).deriv
      simp only [Pi.pow_apply, Pi.mul_apply] at hr
      rw [hr]
      simp only [Nat.cast_ofNat, show 3 - 1 = (2 : ℕ) by decide]
      ring
    have hsqrt : Real.sqrt (φ x) = b x ^ 2 := by
      change Real.sqrt (b x ^ 4) = _
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sqrt_sq (sq_nonneg _)]
    rw [hd, hsqrt, abs_mul, abs_of_nonneg (sq_nonneg (b x)), mul_comm (12 * B ^ 2 + 4 * D)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (12 : ℝ)),
      abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)), abs_of_nonneg hb₀, abs_of_nonneg (sq_nonneg _)]
    have hBsq : (deriv (b : ℝ → ℝ) x) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (deriv (b : ℝ → ℝ) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB' x) _
    have hbD : b x * |deriv (deriv (b : ℝ → ℝ)) x| ≤ D :=
      (mul_le_mul_of_nonneg_left (hD' x) hb₀).trans (mul_le_of_le_one_left hD₀ hb₁)
    linarith

/-- Explicit lower bound for the heat evolution of any nonnegative test
that equals one on the central half interval. -/
theorem criticalWeightedTest_heatFlow_lower {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    {t x R : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) (hx : |x| ≤ R) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(R + 1 / 2) ^ 2) ≤ heatFlow φ t x := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(R + 1 / 2) ^ 2)
  let J := Icc (-(1 / 2) : ℝ) (1 / 2)
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1
  have hR : 0 ≤ R := (abs_nonneg _).trans hx
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hInt := integrable_heatKernel_mul_bounded hφ (fun y ↦ by
    rw [abs_of_nonneg (hφ₀ y).1]
    exact (hφ₀ y).2) ht₀ x
  have hI : Integrable (J.indicator (fun _ ↦ c)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  have hcJ : (∫ y, J.indicator (fun _ ↦ c) y) = c := by
    rw [integral_indicator measurableSet_Icc, integral_const, measureReal_def]
    norm_num [J, Real.volume_Icc]
  change c ≤ heatFlow φ t x
  rw [heatFlow, if_pos ht₀, ← hcJ]
  apply integral_mono hI hInt
  intro y
  change J.indicator (fun _ ↦ c) y ≤ heatKernel t (x - y) * φ y
  by_cases hy : y ∈ J
  · rw [indicator_of_mem hy, hcore y (abs_le.mpr hy), mul_one, heatKernel, if_pos ht₀]
    have hy' : |y| ≤ 1 / 2 := abs_le.mpr hy
    have hxy : |x - y| ≤ R + 1 / 2 := (abs_sub _ _).trans (add_le_add hx hy')
    have hsq : (x - y) ^ 2 ≤ (R + 1 / 2) ^ 2 := by
      rw [← sq_abs (x - y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hxy _
    have hs : (x - y) ^ 2 / (2 * t) ≤ (R + 1 / 2) ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (hsq.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith [ht.1])))
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ :=
      inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) ht.2))
    exact mul_le_mul hinv (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hs))
      (Real.exp_nonneg _) (by positivity)
  · rw [indicator_of_notMem hy]
    exact mul_nonneg (heatKernel_nonneg _ _) (hφ₀ y).1

/-- A finite measure with the archived second-moment bound assigns at
least half its mass to the radius used in the critical test. -/
theorem half_mass_on_criticalTest_interval (ν : Measure ℝ) [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 < R) (hi : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    (hm : (∫ x, x ^ 2 ∂ν) ≤ R * ν.real univ) :
    ν.real univ / 2 ≤ ν.real (Icc (-Real.sqrt (2 * R)) (Real.sqrt (2 * R))) := by
  let r := Real.sqrt (2 * R)
  let J := Icc (-r) r
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = 2 * R := Real.sq_sqrt (by positivity)
  have hs : Jᶜ ⊆ {x : ℝ | 2 * R ≤ x ^ 2} := by
    intro x hx
    have ha : r < |x| := lt_of_not_ge fun h ↦ hx (abs_le.mp h)
    exact hr₂ ▸ (by simpa only [sq_abs] using pow_le_pow_left₀ hr ha.le 2)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν fun x : ℝ ↦ sq_nonneg x)
    hi (2 * R)
  have hcomp : 2 * R * ν.real Jᶜ ≤ R * ν.real univ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)).trans (hMarkov.trans hm)
  have hsplit := measureReal_add_measureReal_compl (μ := ν) (s := J) measurableSet_Icc
  have hhalf : ν.real Jᶜ ≤ ν.real univ / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply le_of_mul_le_mul_left (a := R) _ hR
    linarith only [hcomp]
  linarith only [hsplit, hhalf]

/-- The second-moment hypothesis gives the positive lower bound for the
normalized heat-tested mass in the initial factor. -/
theorem criticalWeightedTest_normalized_heatFlow_lower (ν : Measure ℝ) [IsFiniteMeasure ν]
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    {t R : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) (hR : 0 < R) (hz : 0 < ν.real univ)
    (hi : Integrable (fun x : ℝ ↦ x ^ 2) ν) (hm : (∫ x, x ^ 2 ∂ν) ≤ R * ν.real univ) :
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2 ≤
      (∫ x, heatFlow φ t x ∂ν) / ν.real univ := by
  let r := Real.sqrt (2 * R)
  let c := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r + 1 / 2) ^ 2)
  let J := Icc (-r) r
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hφb (x : ℝ) : |φ x| ≤ 1 := by rw [abs_of_nonneg (hφ₀ x).1]; exact (hφ₀ x).2
  have hhm : Measurable (heatFlow φ t) := (measurable_heatFlow_pair hφ).comp
    (measurable_const.prodMk measurable_id)
  have hhi : Integrable (heatFlow φ t) ν :=
    (integrable_const (1 : ℝ)).mono' hhm.aestronglyMeasurable
      (ae_of_all ν fun x ↦ by simpa only [Real.norm_eq_abs] using abs_heatFlow_le hφ hφb t x)
  have hH (x : ℝ) : 0 ≤ heatFlow φ t x := by
    rw [heatFlow, if_pos ht₀]
    exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_nonneg _ _) (hφ₀ y).1
  have hJ : Integrable (J.indicator (fun _ ↦ c)) ν :=
    (integrable_const c).indicator measurableSet_Icc
  have hbelow : (∫ x, J.indicator (fun _ ↦ c) x ∂ν) ≤ ∫ x, heatFlow φ t x ∂ν := by
    apply integral_mono hJ hhi
    intro x
    by_cases hx : x ∈ J
    · rw [indicator_of_mem hx]
      exact criticalWeightedTest_heatFlow_lower hφ hφ₀ hcore ht (abs_le.mpr hx)
    · simpa only [indicator_of_notMem hx] using hH x
  rw [integral_indicator measurableSet_Icc, integral_const] at hbelow
  simp only [measureReal_restrict_apply_univ, smul_eq_mul] at hbelow
  apply (le_div_iff₀ hz).mpr
  calc
    _ = c * (ν.real univ / 2) := by ring
    _ ≤ c * ν.real J := mul_le_mul_of_nonneg_left (half_mass_on_criticalTest_interval ν hR hi hm) hc
    _ ≤ _ := by simpa only [mul_comm c] using hbelow

/-- The smooth tests approximating the interval indicator can be chosen
eventually equal to it away from the two endpoints. -/
theorem exists_critical_interval_smoothTests :
    ∃ ρ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (ρ n) ∧
        ∀ x, 0 ≤ ρ n x ∧ ρ n x ≤ (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1) x) ∧
      ∀ x : ℝ, |x| ≠ 1 → ∀ᶠ n in atTop,
        ρ n x = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1) x := by
  let r (n : ℕ) := 1 - 1 / ((n : ℝ) + 2)
  have hr₀ (n : ℕ) : 0 < r n := by
    dsimp [r]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hr₁ (n : ℕ) : r n < 1 := by
    dsimp [r]
    exact sub_lt_self _ (by positivity)
  let b (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨r n, 1, hr₀ n, hr₁ n⟩
  have hzero (n : ℕ) {x : ℝ} (hx : 1 ≤ |x|) : b n x = 0 :=
    (b n).zero_of_le_dist (by simpa [b, Real.dist_eq] using hx)
  refine ⟨fun n x ↦ b n x, fun n ↦ ⟨(b n).contDiff, fun x ↦ ⟨(b n).nonneg' x, ?_⟩⟩,
    fun x hx ↦ ?_⟩
  · change b n x ≤ (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1) x
    by_cases h : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem h]
      exact (b n).le_one
    · rw [indicator_of_notMem h, hzero n ((lt_of_not_ge fun hh ↦ h (abs_le.mp hh)).le)]
  · rcases lt_or_gt_of_ne hx with h | h
    · have hlim : Tendsto r atTop (𝓝 1) := by
        have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
        simpa [r, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht.inv_tendsto_atTop
      filter_upwards [hlim (lt_mem_nhds h)] with n hn
      change b n x = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1) x
      have hxI : x ∈ Icc (-1 : ℝ) 1 := abs_le.mp h.le
      rw [indicator_of_mem hxI]
      change |x| < r n at hn
      exact (b n).one_of_mem_closedBall (by
        simpa [b, Metric.mem_closedBall, Real.dist_eq] using hn.le)
    · exact Eventually.of_forall fun n ↦ by
        change b n x = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1) x
        have hn : x ∉ Icc (-1 : ℝ) 1 := fun hm ↦ (not_le_of_gt h) (abs_le.mpr hm)
        rw [indicator_of_notMem hn, hzero n h.le]

end SBM

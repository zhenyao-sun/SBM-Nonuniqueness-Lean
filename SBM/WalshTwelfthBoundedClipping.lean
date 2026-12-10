import SBM.WalshTwelfthWindowComparison

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SBM

/-- Projection onto the closed interval with radius `b`. -/
def walshAmplitudeClip (b x : ℝ) : ℝ := max (-b) (min b x)

theorem continuous_walshAmplitudeClip (b : ℝ) : Continuous (walshAmplitudeClip b) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_walshAmplitudeClip_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    |walshAmplitudeClip b x| ≤ b := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

@[simp] theorem walshAmplitudeClip_zero {b : ℝ} (hb : 0 ≤ b) : walshAmplitudeClip b 0 = 0 := by
  simp [walshAmplitudeClip, min_eq_right hb, max_eq_right (by linarith : -b ≤ 0)]

theorem walshAmplitudeClip_eq_self {b x : ℝ} (hx : |x| ≤ b) :
    walshAmplitudeClip b x = x := by
  rw [abs_le] at hx
  simp [walshAmplitudeClip, min_eq_right hx.2, max_eq_right hx.1]

theorem abs_walshAmplitudeClip_sub_le {b x y : ℝ} (hb : 0 ≤ b) (hy : |y| ≤ b) :
    |walshAmplitudeClip b x - y| ≤ |x - y| := by
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  by_cases hx : x < -b
  · rw [show walshAmplitudeClip b x = -b by
      simp [walshAmplitudeClip, min_eq_right (show x ≤ b by linarith), max_eq_left hx.le],
      abs_of_nonpos (by linarith : -b - y ≤ 0), abs_of_nonpos (by linarith : x - y ≤ 0)]
    linarith
  · by_cases hx' : b < x
    · rw [show walshAmplitudeClip b x = b by
        simp [walshAmplitudeClip, min_eq_left hx'.le, max_eq_right (by linarith : -b ≤ b)],
        abs_of_nonneg (by linarith : 0 ≤ b - y), abs_of_nonneg (by linarith : 0 ≤ x - y)]
      linarith
    · rw [walshAmplitudeClip_eq_self (abs_le.mpr ⟨le_of_not_gt hx, le_of_not_gt hx'⟩)]

private theorem eLpNorm_nat_pow_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) {p : ℕ} (hp : 0 < p) :
    eLpNorm f p μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_eLpNorm' (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top p), ENNReal.toReal_natCast]
  exact_mod_cast (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := f)
    (by exact_mod_cast hp : (0 : ℝ) < p)).symm

/-- Uniform amplitude clipping upgrades product-$L^2$ convergence to
product-$L^{12}$ convergence towards a target already bounded by `b`. -/
theorem tendsto_eLpNorm_twelve_clip_of_tendsto_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ n, Measurable (f n)) (hgm : Measurable g)
    (hg : ∀ᵐ x ∂μ, |g x| ≤ b)
    (hfg : Tendsto (fun n ↦ eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ walshAmplitudeClip b (f n x)) - g) 12 μ) atTop (𝓝 0) := by
  let A := (ENNReal.ofReal (2 * b)) ^ (10 : ℕ)
  let D (n : ℕ) := eLpNorm (f n - g) 2 μ ^ 2
  have hbnd (n : ℕ) :
      eLpNorm ((fun x ↦ walshAmplitudeClip b (f n x)) - g) 12 μ ^ 12 ≤ A * D n := by
    have h12 := eLpNorm_nat_pow_eq (μ := μ) ((fun x ↦ walshAmplitudeClip b (f n x)) - g) (by decide : 0 < 12)
    have h2 := eLpNorm_nat_pow_eq (μ := μ) (f n - g) (by decide : 0 < 2)
    norm_num only [Nat.cast_ofNat] at h12 h2
    unfold D
    rw [h12, h2]
    have hmul : (∫⁻ x, A * ‖(f n - g) x‖ₑ ^ (2 : ℕ) ∂μ) =
        A * (∫⁻ x, ‖(f n - g) x‖ₑ ^ (2 : ℕ) ∂μ) :=
      lintegral_const_mul'' _ (((hf n).sub hgm).enorm.pow_const _).aemeasurable
    rw [← hmul]
    refine lintegral_mono_ae (hg.mono fun x hx ↦ ?_)
    have hclip := abs_walshAmplitudeClip_le hb (f n x)
    have hsup : |walshAmplitudeClip b (f n x) - g x| ≤ 2 * b :=
      (abs_sub _ _).trans (by linarith)
    have hcontract := abs_walshAmplitudeClip_sub_le hb (x := f n x) hx
    have hu : ‖walshAmplitudeClip b (f n x) - g x‖ₑ ≤ ENNReal.ofReal (2 * b) := by
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal hsup
    have hv : ‖walshAmplitudeClip b (f n x) - g x‖ₑ ≤ ‖f n x - g x‖ₑ := by
      simpa only [← ofReal_norm_eq_enorm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hcontract
    change ‖walshAmplitudeClip b (f n x) - g x‖ₑ ^ (12 : ℕ) ≤ A * ‖f n x - g x‖ₑ ^ (2 : ℕ)
    rw [show (12 : ℕ) = 10 + 2 by decide, pow_add]
    exact mul_le_mul' (pow_le_pow_left' hu 10) (pow_le_pow_left' hv 2)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using ENNReal.Tendsto.pow (n := 2) hfg
  have hA : A ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hAD : Tendsto (fun n ↦ A * D n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hD (Or.inr hA)
  let B (n : ℕ) := (A * D n) ^ (12 : ℝ)⁻¹
  have hB : Tendsto B atTop (𝓝 0) := by
    have ht : Tendsto B atTop (𝓝 ((0 : ℝ≥0∞) ^ (12 : ℝ)⁻¹)) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp hAD
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (12 : ℝ)⁻¹)] using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ ↦ zero_le _) ?_
  intro n
  exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 12)).2
    (by simpa only [ENNReal.rpow_ofNat] using hbnd n)

end SBM

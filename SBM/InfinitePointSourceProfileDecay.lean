import SBM.InfinitePointSourceProfileODE
import SBM.PointSourceSpectralGaussian

open MeasureTheory Set
open scoped ContDiff

namespace SBM

/-- The profile ODE bootstraps a classical solution to smoothness. -/
theorem contDiff_infty_of_pointSourceProfile_ode {F : ℝ → ℝ} (hf : ContDiff ℝ 2 F)
    (hode : ∀ x, deriv (deriv F) x + x * deriv F x + 2 * F x - F x ^ 2 = 0) :
    ContDiff ℝ ∞ F := by
  have hd := hf.differentiable (by norm_num)
  have hd' := (((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).differentiable (by norm_num)
  have he : deriv (deriv F) = fun x => F x ^ 2 - 2 * F x - x * deriv F x := by
    funext x
    linarith [hode x]
  have hn (n : ℕ) : ContDiff ℝ n F ∧ ContDiff ℝ n (deriv F) := by
    induction n with
    | zero =>
      exact ⟨contDiff_zero.mpr hf.continuous, contDiff_zero.mpr (hf.continuous_deriv (by norm_num))⟩
    | succ n ih =>
      have hG : ContDiff ℝ (n : WithTop ℕ∞) (deriv (deriv F)) := by
        rw [he]
        exact ((ih.1.pow 2).sub (contDiff_const.mul ih.1)).sub (contDiff_id.mul ih.2)
      have htop : (n : WithTop ℕ∞) ≠ ⊤ := by simp
      simpa only [Nat.cast_add, Nat.cast_one] using
        And.intro (contDiff_succ_iff_deriv.mpr ⟨hd, fun h => (htop h).elim, ih.2⟩)
          (contDiff_succ_iff_deriv.mpr ⟨hd', fun h => (htop h).elim, hG⟩)
  exact contDiff_infty.mpr fun n => (hn n).1

private theorem abs_profile_reaction_le {F : ℝ → ℝ} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hbar : ∀ x, 0 ≤ F x ∧ F x ≤ C * Real.exp (-d * x ^ 2)) (x : ℝ) :
    |F x ^ 2 - 2 * F x| ≤ C * (C + 2) * Real.exp (-d * x ^ 2) := by
  have hx := hbar x
  have hFx : F x ≤ C := hx.2.trans (mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg x))))
  rw [show F x ^ 2 - 2 * F x = F x * (F x - 2) by ring, abs_mul, abs_of_nonneg hx.1]
  have h : |F x - 2| ≤ C + 2 := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1]
  calc
    F x * |F x - 2| ≤ (C * Real.exp (-d * x ^ 2)) * (C + 2) :=
      mul_le_mul hx.2 h (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The integrating factor of the actual profile ODE preserves the Gaussian
decay exponent for the first derivative, with a linear polynomial factor. -/
theorem abs_deriv_pointSourceProfile_le {F : ℝ → ℝ} (hf : ContDiff ℝ 2 F)
    {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    (hbar : ∀ x, 0 ≤ F x ∧ F x ≤ C * Real.exp (-d * x ^ 2))
    (hode : ∀ x, deriv (deriv F) x + x * deriv F x + 2 * F x - F x ^ 2 = 0) (x : ℝ) :
    |deriv F x| ≤ (|deriv F 0| + C * (C + 2) * |x|) * Real.exp (-d * x ^ 2) := by
  let H (y : ℝ) := Real.exp (y ^ 2 / 2) * deriv F y
  let K := C * (C + 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdF := (((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).differentiable (by norm_num)
  have hH (y : ℝ) : HasDerivAt H (Real.exp (y ^ 2 / 2) * (F y ^ 2 - 2 * F y)) y := by
    have hpoly : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
      convert ((hasDerivAt_id y).pow 2).div_const (2 : ℝ) using 1
      simp
    convert hpoly.exp.mul (hdF y).hasDerivAt using 1
    have he := hode y
    linear_combination -Real.exp (y ^ 2 / 2) * he
  let S := Icc (-|x|) |x|
  have hbound (y : ℝ) (hy : y ∈ S) :
      ‖Real.exp (y ^ 2 / 2) * (F y ^ 2 - 2 * F y)‖ ≤
        K * Real.exp ((1 / 2 - d) * x ^ 2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hyx : |y| ≤ |x| := abs_le.mpr hy
    have hy₂ : y ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs y, ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hyx _
    calc
      _ ≤ Real.exp (y ^ 2 / 2) * (K * Real.exp (-d * y ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_profile_reaction_le hC hd hbar y) (Real.exp_pos _).le
      _ = K * Real.exp ((1 / 2 - d) * y ^ 2) := by
        rw [← mul_assoc, mul_comm (Real.exp (y ^ 2 / 2)) K, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hy₂ (sub_nonneg.mpr hd'))) hK
  have hzero : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
  have hx : x ∈ S := ⟨neg_abs_le x, le_abs_self x⟩
  have hl := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hH y).hasDerivWithinAt) hbound hzero hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hl
  have hz : H 0 = deriv F 0 := by simp [H]
  have hsum : |H x| ≤ |deriv F 0| + K * Real.exp ((1 / 2 - d) * x ^ 2) * |x| := by
    calc
      |H x| = |(H x - H 0) + H 0| := by rw [sub_add_cancel]
      _ ≤ |H x - H 0| + |H 0| := abs_add_le _ _
      _ ≤ _ := by rw [hz] at hl ⊢; linarith only [hl]
  have hcancel : Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    |deriv F x| = Real.exp (-(x ^ 2 / 2)) * |H x| := by
      rw [show H x = _ from rfl, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-(x ^ 2 / 2)) *
        (|deriv F 0| + K * Real.exp ((1 / 2 - d) * x ^ 2) * |x|) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = |deriv F 0| * Real.exp (-(x ^ 2 / 2)) + (K * |x|) * Real.exp (-d * x ^ 2) := by
      rw [mul_add]
      have he : Real.exp (-(x ^ 2 / 2)) * Real.exp ((1 / 2 - d) * x ^ 2) =
          Real.exp (-d * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      rw [← he]
      ring
    _ ≤ _ := by
      rw [add_mul]
      refine add_le_add_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)) _
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg x)]

private theorem memLp_relative_of_abs_affine_gaussian {f : ℝ → ℝ} (hf : Measurable f)
    {A B d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 1 / 4 < d)
    (hbound : ∀ x, |f x| ≤ (A + B * |x|) * Real.exp (-d * x ^ 2)) :
    MemLp (fun x => f x / heatKernel 1 x) 2 pointSourceStandardGaussian := by
  let e := (d + 1 / 4) / 2
  let δ := d - e
  have he : 1 / 4 < e := by dsimp [e]; linarith
  have hδ : 0 < δ := by dsimp [δ, e]; linarith
  let C := A + B * (1 + δ⁻¹)
  have hrelBound (x : ℝ) : |f x| ≤ pointSourceGaussianBarrier C e 1 x := by
    have hxp : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have hE := Real.add_one_le_exp (δ * x ^ 2)
    have h₀ : 1 ≤ Real.exp (δ * x ^ 2) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hδ.le (sq_nonneg _))
    have h₁ : x ^ 2 ≤ δ⁻¹ * Real.exp (δ * x ^ 2) := by
      apply (le_inv_mul_iff₀ hδ).mpr
      linarith
    have hx : |x| ≤ (1 + δ⁻¹) * Real.exp (δ * x ^ 2) := by rw [add_mul, one_mul]; linarith
    have ht : A + B * |x| ≤ C * Real.exp (δ * x ^ 2) := by
      dsimp [C]
      rw [add_mul, mul_assoc]
      exact add_le_add (le_mul_of_one_le_right hA h₀) (mul_le_mul_of_nonneg_left hx hB)
    calc
      |f x| ≤ (A + B * |x|) * Real.exp (-d * x ^ 2) := hbound x
      _ ≤ (C * Real.exp (δ * x ^ 2)) * Real.exp (-d * x ^ 2) :=
        mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
      _ = pointSourceGaussianBarrier C e 1 x := by
        rw [pointSourceGaussianBarrier, div_one, div_one, mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [δ]
        ring
  have hrel := memLp_relativeProfile_of_gaussianBarrier hf.abs he
    (fun x => ⟨abs_nonneg _, hrelBound x⟩)
  have hm : AEStronglyMeasurable (fun x => f x / heatKernel 1 x) pointSourceStandardGaussian :=
    (hf.div (continuous_heatKernel zero_lt_one).measurable).aestronglyMeasurable
  apply (memLp_norm_iff hm).mp
  simpa only [Real.norm_eq_abs, abs_div, abs_of_nonneg (heatKernel_nonneg 1 _)] using hrel

/-- Both relative profile functions and their spatial derivatives belong to
Gaussian L². These four memberships control the cutoff errors in the
half-killing and full-killing eigenfunction equations. -/
theorem memLp_relativePointSourceProfile_and_derivatives {F : ℝ → ℝ} (hf : ContDiff ℝ 2 F)
    {C d : ℝ} (hC : 0 ≤ C) (hd : 1 / 4 < d) (hd' : d ≤ 1 / 2)
    (hbar : ∀ x, 0 ≤ F x ∧ F x ≤ C * Real.exp (-d * x ^ 2))
    (hode : ∀ x, deriv (deriv F) x + x * deriv F x + 2 * F x - F x ^ 2 = 0) :
    MemLp (fun x => F x / heatKernel 1 x) 2 pointSourceStandardGaussian ∧
    MemLp (deriv (fun x => F x / heatKernel 1 x)) 2 pointSourceStandardGaussian ∧
    MemLp (fun x => deriv F x / heatKernel 1 x) 2 pointSourceStandardGaussian ∧
    MemLp (deriv (fun x => deriv F x / heatKernel 1 x)) 2 pointSourceStandardGaussian := by
  have hd₀ : 0 ≤ d := by linarith
  have hc := hf.continuous
  have hc' := hf.continuous_deriv (by norm_num)
  have hcb (x : ℝ) : |F x| ≤ C * Real.exp (-d * x ^ 2) := by
    rw [abs_of_nonneg (hbar x).1]
    exact (hbar x).2
  have hb := abs_deriv_pointSourceProfile_le hf hC hd₀ hd' hbar hode
  have hK : 0 ≤ C * (C + 2) := by positivity
  have hrel : MemLp (fun x => F x / heatKernel 1 x) 2 pointSourceStandardGaussian :=
    memLp_relativeProfile_of_gaussianBarrier hc.measurable hd
      (fun x => by simpa only [pointSourceGaussianBarrier, div_one] using hbar x)
  have hrel' := memLp_relative_of_abs_affine_gaussian hc'.measurable
    (abs_nonneg (deriv F 0)) hK hd hb
  have hquot (f : ℝ → ℝ) (h : Differentiable ℝ f) (x : ℝ) :
      deriv (fun y => f y / heatKernel 1 y) x =
        (deriv f x + x * f x) / heatKernel 1 x := by
    have hp := (heatKernel_pos zero_lt_one x).ne'
    have hD := ((h x).hasDerivAt.div (hasDerivAt_heatKernel zero_lt_one x) hp).deriv
    change deriv (fun y => f y / heatKernel 1 y) x = _ at hD
    rw [hD]
    rw [show -(x / 1) = -x by ring]
    field_simp [hp]
    ring
  have h₁ : ContDiff ℝ 1 (deriv F) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  refine ⟨hrel, ?_, hrel', ?_⟩
  · rw [show deriv (fun x => F x / heatKernel 1 x) =
      (fun x => (deriv F x + x * F x) / heatKernel 1 x) from
      funext (hquot F (hf.differentiable (by norm_num)))]
    refine memLp_relative_of_abs_affine_gaussian (hc'.add (continuous_id.mul hc)).measurable
      (abs_nonneg (deriv F 0)) (add_nonneg hK hC) hd (fun x => ?_)
    calc
      _ ≤ |deriv F x| + |x| * |F x| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (|deriv F 0| + C * (C + 2) * |x|) * Real.exp (-d * x ^ 2) +
          |x| * (C * Real.exp (-d * x ^ 2)) :=
        add_le_add (hb x) (mul_le_mul_of_nonneg_left (hcb x) (abs_nonneg _))
      _ = _ := by ring
  · have he (x : ℝ) : deriv (deriv F) x + x * deriv F x = F x ^ 2 - 2 * F x := by linarith [hode x]
    rw [show deriv (fun x => deriv F x / heatKernel 1 x) =
      (fun x => (F x ^ 2 - 2 * F x) / heatKernel 1 x) from funext fun x => by
      rw [hquot (deriv F) (h₁.differentiable (by norm_num)), he]]
    refine memLp_relative_of_abs_affine_gaussian ((hc.pow 2).sub (continuous_const.mul hc)).measurable
      hK (show (0 : ℝ) ≤ 0 from le_rfl) hd (fun x => ?_)
    simpa only [zero_mul, add_zero] using abs_profile_reaction_le hC hd₀ hbar x

end SBM

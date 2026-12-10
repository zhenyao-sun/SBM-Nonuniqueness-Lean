import SBM.SelectionScreenInitialEnvelope

open MeasureTheory Set
open scoped Interval

namespace SBM.SelectionScreenKernelEnvelope

open SBM SBM.SelectionScreenInitialEnvelope SBM.SelectionTerminalScreenPairing

/-- Interpolation of the short-start physical spectral bound with free
heat preserves any strictly smaller spectral power and leaves a
strictly positive Gaussian exponent. -/
theorem early_kernel_le_gaussian_power {s v a q y x ell η C K : ℝ}
    (hs : 0 < s) (hv : 0 ≤ v) (hvs : v ≤ s/2)
    (ha : 0 < a) (hqa : (q⁻¹)^2 ≤ a) (hη : 0 < η) (hηell : η < ell)
    (hC : 0 < C) (hK₀ : 0 ≤ K)
    (hfree : K ≤ heatKernel (s-v) (x-y))
    (hkill : K ≤ C * s ^ (-(1/2 : ℝ)) *
      min 1 (((v+(q⁻¹)^2+y^2)/s)^ell)) :
    let θ := η/ell
    let b := (1-θ)/2
    let B := C^θ * (Real.pi ^ (-(1/2 : ℝ)))^(1-θ)
    K ≤ B * s ^ (-(1/2 : ℝ)) * ((a+v+y^2)/s)^η * Real.exp (-b*(x-y)^2/s) := by
  dsimp only
  let θ := η/ell
  let p : ℝ := -(1/2 : ℝ)
  let u := (a+v+y^2)/s
  let e := -((x-y)^2)/(2*s)
  have hell : 0 < ell := hη.trans hηell
  have hθ : 0 ≤ θ := div_nonneg hη.le hell.le
  have hθ₁ : 0 ≤ 1-θ := sub_nonneg.mpr ((div_lt_one hell).mpr hηell).le
  have hu : 0 < u := by positivity
  have hΛ : K ≤ C * s^p * u^ell := by
    refine hkill.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity))
    exact Real.rpow_le_rpow (div_nonneg (by positivity) hs.le)
      (div_le_div_of_nonneg_right (by linarith) hs.le) hell.le
  have ht : 0 < s-v := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hFree : K ≤ Real.pi^p * s^p * Real.exp e := by
    refine hfree.trans ?_
    rw [heatKernel, if_pos ht, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    have hbase : Real.pi*s ≤ 2*Real.pi*(s-v) := by nlinarith [mul_nonneg hπ.le (show 0 ≤ s/2-v by linarith)]
    have hcoef := Real.rpow_le_rpow_of_nonpos (mul_pos hπ hs) hbase (by norm_num : p ≤ 0)
    rw [Real.mul_rpow hπ.le hs.le] at hcoef
    exact mul_le_mul hcoef (Real.exp_le_exp.mpr (by
      dsimp [e]
      simp only [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg (x-y)) (by positivity) (by linarith)))
      (Real.exp_pos _).le (by positivity)
  have hId : K = K^θ * K^(1-θ) := by rw [← Real.rpow_add' hK₀ (by linarith : θ+(1-θ) ≠ 0), add_sub_cancel, Real.rpow_one]
  calc
    K = K^θ * K^(1-θ) := hId
    _ ≤ (C*s^p*u^ell)^θ * (Real.pi^p*s^p*Real.exp e)^(1-θ) :=
      mul_le_mul (Real.rpow_le_rpow hK₀ hΛ hθ) (Real.rpow_le_rpow hK₀ hFree hθ₁)
        (Real.rpow_nonneg hK₀ _) (by positivity)
    _ = _ := by
      have hθs : ell*θ = η := by dsimp [θ]; field_simp
      change _ = C^θ * (Real.pi^p)^(1-θ) * s^p * u^η *
        Real.exp (-((1-θ)/2)*(x-y)^2/s)
      rw [Real.mul_rpow (by positivity : 0 ≤ C*s^p) (by positivity : 0 ≤ u^ell),
        Real.mul_rpow hC.le (by positivity : 0 ≤ s^p),
        Real.mul_rpow (by positivity : 0 ≤ Real.pi^p*s^p) (Real.exp_pos e).le,
        Real.mul_rpow (by positivity : 0 ≤ Real.pi^p) (by positivity : 0 ≤ s^p),
        ← Real.rpow_mul hu.le, hθs, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le,
        ← Real.exp_mul]
      have hS : s^(p*θ) * s^(p*(1-θ)) = s^p := by rw [← Real.rpow_add hs]; congr 1; ring
      have hE : Real.exp (e*(1-θ)) = Real.exp (-((1-θ)/2)*(x-y)^2/s) := by
        congr 1
        dsimp [e]
        ring
      rw [hE, ← hS]
      ring

/-- On the central spatial region, the surviving Gaussian can be
converted to the full terminal inverse-polynomial weight. -/
theorem early_central_kernel_le {s v a q y x ell η ζ C K : ℝ}
    (hs : 0 < s) (hv : 0 ≤ v) (hvs : v ≤ s/2) (ha : 0 < a) (hqa : (q⁻¹)^2 ≤ a)
    (hy : y^2 ≤ s) (hη : 0 < η) (hηell : η < ell) (hζ : ζ ≤ 1)
    (hC : 0 < C) (hK₀ : 0 ≤ K)
    (hfree : K ≤ heatKernel (s-v) (x-y))
    (hkill : K ≤ C * s ^ (-(1/2 : ℝ)) *
      min 1 (((v+(q⁻¹)^2+y^2)/s)^ell)) :
    let θ := η/ell
    let b := (1-θ)/2
    let B := C^θ * (Real.pi ^ (-(1/2 : ℝ)))^(1-θ) * Real.exp b * (2+4/(b/2)^2)
    K ≤ B * s^(ζ+1/2-η) * (s+x^2)^(-(1+ζ)) * (a+v+y^2)^η := by
  let θ := η/ell
  let b := (1-θ)/2
  let D := C^θ * (Real.pi ^ (-(1/2 : ℝ)))^(1-θ)
  have hb : 0 < b := by
    have hθ : θ < 1 := (div_lt_one (hη.trans hηell)).mpr hηell
    dsimp [b]
    linarith
  have hxy : -(b*(x-y)^2)/s ≤ b - (b/2)*x^2/s := by
    apply (div_le_iff₀ hs).mpr
    have h := mul_le_mul_of_nonneg_left (show x^2/2 - (x-y)^2 ≤ s by
      nlinarith [sq_nonneg (x-2*y)]) hb.le
    have he : (b - b/2*x^2/s)*s = b*s-b/2*x^2 := by field_simp
    rw [he]
    linarith only [h]
  have hExp : Real.exp (-b*(x-y)^2/s) ≤ Real.exp b * Real.exp (-(b/2)*x^2/s) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    convert hxy using 1 <;> ring
  have hGaussian := gaussianTest_le_screenWeight (show 0 < b/2 by positivity) hs hζ 0 x
  rw [gaussianTest, screenWeight, sub_zero, add_zero] at hGaussian
  have hG := mul_le_mul_of_nonneg_left hGaussian hs.le
  rw [← mul_assoc s, mul_inv_cancel₀ hs.ne', one_mul] at hG
  change K ≤ D * Real.exp b * (2+4/(b/2)^2) * s^(ζ+1/2-η) *
    (s+x^2)^(-(1+ζ)) * (a+v+y^2)^η
  have hK := early_kernel_le_gaussian_power hs hv hvs ha hqa hη hηell hC hK₀ hfree hkill
  refine hK.trans ((mul_le_mul_of_nonneg_left (hExp.trans
    (mul_le_mul_of_nonneg_left hG (Real.exp_pos b).le)) (by positivity)).trans_eq ?_)
  have hm : 0 ≤ a+v+y^2 := by positivity
  rw [Real.div_rpow hm hs.le]
  have hden : (a+v+y^2)^η / s^η = (a+v+y^2)^η * s^(-η) := by
    rw [Real.rpow_neg hs.le, div_eq_mul_inv]
  rw [hden]
  have hp : s^(-(1/2 : ℝ)) * s^(-η) * s * s^ζ = s^(ζ+1/2-η) := by
    calc
      _ = s^(-(1/2 : ℝ)) * s^(-η) * s^(1 : ℝ) * s^ζ := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
        congr 1
        ring
  rw [← hp]
  ring

end SBM.SelectionScreenKernelEnvelope

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set
open scoped Interval ENNReal

namespace SBM.SelectionScreenKernelIntegrals

private theorem pow_abs_integral {R p : ℝ} (hR : 0 < R) (hp : -1 < p) :
    IntegrableOn (fun y : ℝ => |y|^p) (Icc (-R) R) ∧
      (∫ y in Icc (-R) R, |y|^p) = 2*R^(p+1)/(p+1) := by
  let f := fun y : ℝ => |y|^p
  have hpos : EqOn f (fun y => y^p) (uIcc 0 R) := fun y hy => by
    rw [uIcc_of_le hR.le] at hy
    simp [f, abs_of_nonneg hy.1]
  have hneg : EqOn f (fun y => (-y)^p) (uIcc (-R) 0) := fun y hy => by
    rw [uIcc_of_le (by linarith : -R ≤ 0)] at hy
    simp [f, abs_of_nonpos hy.2]
  have hi : IntervalIntegrable (fun y : ℝ => y^p) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hip : IntervalIntegrable f volume 0 R := hi.congr (hpos.symm.mono uIoc_subset_uIcc)
  have hin' : IntervalIntegrable (fun y : ℝ => (-y)^p) volume (-R) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (a := R) (b := 0)
      (f := fun y : ℝ => y^p)).mp hi.symm
    simpa only [neg_zero] using h
  have hin : IntervalIntegrable f volume (-R) 0 := hin'.congr (hneg.symm.mono uIoc_subset_uIcc)
  have hI (h : IntervalIntegrable f volume (-R) R) : IntegrableOn f (Icc (-R) R) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R ≤ R)] at h
    exact h
  refine ⟨hI (hin.trans hip), ?_⟩
  change (∫ y in Icc (-R) R, f y) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals hin hip,
    intervalIntegral.integral_congr hneg, intervalIntegral.integral_congr hpos,
    intervalIntegral.integral_comp_neg (fun x : ℝ => x^p), neg_zero, neg_neg, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith : p+1 ≠ 0), sub_zero]
  ring

/-- The spatial mass of the central linear screen after the spectral
factor is integrated without a loss as the mesh tends to zero. -/
theorem central_linear_mass {s a r : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hr : -(1/2 : ℝ) < r) (hr₀ : r ≤ 0) :
    (∫⁻ y in Icc (-Real.sqrt s) (Real.sqrt s), ENNReal.ofReal ((a+y^2)^r)) ≤
      ENNReal.ofReal (2/(2*r+1)*s^(r+1/2)) := by
  have hpow : -1 < 2*r := by linarith
  obtain ⟨hi, he⟩ := pow_abs_integral (Real.sqrt_pos.mpr hs) hpow
  have hy : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
  have hdom : ∀ᵐ y : ℝ, ENNReal.ofReal ((a+y^2)^r) ≤ ENNReal.ofReal (|y|^(2*r)) := by
    filter_upwards [hy] with y hy
    apply ENNReal.ofReal_le_ofReal
    have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero hy)
      (show y^2 ≤ a+y^2 by linarith) hr₀
    refine h.trans_eq ?_
    rw [← sq_abs y, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y), Nat.cast_ofNat]
  refine (lintegral_mono_ae (ae_restrict_of_ae hdom)).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun y => Real.rpow_nonneg (abs_nonneg y) _)), he,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
  congr 1
  rw [show (1/2 : ℝ)*(2*r+1) = r+1/2 by ring]
  ring

private theorem inv_quad_scaled {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => (a+y^2)⁻¹) ∧
      (∫ y : ℝ, (a+y^2)⁻¹) = Real.pi*a^(-(1/2 : ℝ)) := by
  let k := (Real.sqrt a)⁻¹
  have hk : 0 < k := by positivity
  have he (y : ℝ) : (a+y^2)⁻¹ = a⁻¹ * (1+(k*y)^2)⁻¹ := by
    have hsq : k^2 = a⁻¹ := by dsimp [k]; rw [inv_pow, Real.sq_sqrt ha.le]
    rw [mul_pow, hsq, ← mul_inv, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hI : Integrable (fun y : ℝ => (1+y^2)⁻¹) := integrable_inv_one_add_sq
  have hInt := (integrable_comp_mul_left_iff (fun y : ℝ => (1+y^2)⁻¹) hk.ne').2 hI
  refine ⟨hInt.const_mul _ |>.congr (ae_of_all _ fun y => (he y).symm), ?_⟩
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => (1+y^2)⁻¹) k, smul_eq_mul, abs_of_pos (inv_pos.mpr hk),
    integral_univ_inv_one_add_sq]
  dsimp [k]
  rw [inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg_one]
  calc
    _ = Real.pi * (a^(-1 : ℝ)*a^(1/2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add ha]; norm_num

/-- An integrable inverse-quadratic majorant gives the exact
scale of the spatial mass of the quadratic source. -/
theorem quadratic_spatial_mass {A r : ℝ} (hA : 0 < A) (hr : r ≤ 0) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((A+y^2)^(r-1))) ≤
      ENNReal.ofReal (Real.pi*A^(r-1/2)) := by
  obtain ⟨hi, he⟩ := inv_quad_scaled hA
  have h1 (y : ℝ) : 0 < A+y^2 := by positivity
  have hdom (y : ℝ) : (A+y^2)^(r-1) ≤ A^r*(A+y^2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add (h1 y), Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hA (le_add_of_nonneg_right (sq_nonneg y)) hr) (by positivity)
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hdom y)).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (ae_of_all _ (fun y => mul_nonneg (Real.rpow_nonneg hA.le _) (inv_nonneg.mpr (h1 y).le))),
    integral_const_mul, he]
  congr 1
  rw [mul_left_comm, ← Real.rpow_add hA]
  rfl

/-- The time singularity left by the quadratic spatial integral
has exponent above minus one. -/
theorem early_time_mass {a s r : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hr : -(1/2 : ℝ) < r) (hr₀ : r ≤ 0) :
    (∫⁻ v in Ioo 0 (s/2), ENNReal.ofReal ((a+v)^(r-1/2))) ≤
      ENNReal.ofReal (s^(r+1/2)/(r+1/2)) := by
  have hPow : -1 < r-1/2 := by linarith
  have hi : IntegrableOn (fun v : ℝ => v^(r-1/2)) (Ioc 0 s) :=
    (intervalIntegral.intervalIntegrable_rpow' hPow (a := 0) (b := s)).1
  calc
    _ ≤ ∫⁻ v in Ioo 0 (s/2), ENNReal.ofReal (v^(r-1/2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hv.1 (by linarith) (by linarith))
    _ ≤ ∫⁻ v in Ioc 0 s, ENNReal.ofReal (v^(r-1/2)) :=
      lintegral_mono_set (fun _ h => ⟨h.1, by linarith [h.2]⟩)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioc).mono
        (fun v hv => Real.rpow_nonneg hv.1.le _)), ← intervalIntegral.integral_of_le hs.le,
        integral_rpow (Or.inl hPow), Real.zero_rpow (by linarith : r-1/2+1 ≠ 0), sub_zero]
      rw [show r-1/2+1 = r+1/2 by ring]

end SBM.SelectionScreenKernelIntegrals

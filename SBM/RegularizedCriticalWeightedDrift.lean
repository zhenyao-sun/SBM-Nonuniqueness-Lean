import SBM.RegularizedMoments
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

/-- The regularized square-root error uses separate amplitude and
mass bounds for the absorption potential. -/
theorem critical_weighted_self_bracket_error_of_mass {η q z m : ℝ} (hη : 0 ≤ η) (hq : 0 ≤ q) (hz : 0 ≤ z)
    {v y : ℝ → ℝ} (hv : Measurable v) (hy : Measurable y)
    (hv₀ : ∀ x, 0 ≤ v x) (hy₀ : ∀ x, 0 ≤ y x) (hvq : ∀ x, v x ≤ q)
    (hvi : Integrable v) (hvMass : (∫ x, v x) ≤ m)
    (hyv : Integrable (fun x => y x * v x)) :
    Real.sqrt η * (Real.exp (-(∫ x, y x * v x)) * z) *
        (∫ x, regularizedCoeff η (y x) * v x ^ 2) ≤
      Real.sqrt η * z * (q * Real.sqrt m) := by
  let a (x : ℝ) := Real.sqrt (y x * v x)
  let b (x : ℝ) := v x * Real.sqrt (v x)
  let J := ∫ x, y x * v x
  have haM : Measurable a := (hy.mul hv).sqrt
  have hbM : Measurable b := hv.mul hv.sqrt
  have hA (x : ℝ) : a x ^ 2 = y x * v x := Real.sq_sqrt (mul_nonneg (hy₀ x) (hv₀ x))
  have hB (x : ℝ) : b x ^ 2 = v x ^ 3 := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hv₀ x)]
    ring
  have hCube (x : ℝ) : v x ^ 3 ≤ q ^ 2 * v x := by
    calc
      _ = v x ^ 2 * v x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv₀ x) (hvq x) 2) (hv₀ x)
  have hVi : Integrable (fun x => v x ^ 3) :=
    (hvi.const_mul (q ^ 2)).mono' (hv.pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (pow_nonneg (hv₀ x) _)]; exact hCube x)
  have hBi : Integrable (fun x => b x ^ 2) := by simpa only [hB] using hVi
  have hAi : Integrable (fun x => a x ^ 2) := by simpa only [hA] using hyv
  have haLp : MemLp a 2 volume := (memLp_two_iff_integrable_sq haM.aestronglyMeasurable).2 hAi
  have hbLp : MemLp b 2 volume := (memLp_two_iff_integrable_sq hbM.aestronglyMeasurable).2 hBi
  have hProd : Integrable (fun x => a x * b x) := haLp.integrable_mul hbLp
  have hCoeff (x : ℝ) : regularizedCoeff η (y x) ≤ Real.sqrt (y x) :=
    sub_nonneg.mp (sqrt_sub_regularizedCoeff_bounds hη (hy₀ x)).1
  have hPt (x : ℝ) : regularizedCoeff η (y x) * v x ^ 2 ≤ a x * b x := by
    unfold a b
    rw [Real.sqrt_mul (hy₀ x)]
    calc
      _ ≤ Real.sqrt (y x) * v x ^ 2 := mul_le_mul_of_nonneg_right (hCoeff x) (sq_nonneg _)
      _ = _ := by
        calc
          _ = Real.sqrt (y x) * (v x * (Real.sqrt (v x)) ^ 2) := by rw [Real.sq_sqrt (hv₀ x)]; ring
          _ = _ := by ring
  have hσ : Measurable (fun x => regularizedCoeff η (y x)) :=
    (Real.continuous_sqrt.measurable.comp ((hy.max measurable_const).add_const η)).sub_const _
  have hi := hProd.mono' (hσ.mul (hv.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (regularizedCoeff_nonneg _ _) (sq_nonneg _))]
      exact hPt x)
  have ha' : MemLp a (ENNReal.ofReal 2) volume := by simpa using haLp
  have hb' : MemLp b (ENNReal.ofReal 2) volume := by simpa using hbLp
  have ha₀ (x : ℝ) : 0 ≤ a x := Real.sqrt_nonneg _
  have hb₀ (x : ℝ) : 0 ≤ b x := mul_nonneg (hv₀ x) (Real.sqrt_nonneg _)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ ha₀) (ae_of_all _ hb₀) ha' hb'
  have hBounds : (∫ x, a x * b x) ≤ Real.sqrt J * Real.sqrt (∫ x, v x ^ 3) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hA, hB, J] using hCS
  have hViB : (∫ x, v x ^ 3) ≤ q ^ 2 * m := by
    have h := integral_mono hVi (hvi.const_mul (q ^ 2)) hCube
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hvMass (sq_nonneg q))
  have hVRoot : Real.sqrt (∫ x, v x ^ 3) ≤ q * Real.sqrt m := by
    refine (Real.sqrt_le_sqrt hViB).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
  have hJ₀ : 0 ≤ J := integral_nonneg fun x => mul_nonneg (hy₀ x) (hv₀ x)
  have hJexp : Real.exp (-J) * Real.sqrt J ≤ 1 := by
    have hS : Real.sqrt J ≤ 1 + J := by
      nlinarith [Real.sq_sqrt hJ₀, sq_nonneg (Real.sqrt J - 1 / 2)]
    have he := hS.trans (Real.add_one_le_exp J |>.trans_eq' (add_comm _ _))
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_one (Real.exp_pos J)]
    exact he
  have hI := (integral_mono hi hProd hPt).trans
    (hBounds.trans (mul_le_mul_of_nonneg_left hVRoot (Real.sqrt_nonneg J)))
  calc
    _ ≤ Real.sqrt η * (Real.exp (-J) * z) *
        (Real.sqrt J * (q * Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left hI (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le hz))
    _ = (Real.exp (-J) * Real.sqrt J) * (Real.sqrt η * z * (q * Real.sqrt m)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hJexp


/-- The regularized square-root error in the weighted exponential test
has the archived uniform absorption-strength bound. -/
theorem critical_weighted_self_bracket_error {η q z : ℝ} (hη : 0 ≤ η) (hq : 0 ≤ q) (hz : 0 ≤ z)
    {v y : ℝ → ℝ} (hv : Measurable v) (hy : Measurable y)
    (hv₀ : ∀ x, 0 ≤ v x) (hy₀ : ∀ x, 0 ≤ y x) (hvq : ∀ x, v x ≤ q)
    (hvi : Integrable v) (hvMass : (∫ x, v x) ≤ 2 * q)
    (hyv : Integrable (fun x => y x * v x)) :
    Real.sqrt η * (Real.exp (-(∫ x, y x * v x)) * z) *
        (∫ x, regularizedCoeff η (y x) * v x ^ 2) ≤
      Real.sqrt η * z * (Real.sqrt 2 * (q * Real.sqrt q)) := by
  have h := critical_weighted_self_bracket_error_of_mass hη hq hz hv hy hv₀ hy₀ hvq hvi hvMass hyv
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa only [mul_left_comm q (Real.sqrt 2)] using h

/-- The same-noise mixed bracket has the factor one half used in
the critical weighted test. -/
theorem critical_weighted_mixed_bracket_le {η q : ℝ} (hη : 0 ≤ η)
    {u y v ψ : ℝ → ℝ}
    (hy : ∀ x, 0 ≤ y x) (hyu : ∀ x, y x ≤ u x)
    (hψ : ∀ x, 0 ≤ ψ x) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ q)
    (hGap : Integrable (fun x => ψ x * (u x - y x)))
    (hMixed : Integrable (fun x =>
      ψ x * v x * regularizedCoeff η (y x) * (regularizedCoeff η (u x) - regularizedCoeff η (y x)))) :
    (∫ x, ψ x * v x * regularizedCoeff η (y x) * (regularizedCoeff η (u x) - regularizedCoeff η (y x))) ≤
      q / 2 * (∫ x, ψ x * (u x - y x)) := by
  rw [← integral_const_mul]
  apply integral_mono hMixed (hGap.const_mul _)
  intro x
  calc
    _ = (ψ x * v x) * (regularizedCoeff η (y x) *
        (regularizedCoeff η (u x) - regularizedCoeff η (y x))) := by ring
    _ ≤ (ψ x * v x) * ((u x - y x) / 2) :=
      mul_le_mul_of_nonneg_left (regularizedCoeff_mixed_le hη (hy x) (hyu x))
        (mul_nonneg (hψ x) (hv x).1)
    _ ≤ (ψ x * q) * ((u x - y x) / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv x).2 (hψ x))
        (div_nonneg (sub_nonneg.mpr (hyu x)) (by norm_num))
    _ = _ := by ring

end SBM

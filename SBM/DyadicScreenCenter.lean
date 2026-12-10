import SBM.CanonicalSelectedPrefixLaw
import SBM.SelectionCenterDiscretization

open MeasureTheory Set Finset Filter
open SBM.SelectionInitialScreens SBM.SelectionPacking SBM.SelectionScreenInitialEnvelope

namespace SBM

/-- A shift by one finest-scale diffusive step preserves the whole
dyadic prefix, with a doubled Gaussian exponent and a fixed factor. -/
theorem fieldDyadicScreen_move_center_le {n j : ℕ} (hj : j ≤ n)
    {α x y : ℝ} (hα : 0 ≤ α) (hxy : |x - y| ≤ Real.sqrt (dyadicRadius n))
    {v : ℝ → ℝ} (hv : Integrable v) (hv₀ : ∀ z, 0 ≤ v z) :
    fieldDyadicScreen (2 * α) y j v ≤ Real.exp (2 * α) * fieldDyadicScreen α x j v := by
  have hm : 0 < dyadicRadius n := Real.rpow_pos_of_pos (by norm_num) _
  have hd : 0 < dyadicRadius j := Real.rpow_pos_of_pos (by norm_num) _
  have hh : dyadicRadius n ≤ dyadicRadius j :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hj))
  let W (z : ℝ) := gaussianTest α (dyadicRadius j) x z
  have hW : Measurable W := by
    unfold W gaussianTest
    exact (Real.continuous_exp.comp ((continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2)).div_const _)).measurable.const_mul _
  have hW₀ (z : ℝ) : 0 ≤ W z := mul_nonneg (inv_nonneg.mpr hd.le) (Real.exp_pos _).le
  have hWB (z : ℝ) : ‖W z‖ ≤ (dyadicRadius j)⁻¹ := by
    rw [Real.norm_of_nonneg (hW₀ z)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hd.le)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (sq_nonneg _)) hd.le))
  have hi := (hv.bdd_mul hW.aestronglyMeasurable ⟨_, hWB⟩).const_mul (Real.exp (2 * α))
  unfold fieldDyadicScreen
  rw [← integral_const_mul]
  change (∫ z, gaussianTest (2 * α) (dyadicRadius j) y z * v z) ≤ ∫ z, Real.exp (2 * α) * (W z * v z)
  apply integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg
    (mul_nonneg (inv_nonneg.mpr hd.le) (Real.exp_pos _).le) (hv₀ z)) hi
  apply ae_of_all
  intro z
  have h := gaussian_screen_move_center_le hm hh (by positivity : 0 ≤ 2 * α) hxy (z := z)
  rw [show 2 * α / 2 = α by ring] at h
  convert mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)) (hv₀ z) using 1 <;>
    simp [W, gaussianTest, mul_left_comm, mul_comm]

/-- A common initial prefix cap can be used on any fixed center cell
whose center lies within the finest diffusive radius. -/
theorem fieldDyadicPrefix_move_center_le {n : ℕ} {α x y C : ℝ}
    (hα : 0 ≤ α) (hxy : |x - y| ≤ Real.sqrt (dyadicRadius n))
    {v : ℝ → ℝ} (hv : Integrable v) (hv₀ : ∀ z, 0 ≤ v z)
    (hC : prefixScreen n (fun j => fieldDyadicScreen α x j v) ≤ C) :
    prefixScreen n (fun j => fieldDyadicScreen (2 * α) y j v) ≤ Real.exp (2 * α) * C := by
  rw [prefixScreen_le_iff] at hC ⊢
  intro k hk
  calc
    _ ≤ ∑ j ∈ range (k + 1), Real.exp (2 * α) * fieldDyadicScreen α x j v :=
      sum_le_sum fun j hj => fieldDyadicScreen_move_center_le
        ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk) hα hxy hv hv₀
    _ = Real.exp (2 * α) * ∑ j ∈ range (k + 1), fieldDyadicScreen α x j v := by rw [mul_sum]
    _ ≤ Real.exp (2 * α) * (C * ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hC k hk) (Real.exp_pos _).le
    _ = _ := by ring

end SBM

import SBM.SelectionLatticeNegativePartTest
import Mathlib.Analysis.Calculus.MeanValue

namespace SBM.SelectionLatticeNegativePart

open Set

private theorem smoothCurvature_diff_bound {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |smoothCurvature ε y - smoothCurvature ε x| ≤ (3 / (2 * ε ^ 2)) * |y - x| := by
  have hS (u : ℝ) : 0 < smoothRadius ε u := Real.sqrt_pos.2 (by positivity)
  have hsq (u : ℝ) : smoothRadius ε u ^ 2 = u ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd (u : ℝ) : HasDerivAt (smoothCurvature ε)
      (-(3 * ε ^ 2 * u) / (2 * smoothRadius ε u ^ 5)) u := by
    have hrad : HasDerivAt (smoothRadius ε) (u / smoothRadius ε u) u := by
      have H : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * u) u := by
        simpa using ((hasDerivAt_id u).pow 2).add_const (ε ^ 2)
      convert (Real.hasDerivAt_sqrt (show u ^ 2 + ε ^ 2 ≠ 0 by positivity)).comp u H using 1
      change u / smoothRadius ε u = 1 / (2 * smoothRadius ε u) * (2 * u)
      field_simp [(hS u).ne']
    have H := (hasDerivAt_const u (ε ^ 2)).div ((hrad.pow 3).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (hS u).ne'))
    convert H using 1
    change -(3 * ε ^ 2 * u) / (2 * smoothRadius ε u ^ 5) = _
    simp only [Pi.pow_apply]
    field_simp [(hS u).ne']
    ring
  have hB (u : ℝ) : |-(3 * ε ^ 2 * u) / (2 * smoothRadius ε u ^ 5)| ≤
      3 / (2 * ε ^ 2) := by
    let S := smoothRadius ε u
    have hpos : 0 < S := hS u
    have hεS : ε ≤ S := by
      by_contra! H
      nlinarith only [hsq u, sq_nonneg u,
        mul_pos (sub_pos.mpr H) (show 0 < ε + S by positivity)]
    have huS : |u| ≤ S := by
      by_contra! H
      nlinarith only [hsq u, sq_abs u, sq_nonneg ε,
        mul_pos (sub_pos.mpr H) (show 0 < |u| + S by positivity)]
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ 3 * ε ^ 2 by positivity),
      abs_of_nonneg (show 0 ≤ 2 * S ^ 5 by positivity)]
    calc
      _ ≤ (3 * ε ^ 2 * S) / (2 * S ^ 5) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huS (by positivity)) (by positivity)
      _ = (3 * ε ^ 2) / (2 * S ^ 4) := by field_simp
      _ ≤ _ := by
        have hpow := pow_le_pow_left₀ hε.le hεS 4
        apply (div_le_div_iff₀ (show 0 < 2 * S ^ 4 by positivity) (by positivity)).2
        nlinarith only [hpow]
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := (univ : Set ℝ)) (fun u _ => (hd u).hasDerivWithinAt)
      (fun u _ => by simpa only [Real.norm_eq_abs] using hB u)
      convex_univ (mem_univ x) (mem_univ y)

/-- A cubic Taylor remainder from two exact derivatives and a
Lipschitz bound on the second derivative. -/
theorem abs_scalar_taylor_le
    {φ slope curvature : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hφ : ∀ x, HasDerivAt φ (slope x) x) (hSlope : ∀ x, HasDerivAt slope (curvature x) x)
    (hCurvature : ∀ x y, |curvature y - curvature x| ≤ k * |y - x|) (x y : ℝ) :
    |φ y - φ x - slope x * (y - x) - curvature x * (y - x) ^ 2 / 2| ≤ k * |y - x| ^ 3 := by
  let d (z : ℝ) := slope z - slope x - curvature x * (z - x)
  let f (z : ℝ) := φ z - φ x - slope x * (z - x) -
    curvature x * (z - x) ^ 2 / 2
  have hD (z : ℝ) : HasDerivAt d (curvature z - curvature x) z := by
    simpa only [d, sub_zero, mul_one] using
      (((hSlope z).sub_const _).sub
        (((hasDerivAt_id z).sub_const x).const_mul (curvature x)))
  have hf (z : ℝ) : HasDerivAt f (d z) z := by
    have hu := (hasDerivAt_id z).sub_const x
    have H := (((hφ z).sub_const (φ x)).sub (hu.const_mul
      (slope x))).sub (((hu.pow 2).const_mul (curvature x)).div_const 2)
    convert H using 1
    dsimp only [d, id_eq]
    ring
  have hnear (z : ℝ) (hz : z ∈ uIcc x y) : |z - x| ≤ |y - x| := abs_sub_left_of_mem_uIcc hz
  have hD0 : d x = 0 := by simp [d]
  have hf0 : f x = 0 := by simp [f]
  have hd_le (z : ℝ) (hz : z ∈ uIcc x y) : |d z| ≤ (k * |y - x|) * |y - x| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := uIcc x y) (fun u _ => (hD u).hasDerivWithinAt)
      (C := k * |y - x|)
      (fun u hu => by
        rw [Real.norm_eq_abs]
        exact (hCurvature x u).trans (mul_le_mul_of_nonneg_left (hnear u hu) hk))
      (convex_uIcc x y) left_mem_uIcc hz
    simp only [hD0, sub_zero, Real.norm_eq_abs] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hnear z hz) (mul_nonneg hk (abs_nonneg _)))
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := uIcc x y) (fun u _ => (hf u).hasDerivWithinAt)
    (C := (k * |y - x|) * |y - x|)
    (fun u hu => by simpa only [Real.norm_eq_abs] using hd_le u hu)
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [hf0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at H
  change |f y| ≤ k * |y - x| ^ 3
  calc
    _ ≤ (k * |y - x|) * |y - x| * |y - x| := H
    _ = _ := by ring

/-- A uniform cubic bound for the signed comparison test. It holds in both
directions of the increment and uses no bound on the left endpoint. -/
theorem abs_smoothNeg_taylor_le {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |smoothNeg ε y - smoothNeg ε x - smoothSlope ε x * (y - x) -
      smoothCurvature ε x * (y - x) ^ 2 / 2| ≤ (3 / (2 * ε ^ 2)) * |y - x| ^ 3 :=
  abs_scalar_taylor_le (by positivity) (hasDerivAt_smoothNeg hε) (hasDerivAt_smoothSlope hε)
    (smoothCurvature_diff_bound hε) x y

/-- Isolate the centered martingale and centered square increment in a
single smooth-test step. The remaining error is cubic variation plus a
drift--noise cross term controlled by the local oscillation. -/
theorem abs_smoothNeg_compensated_step_le {ε x m b A δ : ℝ} (hε : 0 < ε)
    (hu : |m + b| ≤ δ) (hm : |m| ≤ δ) :
    |smoothNeg ε (x + (m + b)) - smoothNeg ε x -
      (smoothSlope ε x * b + smoothCurvature ε x * A / 2) -
      (smoothSlope ε x * m + smoothCurvature ε x * (m ^ 2 - A) / 2)| ≤
      (3 / (2 * ε ^ 2)) * δ * (m + b) ^ 2 +
        smoothCurvature ε x * δ * |b| := by
  let u := m + b
  let k := 3 / (2 * ε ^ 2)
  let R := smoothNeg ε (x + u) - smoothNeg ε x - smoothSlope ε x * u -
    smoothCurvature ε x * u ^ 2 / 2
  have hR : |R| ≤ k * |u| ^ 3 := by
    have H := abs_smoothNeg_taylor_le hε x (x + u)
    rwa [add_sub_cancel_left] at H
  have hR' : |R| ≤ k * δ * u ^ 2 := by
    refine hR.trans ?_
    rw [pow_succ, sq_abs, mul_assoc, mul_comm (u ^ 2) |u|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
      (by dsimp only [k]; positivity)
  have hS : 0 ≤ smoothCurvature ε x := smoothCurvature_nonneg _ _
  have hcross : |smoothCurvature ε x * ((u + m) * b) / 2| ≤ smoothCurvature ε x * δ * |b| := by
    have hsum : |u + m| ≤ 2 * δ := (abs_add_le _ _).trans (by linarith only [hu, hm])
    rw [abs_div, abs_mul, abs_of_nonneg hS, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ smoothCurvature ε x * ((2 * δ) * |b|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)) hS
      _ = _ := by ring
  have he :
      smoothNeg ε (x + u) - smoothNeg ε x -
          (smoothSlope ε x * b + smoothCurvature ε x * A / 2) -
          (smoothSlope ε x * m + smoothCurvature ε x * (m ^ 2 - A) / 2) =
        R + smoothCurvature ε x * ((u + m) * b) / 2 := by
    dsimp only [R, u]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hR' hcross)


/-- Turn the cubic Taylor remainder into the local compensated mesh
bound used by the scalar expected Itô identity. -/
theorem abs_scalar_compensated_step_le
    {φ slope curvature : ℝ → ℝ} {k L : ℝ} (hk : 0 ≤ k)
    (hφ : ∀ x, HasDerivAt φ (slope x) x)
    (hSlope : ∀ x, HasDerivAt slope (curvature x) x)
    (hCurvBound : ∀ x, |curvature x| ≤ L)
    (hCurvLip : ∀ x y, |curvature y - curvature x| ≤ k * |y - x|)
    (x m b δ : ℝ) (hu : |m + b| ≤ δ) (hm : |m| ≤ δ) :
    |φ (x + (m + b)) - φ x - slope x * b - curvature x * m ^ 2 / 2 - slope x * m| ≤
      k * δ * (m + b) ^ 2 + L * δ * |b| := by
  let u := m + b
  let R := φ (x + u) - φ x - slope x * u - curvature x * u ^ 2 / 2
  have hR : |R| ≤ k * |u| ^ 3 := by
    simpa only [R, add_sub_cancel_left] using abs_scalar_taylor_le hk hφ hSlope hCurvLip x (x + u)
  have hR' : |R| ≤ k * δ * u ^ 2 := by
    refine hR.trans ?_
    rw [pow_succ, sq_abs, mul_assoc, mul_comm (u ^ 2) |u|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) hk
  have hcross : |curvature x * ((u + m) * b) / 2| ≤ L * δ * |b| := by
    have hsum : |u + m| ≤ 2 * δ := (abs_add_le _ _).trans (by linarith only [hu, hm])
    have hδ := (abs_nonneg _).trans hm
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ L * ((2 * δ) * |b|) :=
        mul_le_mul (hCurvBound x) (mul_le_mul_of_nonneg_right hsum (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hCurvBound x))
      _ = _ := by ring
  have he : φ (x + u) - φ x - slope x * b - curvature x * m ^ 2 / 2 - slope x * m =
      R + curvature x * ((u + m) * b) / 2 := by
    dsimp only [R, u]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hR' hcross)

end SBM.SelectionLatticeNegativePart

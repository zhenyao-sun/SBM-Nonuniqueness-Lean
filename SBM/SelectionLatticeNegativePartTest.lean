import SBM.SelectionLatticeNegativePart
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace SBM.SelectionLatticeNegativePart

/-- Negative part of a signed site gap. -/
def negPart (x : ℝ) : ℝ := max (-x) 0

noncomputable def smoothRadius (ε x : ℝ) : ℝ := Real.sqrt (x ^ 2 + ε ^ 2)

/-- Smooth upper approximation to the negative part. -/
noncomputable def smoothNeg (ε x : ℝ) : ℝ := (smoothRadius ε x - x) / 2

noncomputable def smoothSlope (ε x : ℝ) : ℝ := (x / smoothRadius ε x - 1) / 2

noncomputable def smoothCurvature (ε x : ℝ) : ℝ := ε ^ 2 / (2 * smoothRadius ε x ^ 3)

private theorem radius_sq (ε x : ℝ) : smoothRadius ε x ^ 2 = x ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < smoothRadius ε x :=
  Real.sqrt_pos.2 (by positivity)

private theorem abs_le_radius (ε x : ℝ) : |x| ≤ smoothRadius ε x := by
  have he := radius_sq ε x
  have h₀ : 0 ≤ smoothRadius ε x := Real.sqrt_nonneg _
  by_contra! h
  nlinarith only [he, sq_abs x, sq_nonneg ε,
    mul_pos (sub_pos.mpr h) (show 0 < |x| + smoothRadius ε x by linarith)]

private theorem eps_le_radius {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : ε ≤ smoothRadius ε x := by
  simpa only [smoothRadius, add_comm, abs_of_nonneg hε] using abs_le_radius x ε

private theorem radius_le_abs_add {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    smoothRadius ε x ≤ |x| + ε := by
  have he := radius_sq ε x
  have h₀ : 0 ≤ smoothRadius ε x := Real.sqrt_nonneg _
  have hx : 0 ≤ |x| := abs_nonneg x
  by_contra! h
  nlinarith only [he, sq_abs x, mul_nonneg hx hε,
    mul_pos (sub_pos.mpr h) (show 0 < smoothRadius ε x + (|x| + ε) by linarith)]

theorem smoothNeg_bounds {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    negPart x ≤ smoothNeg ε x ∧ smoothNeg ε x ≤ negPart x + ε / 2 := by
  have h₁ := abs_le_radius ε x
  have h₂ := radius_le_abs_add hε x
  rcases le_total 0 x with hx | hx
  · rw [negPart, max_eq_right (neg_nonpos.mpr hx), smoothNeg, abs_of_nonneg hx] at *
    constructor <;> linarith
  · rw [negPart, max_eq_left (neg_nonneg.mpr hx), smoothNeg, abs_of_nonpos hx] at *
    constructor <;> linarith

theorem smoothSlope_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    -1 ≤ smoothSlope ε x ∧ smoothSlope ε x ≤ 0 := by
  have hS := radius_pos hε x
  have hl : -1 ≤ x / smoothRadius ε x := (le_div_iff₀ hS).2 (by
    linarith [abs_le_radius ε x, neg_le_abs x])
  have hu : x / smoothRadius ε x ≤ 1 := (div_le_iff₀ hS).2 (by
    linarith [abs_le_radius ε x, le_abs_self x])
  unfold smoothSlope
  constructor <;> linarith

private theorem hasDerivAt_radius {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothRadius ε) (x / smoothRadius ε x) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2 + ε ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (ε ^ 2)
  convert (Real.hasDerivAt_sqrt (show x ^ 2 + ε ^ 2 ≠ 0 by positivity)).comp x hsq using 1
  change x / smoothRadius ε x = (1 / (2 * smoothRadius ε x)) * (2 * x)
  field_simp [(radius_pos hε x).ne']

theorem hasDerivAt_smoothNeg {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothNeg ε) (smoothSlope ε x) x :=
  ((hasDerivAt_radius hε x).sub (hasDerivAt_id x)).div_const 2

theorem hasDerivAt_smoothSlope {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothSlope ε) (smoothCurvature ε x) x := by
  have hS := (radius_pos hε x).ne'
  convert ((((hasDerivAt_id x).div (hasDerivAt_radius hε x) hS).sub_const 1).div_const 2) using 1
  change ε ^ 2 / (2 * smoothRadius ε x ^ 3) =
    ((1 * smoothRadius ε x - x * (x / smoothRadius ε x)) / smoothRadius ε x ^ 2) / 2
  field_simp
  nlinarith only [radius_sq ε x]

theorem smoothCurvature_nonneg (ε x : ℝ) : 0 ≤ smoothCurvature ε x := by
  unfold smoothCurvature smoothRadius
  positivity

/-- Global curvature bound for one fixed positive smoothing scale. -/
theorem smoothCurvature_le_inv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothCurvature ε x ≤ (2 * ε)⁻¹ := by
  unfold smoothCurvature
  rw [← one_div]
  apply (div_le_div_iff₀ (show 0 < 2 * smoothRadius ε x ^ 3 from
    mul_pos (by norm_num) (pow_pos (radius_pos hε x) _)) (by positivity)).2
  nlinarith only [pow_le_pow_left₀ hε.le (eps_le_radius hε.le x) 3]

/-- Weighted curvature costs at most a constant times the smoothing width. -/
theorem smoothCurvature_mul_sq_le {ε L x σ : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hσ : |σ| ≤ L * |x|) : smoothCurvature ε x * σ ^ 2 ≤ L ^ 2 * ε / 2 := by
  let S := smoothRadius ε x
  have hS : 0 < S := radius_pos hε x
  have hσ₂ : σ ^ 2 ≤ L ^ 2 * S ^ 2 := by
    have h := hσ.trans (mul_le_mul_of_nonneg_left (abs_le_radius ε x) hL)
    nlinarith only [sq_abs σ,
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg (mul_nonneg hL hS.le) (abs_nonneg σ))]
  have hk : ε ^ 2 / (2 * S ^ 3) ≥ 0 := by positivity
  calc
    _ ≤ (ε ^ 2 / (2 * S ^ 3)) * (L ^ 2 * S ^ 2) := mul_le_mul_of_nonneg_left hσ₂ hk
    _ = (L ^ 2 / 2) * (ε ^ 2 / S) := by field_simp
    _ ≤ (L ^ 2 / 2) * ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_iff₀ hS).2
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left (eps_le_radius hε.le x) hε.le)
    _ = _ := by ring

private theorem smoothSlope_mul_le_negPart {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    smoothSlope ε x * y ≤ negPart y := by
  rcases le_total 0 y with hy | hy
  · exact (mul_nonpos_of_nonpos_of_nonneg (smoothSlope_bounds hε x).2 hy).trans (le_max_right ..)
  · exact (mul_le_mul_of_nonpos_right (smoothSlope_bounds hε x).1 hy).trans
      (by simpa only [neg_one_mul] using (le_max_left (-y) (0 : ℝ)))

/-- The two neighbors contribute their negative parts. The ordered source is
favorable and the diagonal term costs at most the smoothing width. -/
theorem smoothSlope_drift_le {ε a q : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (x y z : ℝ) : smoothSlope ε x * (a * (y + z - 2 * x) + q) ≤
      a * (negPart y + negPart z + ε) := by
  have hdiag : -(2 * x) * smoothSlope ε x ≤ ε := by
    rcases le_total x 0 with hx | hx
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (smoothSlope_bounds hε x).2).trans hε.le
    · let S := smoothRadius ε x
      have hS : 0 < S := radius_pos hε x
      have hxS : x ≤ S := (le_abs_self x).trans (abs_le_radius ε x)
      have hd : 0 ≤ S - x := sub_nonneg.mpr hxS
      have hh : S - x ≤ ε := by
        have H := radius_le_abs_add hε.le x
        rw [abs_of_nonneg hx] at H
        linarith
      calc
        _ = (x / S) * (S - x) := by
          change -(2 * x) * ((x / S - 1) / 2) = (x / S) * (S - x)
          field_simp
          ring
        _ ≤ 1 * (S - x) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hS).2 (by simpa using hxS)) hd
        _ ≤ _ := by simpa using hh
  calc
    _ ≤ a * (smoothSlope ε x * y + smoothSlope ε x * z + (-(2 * x) * smoothSlope ε x)) := by
      have h := mul_nonpos_of_nonpos_of_nonneg (smoothSlope_bounds hε x).2 hq
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (smoothSlope_mul_le_negPart hε x y)
        (smoothSlope_mul_le_negPart hε x z)) hdiag) ha

end SBM.SelectionLatticeNegativePart

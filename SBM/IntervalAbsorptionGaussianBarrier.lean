import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Set
open scoped Topology

namespace SBM

noncomputable section

private def zeroLeft (f : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then f x else 0

private theorem hasDerivAt_zeroLeft {f f' : ℝ → ℝ} (h₀ : f 0 = 0) (h₁ : f' 0 = 0)
    (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (zeroLeft f) (zeroLeft f' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [zeroLeft, if_neg hx.not_ge]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [zeroLeft, not_le_of_gt hy]
  · rw [zeroLeft, if_pos le_rfl, h₁]
    have ha : HasDerivWithinAt (zeroLeft f) 0 (Ici 0) 0 := by
      have he : EqOn (zeroLeft f) f (Ici 0) := fun y hy ↦ if_pos hy
      exact ((h₁ ▸ hd 0 le_rfl).hasDerivWithinAt).congr he (he (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl))
    have hb : HasDerivWithinAt (zeroLeft f) 0 (Iic 0) 0 := by
      have he : EqOn (zeroLeft f) (fun _ ↦ (0 : ℝ)) (Iic 0) := by
        intro y hy
        rcases lt_or_eq_of_le (mem_Iic.mp hy) with h | rfl
        · simp [zeroLeft, not_le_of_gt h]
        · simp [zeroLeft, h₀]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr he (he (show (0 : ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl))
    apply hasDerivWithinAt_univ.mp
    have hh := ha.union hb
    have he : Ici (0 : ℝ) ∪ Iic 0 = univ := by ext y; simp [le_total]
    rwa [he] at hh
  · rw [zeroLeft, if_pos hx.le]
    apply (hd x hx.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [zeroLeft, hy.le]

private def roundedDistancePart (r : ℝ) : ℝ :=
  zeroLeft (fun x ↦ x ^ 3 / (1 + x)) r

private def roundedDistancePartD (r : ℝ) : ℝ :=
  zeroLeft (fun x ↦ 2 * x - 1 + (1 + x)⁻¹ ^ 2) r

private def roundedDistancePartDD (r : ℝ) : ℝ :=
  zeroLeft (fun x ↦ 2 - 2 * (1 + x)⁻¹ ^ 3) r

private theorem hasDerivAt_roundedDistancePart (r : ℝ) :
    HasDerivAt roundedDistancePart (roundedDistancePartD r) r := by
  apply hasDerivAt_zeroLeft (by norm_num) (by norm_num) _
  intro x hx
  have hx' : 0 < 1 + x := by linarith
  have h := ((hasDerivAt_id x).pow 3).div ((hasDerivAt_id x).const_add 1) hx'.ne'
  convert h using 1
  norm_num [id_eq]
  field_simp
  ring

private theorem hasDerivAt_roundedDistancePartD (r : ℝ) :
    HasDerivAt roundedDistancePartD (roundedDistancePartDD r) r := by
  apply hasDerivAt_zeroLeft (by norm_num) (by norm_num) _
  intro x hx
  have hx' : 0 < 1 + x := by linarith
  have h := (((hasDerivAt_id x).const_mul 2).sub_const 1).add
    ((((hasDerivAt_id x).const_add 1).inv hx'.ne').pow 2)
  convert h using 1
  norm_num [id_eq]
  field_simp
  ring

private theorem roundedDistancePart_nonneg (r : ℝ) : 0 ≤ roundedDistancePart r := by
  by_cases h : 0 ≤ r
  · unfold roundedDistancePart zeroLeft
    rw [if_pos h]
    positivity
  · simp [roundedDistancePart, zeroLeft, h]

private theorem roundedDistancePartDD_nonneg (r : ℝ) : 0 ≤ roundedDistancePartDD r := by
  by_cases h : 0 ≤ r
  · have h₁ : 0 ≤ (1 + r)⁻¹ := by positivity
    have h₂ : (1 + r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    unfold roundedDistancePartDD zeroLeft
    rw [if_pos h]
    linarith [pow_le_one₀ h₁ h₂ (n := 3)]
  · simp [roundedDistancePartDD, zeroLeft, h]

private theorem roundedDistancePartD_sq_le (r : ℝ) :
    roundedDistancePartD r ^ 2 ≤ 4 * roundedDistancePart r := by
  by_cases h : 0 ≤ r
  · have hr : 0 < 1 + r := by linarith
    unfold roundedDistancePartD roundedDistancePart zeroLeft
    rw [if_pos h, if_pos h]
    dsimp only
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hr).mpr
    apply le_of_sub_nonneg
    have he : (4 * r ^ 3 - (2 * r - 1 + (1 + r)⁻¹ ^ 2) ^ 2 * (1 + r)) =
        r ^ 3 * (4 + 3 * r) / (1 + r) ^ 3 := by field_simp; ring
    rw [he]
    positivity
  · simp [roundedDistancePartD, roundedDistancePart, zeroLeft, h]

private theorem roundedDistancePart_lower {r : ℝ} (h : 0 ≤ r) :
    r ^ 2 - r ≤ roundedDistancePart r := by
  have hr : 0 < 1 + r := by linarith
  unfold roundedDistancePart zeroLeft
  rw [if_pos h]
  apply (le_div_iff₀ hr).mpr
  nlinarith [mul_nonneg h h]

/-- A twice-differentiable rounded squared distance from the archive's interval. -/
def intervalRoundedDistanceSq (x : ℝ) : ℝ :=
  roundedDistancePart (x - 1) + roundedDistancePart (-x - 1)

private def intervalRoundedDistanceSqD (x : ℝ) : ℝ :=
  roundedDistancePartD (x - 1) - roundedDistancePartD (-x - 1)

private def intervalRoundedDistanceSqDD (x : ℝ) : ℝ :=
  roundedDistancePartDD (x - 1) + roundedDistancePartDD (-x - 1)

private theorem hasDerivAt_intervalRoundedDistanceSq (x : ℝ) :
    HasDerivAt intervalRoundedDistanceSq (intervalRoundedDistanceSqD x) x := by
  have hl := (hasDerivAt_roundedDistancePart (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
  have hr := (hasDerivAt_roundedDistancePart (-x - 1)).comp x ((hasDerivAt_id x).neg.sub_const 1)
  simpa [intervalRoundedDistanceSq, intervalRoundedDistanceSqD, Function.comp_def, sub_eq_add_neg] using hl.add hr

private theorem hasDerivAt_intervalRoundedDistanceSqD (x : ℝ) :
    HasDerivAt intervalRoundedDistanceSqD (intervalRoundedDistanceSqDD x) x := by
  have hl := (hasDerivAt_roundedDistancePartD (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
  have hr := (hasDerivAt_roundedDistancePartD (-x - 1)).comp x ((hasDerivAt_id x).neg.sub_const 1)
  simpa [intervalRoundedDistanceSqD, intervalRoundedDistanceSqDD, Function.comp_def, sub_eq_add_neg] using hl.sub hr

theorem intervalRoundedDistanceSq_nonneg (x : ℝ) :
    0 ≤ intervalRoundedDistanceSq x :=
  add_nonneg (roundedDistancePart_nonneg _) (roundedDistancePart_nonneg _)

theorem intervalRoundedDistanceSq_eq_zero {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    intervalRoundedDistanceSq x = 0 := by
  have h (r : ℝ) (hr : r ≤ 0) : roundedDistancePart r = 0 := by
    rcases lt_or_eq_of_le hr with hl | rfl
    · simp [roundedDistancePart, zeroLeft, not_le_of_gt hl]
    · norm_num [roundedDistancePart, zeroLeft]
  unfold intervalRoundedDistanceSq
  rw [h (x - 1) (sub_nonpos.mpr hx.2), h (-x - 1) (by linarith [hx.1]), add_zero]

theorem intervalRoundedDistanceSq_ge (x : ℝ) :
    x ^ 2 / 2 - 5 / 2 ≤ intervalRoundedDistanceSq x := by
  by_cases hx : 1 ≤ x
  · refine (show x ^ 2 / 2 - 5 / 2 ≤ (x - 1) ^ 2 - (x - 1) by nlinarith [sq_nonneg (x - 3)]).trans ?_
    exact (roundedDistancePart_lower (sub_nonneg.mpr hx)).trans
      (le_add_of_nonneg_right (roundedDistancePart_nonneg _))
  · by_cases hx' : x ≤ -1
    · refine (show x ^ 2 / 2 - 5 / 2 ≤ (-x - 1) ^ 2 - (-x - 1) by nlinarith [sq_nonneg (x + 3)]).trans ?_
      exact (roundedDistancePart_lower (by linarith)).trans (le_add_of_nonneg_left (roundedDistancePart_nonneg _))
    · have hsq := mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1 + x by linarith)
      exact (show x ^ 2 / 2 - 5 / 2 ≤ 0 by nlinarith).trans (intervalRoundedDistanceSq_nonneg x)

private theorem intervalRoundedDistanceSqD_sq_le (x : ℝ) :
    intervalRoundedDistanceSqD x ^ 2 ≤ 4 * intervalRoundedDistanceSq x := by
  unfold intervalRoundedDistanceSqD intervalRoundedDistanceSq
  by_cases hx : 0 ≤ x
  · rw [show roundedDistancePartD (-x - 1) = 0 by
      simp [roundedDistancePartD, zeroLeft, show ¬0 ≤ -x - 1 by linarith], sub_zero]
    exact (roundedDistancePartD_sq_le _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (roundedDistancePart_nonneg _)) (by norm_num))
  · rw [show roundedDistancePartD (x - 1) = 0 by
      simp [roundedDistancePartD, zeroLeft, show ¬0 ≤ x - 1 by linarith], zero_sub, neg_sq]
    exact (roundedDistancePartD_sq_le _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (roundedDistancePart_nonneg _)) (by norm_num))

/-- The amplitude used in the interval barrier. It is independent of the
height of the initial interval datum. -/
noncomputable def intervalAbsorptionBarrierAmplitude : ℝ := 2 * Real.exp 4

/-- A spatially twice-differentiable barrier with the archived Gaussian
coefficient. The rounded distance differs from squared distance by lower
order terms at infinity and vanishes on the whole initial interval. -/
noncomputable def intervalAbsorptionGaussianBarrier (s x : ℝ) : ℝ :=
  intervalAbsorptionBarrierAmplitude / s * Real.exp (-(3 / 8 : ℝ) * intervalRoundedDistanceSq x / s)

theorem intervalAbsorptionBarrierAmplitude_pos : 0 < intervalAbsorptionBarrierAmplitude := by
  unfold intervalAbsorptionBarrierAmplitude
  positivity

theorem intervalAbsorptionGaussianBarrier_nonneg {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 ≤ intervalAbsorptionGaussianBarrier s x := by
  unfold intervalAbsorptionGaussianBarrier
  have := intervalAbsorptionBarrierAmplitude_pos
  positivity

theorem intervalAbsorptionGaussianBarrier_at_interval {s x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    intervalAbsorptionGaussianBarrier s x = intervalAbsorptionBarrierAmplitude / s := by
  simp [intervalAbsorptionGaussianBarrier, intervalRoundedDistanceSq_eq_zero hx]

theorem continuousOn_intervalAbsorptionGaussianBarrier :
    ContinuousOn (fun p : ℝ × ℝ ↦ intervalAbsorptionGaussianBarrier p.1 p.2)
      (Ioi 0 ×ˢ (univ : Set ℝ)) := by
  have hF : Continuous intervalRoundedDistanceSq :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_intervalRoundedDistanceSq x).continuousAt
  have hfst : ContinuousOn Prod.fst (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    continuous_fst.continuousOn
  have hne (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ (univ : Set ℝ)) : p.1 ≠ 0 := hp.1.ne'
  unfold intervalAbsorptionGaussianBarrier
  exact (continuousOn_const.div hfst hne).mul
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (hF.comp continuous_snd).continuousOn).div hfst hne))

private theorem hasDerivAt_intervalBarrier_space {s : ℝ} (_hs : 0 < s) (x : ℝ) :
    HasDerivAt (intervalAbsorptionGaussianBarrier s)
      (intervalAbsorptionGaussianBarrier s x * (-(3 / 8 : ℝ) * intervalRoundedDistanceSqD x / s)) x := by
  have h := (((hasDerivAt_intervalRoundedDistanceSq x).const_mul (-(3 / 8 : ℝ))).div_const s).exp.const_mul
    (intervalAbsorptionBarrierAmplitude / s)
  convert h using 1
  unfold intervalAbsorptionGaussianBarrier
  ring

theorem differentiable_intervalAbsorptionGaussianBarrier {s : ℝ} (hs : 0 < s) :
    Differentiable ℝ (intervalAbsorptionGaussianBarrier s) :=
  fun x ↦ (hasDerivAt_intervalBarrier_space hs x).differentiableAt

theorem hasDerivAt_intervalAbsorptionGaussianBarrier_time {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun r ↦ intervalAbsorptionGaussianBarrier r x)
      (intervalAbsorptionGaussianBarrier s x / s * (-1 + (3 / 8 : ℝ) * intervalRoundedDistanceSq x / s)) s := by
  have h := ((hasDerivAt_const s intervalAbsorptionBarrierAmplitude).div (hasDerivAt_id s) hs.ne').mul
    (((hasDerivAt_const s (-(3 / 8 : ℝ) * intervalRoundedDistanceSq x)).div (hasDerivAt_id s) hs.ne').exp)
  convert h using 1
  unfold intervalAbsorptionGaussianBarrier
  simp only [id_eq, Pi.div_apply]
  field_simp
  ring

private theorem hasDerivAt_intervalBarrier_spaceD {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (deriv (intervalAbsorptionGaussianBarrier s))
      (intervalAbsorptionGaussianBarrier s x *
        ((-(3 / 8 : ℝ) * intervalRoundedDistanceSqD x / s) ^ 2 -
          (3 / 8 : ℝ) * intervalRoundedDistanceSqDD x / s)) x := by
  have he : deriv (intervalAbsorptionGaussianBarrier s) =
      fun y ↦ intervalAbsorptionGaussianBarrier s y * (-(3 / 8 : ℝ) * intervalRoundedDistanceSqD y / s) :=
    funext fun y ↦ (hasDerivAt_intervalBarrier_space hs y).deriv
  rw [he]
  have h := (hasDerivAt_intervalBarrier_space hs x).mul
    (((hasDerivAt_intervalRoundedDistanceSqD x).const_mul (-(3 / 8 : ℝ))).div_const s)
  convert h using 1
  ring

theorem differentiable_deriv_intervalAbsorptionGaussianBarrier {s : ℝ} (hs : 0 < s) :
    Differentiable ℝ (deriv (intervalAbsorptionGaussianBarrier s)) :=
  fun x ↦ (hasDerivAt_intervalBarrier_spaceD hs x).differentiableAt

/-- The rounded interval barrier satisfies the quadratic supersolution
inequality everywhere as an ordinary differential inequality. -/
theorem intervalAbsorptionGaussianBarrier_super {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 ≤ deriv (fun r ↦ intervalAbsorptionGaussianBarrier r x) s -
      deriv (deriv (intervalAbsorptionGaussianBarrier s)) x / 2 +
      intervalAbsorptionGaussianBarrier s x ^ 2 / 2 := by
  rw [(hasDerivAt_intervalAbsorptionGaussianBarrier_time hs x).deriv,
    (hasDerivAt_intervalBarrier_spaceD hs x).deriv]
  let F := intervalRoundedDistanceSq x
  let B := intervalAbsorptionGaussianBarrier s x
  let w := F / s
  have hB : 0 ≤ B := intervalAbsorptionGaussianBarrier_nonneg hs x
  have hw : 0 ≤ w := div_nonneg (intervalRoundedDistanceSq_nonneg x) hs.le
  have hmain : 0 ≤ -1 + (3 / 32 : ℝ) * w + Real.exp (4 - (3 / 8 : ℝ) * w) := by
    by_cases hw' : 32 / 3 ≤ w
    · linarith [Real.exp_nonneg (4 - (3 / 8 : ℝ) * w)]
    · have he : 1 ≤ Real.exp (4 - (3 / 8 : ℝ) * w) :=
        Real.one_le_exp (by linarith)
      linarith
  have hdd : 0 ≤ intervalRoundedDistanceSqDD x :=
    add_nonneg (roundedDistancePartDD_nonneg _) (roundedDistancePartDD_nonneg _)
  have hd₀ : (intervalRoundedDistanceSqD x) ^ 2 / s ≤ 4 * w := by
    unfold w F
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (intervalRoundedDistanceSqD_sq_le x) hs.le
  have he : B * s / 2 = Real.exp (4 - (3 / 8 : ℝ) * w) := by
    dsimp [B, w, F, intervalAbsorptionGaussianBarrier, intervalAbsorptionBarrierAmplitude]
    rw [sub_eq_add_neg, Real.exp_add]
    have hexp : -(3 / 8 : ℝ) * intervalRoundedDistanceSq x / s =
        -((3 / 8 : ℝ) * (intervalRoundedDistanceSq x / s)) := by ring
    rw [hexp]
    field_simp
  have hl : 0 ≤ -1 + (3 / 8 : ℝ) * w +
      (3 / 16 : ℝ) * intervalRoundedDistanceSqDD x -
      (9 / 128 : ℝ) * (intervalRoundedDistanceSqD x ^ 2 / s) + B * s / 2 := by
    rw [he]
    linarith only [hmain, hdd, hd₀]
  refine (mul_nonneg (div_nonneg hB hs.le) hl).trans_eq ?_
  change B / s * _ = B / s * _ - B * _ / 2 + B ^ 2 / 2
  dsimp [w, F]
  field_simp
  ring

/-- The smooth barrier retains the exact terminal exponent in the archive. -/
theorem intervalAbsorptionGaussianBarrier_terminal {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1)
    (x : ℝ) :
    intervalAbsorptionGaussianBarrier s x ≤
      (2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) *
        Real.exp (-(3 / 16 : ℝ) * x ^ 2) := by
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hs.1
  have hF := intervalRoundedDistanceSq_nonneg x
  have hF' : x ^ 2 / 2 - 5 / 2 ≤ intervalRoundedDistanceSq x / s :=
    (intervalRoundedDistanceSq_ge x).trans
      ((le_div_iff₀ hs₀).mpr (mul_le_of_le_one_right hF hs.2))
  have hC := intervalAbsorptionBarrierAmplitude_pos.le
  have hamp : intervalAbsorptionBarrierAmplitude / s ≤ 2 * intervalAbsorptionBarrierAmplitude := by
    apply (div_le_iff₀ hs₀).mpr
    nlinarith only [mul_nonneg hC (show 0 ≤ 2 * s - 1 by linarith [hs.1])]
  unfold intervalAbsorptionGaussianBarrier
  calc
    _ ≤ (2 * intervalAbsorptionBarrierAmplitude) *
        Real.exp (15 / 16 + -(3 / 16 : ℝ) * x ^ 2) :=
      mul_le_mul hamp (Real.exp_le_exp.mpr (by rw [mul_div_assoc]; linarith [hF']))
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [Real.exp_add, ← mul_assoc]

end

end SBM

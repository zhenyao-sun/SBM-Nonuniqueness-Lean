import SBM.SelectionLatticeScalarIto
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set Filter Topology Function

namespace SBM

/-- A cutoff equal to one between zero and its upper threshold and zero
outside the unit-width extensions on both sides. -/
private def entropyCutoff (H x : ℝ) : ℝ :=
  max 0 (min 1 (x + 1)) * max 0 (min 1 (H + 1 - x))

/-- Smooth entropy regularization, with continuous bounded curvature.
Inside the active interval it is the curvature of v log v shifted by ν. -/
noncomputable def criticalEntropyCurvature (ν H x : ℝ) : ℝ :=
  entropyCutoff H x / (max 0 x + ν)

noncomputable def criticalEntropySlope (ν H x : ℝ) : ℝ :=
  1 + Real.log ν + ∫ r in (0 : ℝ)..x, criticalEntropyCurvature ν H r

noncomputable def criticalEntropyTest (ν H x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..x, criticalEntropySlope ν H r

private theorem entropyCutoff_nonneg (H x : ℝ) : 0 ≤ entropyCutoff H x :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

private theorem entropyCutoff_le_one (H x : ℝ) : entropyCutoff H x ≤ 1 := by
  exact mul_le_one₀ (max_le zero_le_one (min_le_left _ _))
    (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

theorem criticalEntropyCurvature_bounds {ν H : ℝ} (hν : 0 < ν) (x : ℝ) :
    0 ≤ criticalEntropyCurvature ν H x ∧ criticalEntropyCurvature ν H x ≤ ν⁻¹ := by
  have hden : 0 < max 0 x + ν := add_pos_of_nonneg_of_pos (le_max_left _ _) hν
  refine ⟨div_nonneg (entropyCutoff_nonneg _ _) hden.le, ?_⟩
  calc
    _ ≤ 1 / (max 0 x + ν) :=
      div_le_div_of_nonneg_right (entropyCutoff_le_one _ _) hden.le
    _ ≤ _ := by
      rw [one_div]
      exact (inv_le_inv₀ hden hν).2 (le_add_of_nonneg_left (le_max_left _ _))

theorem criticalEntropyCurvature_eq {ν H x : ℝ} (hx : x ∈ Icc 0 H) :
    criticalEntropyCurvature ν H x = (x + ν)⁻¹ := by
  have h₁ : 1 ≤ x + 1 := by linarith [hx.1]
  have h₂ : 1 ≤ H + 1 - x := by linarith [hx.2]
  simp only [criticalEntropyCurvature, entropyCutoff, min_eq_left h₁, min_eq_left h₂,
    max_eq_right zero_le_one, max_eq_right hx.1, one_mul, one_div]

theorem continuous_criticalEntropyCurvature {ν H : ℝ} (hν : 0 < ν) :
    Continuous (criticalEntropyCurvature ν H) := by
  unfold criticalEntropyCurvature entropyCutoff
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact (add_pos_of_nonneg_of_pos (le_max_left _ _) hν).ne'

theorem hasDerivAt_criticalEntropySlope {ν H : ℝ} (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (criticalEntropySlope ν H) (criticalEntropyCurvature ν H x) x := by
  have hc := continuous_criticalEntropyCurvature (H := H) hν
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

theorem hasDerivAt_criticalEntropyTest {ν H : ℝ} (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (criticalEntropyTest ν H) (criticalEntropySlope ν H x) x := by
  have hc := continuous_iff_continuousAt.mpr (fun r => (hasDerivAt_criticalEntropySlope (H := H) hν r).continuousAt)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- In the active interval the regularized entropy has the exact logarithmic slope. -/
theorem criticalEntropySlope_eq {ν H x : ℝ} (hν : 0 < ν) (hx : x ∈ Icc 0 H) :
    criticalEntropySlope ν H x = 1 + Real.log (x + ν) := by
  let g (r : ℝ) := criticalEntropySlope ν H r - (1 + Real.log (r + ν))
  have hG (r : ℝ) (hr : r ∈ Icc 0 H) : HasDerivAt g 0 r := by
    have hpos : 0 < r + ν := add_pos_of_nonneg_of_pos hr.1 hν
    have hLog := ((Real.hasDerivAt_log hpos.ne').comp r ((hasDerivAt_id r).add_const ν)).const_add 1
    have hd := (hasDerivAt_criticalEntropySlope (H := H) hν r).sub hLog
    simpa only [g, Function.comp_apply, id_eq, mul_one, criticalEntropyCurvature_eq hr, sub_self] using hd
  have hg₀ : g 0 = 0 := by simp [g, criticalEntropySlope]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (0 : ℝ) H) (C := 0) (fun r hr => (hG r hr).hasDerivWithinAt)
    (fun _ _ => by simp) (convex_Icc _ _) ⟨le_rfl, hx.1.trans hx.2⟩ hx
  simpa only [hg₀, sub_zero, zero_mul, norm_le_zero_iff, g, sub_eq_zero] using h

/-- In the active interval the entropy is exactly the translated
logarithmic test, normalized to vanish at zero. -/
theorem criticalEntropyTest_eq {ν H x : ℝ} (hν : 0 < ν) (hx : x ∈ Icc 0 H) :
    criticalEntropyTest ν H x = (x + ν) * Real.log (x + ν) - ν * Real.log ν := by
  let g (r : ℝ) := criticalEntropyTest ν H r - ((r + ν) * Real.log (r + ν) - ν * Real.log ν)
  have hG (r : ℝ) (hr : r ∈ Icc 0 H) : HasDerivAt g 0 r := by
    have hpos : 0 < r + ν := add_pos_of_nonneg_of_pos hr.1 hν
    have ha := (hasDerivAt_id r).add_const ν
    have hLog := (Real.hasDerivAt_log hpos.ne').comp r ha
    have hJ : HasDerivAt (fun r => (r + ν) * Real.log (r + ν) - ν * Real.log ν)
        (1 + Real.log (r + ν)) r := by
      convert (ha.mul hLog).sub_const (ν * Real.log ν) using 1
      simp only [Function.comp_apply, id_eq, mul_one, one_mul, mul_inv_cancel₀ hpos.ne']
      ring
    simpa only [g, criticalEntropySlope_eq hν hr, sub_self] using
      (hasDerivAt_criticalEntropyTest (H := H) hν r).sub hJ
  have hg₀ : g 0 = 0 := by simp [g, criticalEntropyTest]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (0 : ℝ) H) (C := 0) (fun r hr => (hG r hr).hasDerivWithinAt)
    (fun _ _ => by simp) (convex_Icc _ _) ⟨le_rfl, hx.1.trans hx.2⟩ hx
  simpa only [hg₀, sub_zero, zero_mul, norm_le_zero_iff, g, sub_eq_zero] using h


private theorem abs_entropyCutoff_sub_le (H x y : ℝ) :
    |entropyCutoff H x - entropyCutoff H y| ≤ 2 * |x - y| := by
  let L (r : ℝ) := max 0 (min 1 (r + 1))
  let R (r : ℝ) := max 0 (min 1 (H + 1 - r))
  have hL (r : ℝ) : |L r| ≤ 1 := abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _),
    max_le zero_le_one (min_le_left _ _)⟩
  have hR (r : ℝ) : |R r| ≤ 1 := abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _),
    max_le zero_le_one (min_le_left _ _)⟩
  have hLdiff : |L x - L y| ≤ |x - y| := by
    dsimp only [L]
    rw [max_comm 0, max_comm 0 (min 1 (y + 1))]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    simpa using (abs_min_sub_min_le_max 1 (x + 1) 1 (y + 1))
  have hRdiff : |R x - R y| ≤ |x - y| := by
    dsimp only [R]
    rw [max_comm 0, max_comm 0 (min 1 (H + 1 - y))]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    simpa [abs_sub_comm x y] using (abs_min_sub_min_le_max 1 (H + 1 - x) 1 (H + 1 - y))
  change |L x * R x - L y * R y| ≤ _
  rw [show L x * R x - L y * R y = (L x - L y) * R x + L y * (R x - R y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul]
  exact add_le_add
    ((mul_le_mul hLdiff (hR x) (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _))
    ((mul_le_mul (hL y) hRdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- Explicit global Lipschitz bound for the bounded entropy curvature. -/
theorem abs_criticalEntropyCurvature_sub_le {ν H : ℝ} (hν : 0 < ν) (x y : ℝ) :
    |criticalEntropyCurvature ν H x - criticalEntropyCurvature ν H y| ≤
      (2 * ν⁻¹ + (ν ^ 2)⁻¹) * |x - y| := by
  let d (r : ℝ) := max 0 r + ν
  have hD (r : ℝ) : ν ≤ d r := le_add_of_nonneg_left (le_max_left _ _)
  have hd (r : ℝ) : 0 < d r := hν.trans_le (hD r)
  have hDiff : |d y - d x| ≤ |x - y| := by
    dsimp only [d]
    rw [add_sub_add_right_eq_sub, max_comm 0, max_comm 0 x, abs_sub_comm x y]
    exact abs_max_sub_max_le_abs _ _ _
  have hInv : |(d x)⁻¹ - (d y)⁻¹| ≤ (ν ^ 2)⁻¹ * |x - y| := by
    rw [inv_sub_inv (hd x).ne' (hd y).ne', abs_div, abs_of_pos (mul_pos (hd x) (hd y)),
      ← div_eq_inv_mul]
    exact div_le_div₀ (abs_nonneg _) hDiff (sq_pos_of_pos hν) (by
      simpa only [pow_two] using mul_le_mul (hD x) (hD y) hν.le (hd x).le)
  change |entropyCutoff H x / d x - entropyCutoff H y / d y| ≤ _
  simp only [div_eq_mul_inv]
  rw [show entropyCutoff H x * (d x)⁻¹ - entropyCutoff H y * (d y)⁻¹ =
    (entropyCutoff H x - entropyCutoff H y) * (d x)⁻¹ +
      entropyCutoff H y * ((d x)⁻¹ - (d y)⁻¹) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hd x).le),
    abs_of_nonneg (entropyCutoff_nonneg H y), add_mul]
  apply add_le_add
  · exact (mul_le_mul (abs_entropyCutoff_sub_le H x y) ((inv_le_inv₀ (hd x) hν).2 (hD x))
      (inv_nonneg.mpr (hd x).le) (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul (entropyCutoff_le_one H y) hInv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)


/-- The cutoff entropy slope is globally bounded, including at the two
extensions of the active interval. -/
theorem criticalEntropySlope_bounded {ν H : ℝ} (hν : 0 < ν) :
    ∃ R > 0, ∀ x, |criticalEntropySlope ν H x| ≤ R := by
  have hc := continuous_criticalEntropyCurvature (H := H) hν
  have hSupp : HasCompactSupport (criticalEntropyCurvature ν H) := by
    apply HasCompactSupport.intro (K := Icc (-1 : ℝ) (H + 1)) isCompact_Icc
    intro x hx
    have h := not_and_or.mp (show ¬(-1 ≤ x ∧ x ≤ H + 1) from hx)
    rcases h with hlo | hhi
    · have h₀ : x + 1 ≤ 0 := by linarith [lt_of_not_ge hlo]
      simp [criticalEntropyCurvature, entropyCutoff, min_eq_right (h₀.trans zero_le_one), max_eq_left h₀]
    · have h₀ : H + 1 - x ≤ 0 := by linarith [lt_of_not_ge hhi]
      simp [criticalEntropyCurvature, entropyCutoff, min_eq_right (h₀.trans zero_le_one), max_eq_left h₀]
  have hcI : Integrable (criticalEntropyCurvature ν H) volume := hc.integrable_of_hasCompactSupport hSupp
  let R := |1 + Real.log ν| + (∫ r, ‖criticalEntropyCurvature ν H r‖) + 1
  have hR : 0 < R := by
    unfold R
    have hi : 0 ≤ ∫ r, ‖criticalEntropyCurvature ν H r‖ := integral_nonneg fun _ => norm_nonneg _
    linarith [abs_nonneg (1 + Real.log ν)]
  refine ⟨R, hR, fun x => ?_⟩
  have hB : |∫ r in (0 : ℝ)..x, criticalEntropyCurvature ν H r| ≤
      ∫ r, ‖criticalEntropyCurvature ν H r‖ := by
    have hNorm := intervalIntegral.norm_integral_le_integral_norm_uIoc
      (a := 0) (b := x) (f := criticalEntropyCurvature ν H) (μ := volume)
    rw [← Real.norm_eq_abs]
    exact hNorm.trans (setIntegral_le_integral hcI.norm (ae_of_all _ fun _ => norm_nonneg _))
  exact (abs_add_le _ _).trans ((add_le_add_left hB _).trans
    (le_add_of_nonneg_right zero_le_one))


/-- The logarithmic derivative singularity is canceled by the square-root
factor in the drift of the weighted gap. -/
theorem abs_criticalEntropySlope_mul_sqrt_le {ν H x : ℝ}
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hH : 1 ≤ H) (hx : x ∈ Icc 0 1) :
    |criticalEntropySlope ν H x| * Real.sqrt x ≤ 3 := by
  rcases hx.1.eq_or_lt with rfl | hx₀
  · simp
  have hs := Real.sqrt_pos.2 hx₀
  have hs₁ : Real.sqrt x ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hx.2
  have hlogLo := Real.strictMonoOn_log.monotoneOn
    (show x ∈ Ioi (0 : ℝ) from hx₀) (show x + ν ∈ Ioi (0 : ℝ) from add_pos hx₀ hν)
    (le_add_of_nonneg_right hν.le)
  have hlogHi := Real.log_le_sub_one_of_pos (show 0 < x + ν by positivity)
  have hlogS := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hlogS
  have hlogEq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    simpa only [Real.sq_sqrt hx.1, Nat.cast_ofNat] using (Real.log_pow (Real.sqrt x) 2)
  have hNeg : (-Real.log (x + ν)) * Real.sqrt x ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hlogS hs.le
    rw [sub_mul, inv_mul_cancel₀ hs.ne', one_mul] at h
    have h' := mul_le_mul_of_nonneg_right hlogLo hs.le
    rw [hlogEq, mul_assoc] at h'
    linarith
  rw [criticalEntropySlope_eq hν ⟨hx.1, hx.2.trans hH⟩, ← abs_of_nonneg hs.le, ← abs_mul,
    abs_le]
  constructor
  · rw [add_mul, one_mul]
    linarith [hs.le, neg_mul (Real.log (x + ν)) (Real.sqrt x)]
  · have hpos : (1 + Real.log (x + ν)) * Real.sqrt x ≤ 2 * Real.sqrt x :=
      mul_le_mul_of_nonneg_right (by linarith [hx.2]) hs.le
    linarith

/-- On the nonnegative half line, the slope grows at most logarithmically
and is bounded beyond the cutoff. -/
theorem criticalEntropySlope_le_clipped_log {ν H x : ℝ}
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hH : 1 ≤ H) (hx : 0 ≤ x) :
    criticalEntropySlope ν H x ≤ 3 + min (Real.log H) (Real.log (max 1 x)) := by
  have hcont := continuous_criticalEntropyCurvature (H := H) hν
  have hlog (y : ℝ) (hy : 0 ≤ y) :
      Real.log (y + ν) ≤ 1 + Real.log (max 1 y) := by
    have hMax : 0 < max 1 y := zero_lt_one.trans_le (le_max_left _ _)
    have harg : 0 < y + ν := add_pos_of_nonneg_of_pos hy hν
    have hRatio := Real.log_le_sub_one_of_pos (div_pos harg hMax)
    rw [Real.log_div harg.ne' hMax.ne'] at hRatio
    have hDiv : (y + ν) / max 1 y ≤ 2 := (div_le_iff₀ hMax).2 (by
      linarith [le_max_left (1 : ℝ) y, le_max_right (1 : ℝ) y])
    linarith
  by_cases hxH : x ≤ H
  · have hm : max 1 x ≤ H := max_le hH hxH
    have hmono := Real.strictMonoOn_log.monotoneOn
      (show max 1 x ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _)))
      (show H ∈ Ioi (0 : ℝ) from zero_lt_one.trans_le hH) hm
    rw [min_eq_right hmono, criticalEntropySlope_eq hν ⟨hx, hxH⟩]
    linarith [hlog x hx]
  · have hHx : H ≤ x := le_of_not_ge hxH
    have hHpos : 0 < H := zero_lt_one.trans_le hH
    have hmono := Real.strictMonoOn_log.monotoneOn
      (show H ∈ Ioi (0 : ℝ) from hHpos)
      (show max 1 x ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _)))
      (hHx.trans (le_max_right _ _))
    rw [min_eq_left hmono]
    let F := criticalEntropyCurvature ν H
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 H) (hcont.intervalIntegrable H x)
    have hAdd' : criticalEntropySlope ν H x =
        criticalEntropySlope ν H H + ∫ r in H..x, F r := by
      unfold criticalEntropySlope F
      rw [← hAdd]
      ring
    have hTail : (∫ r in H..x, F r) ≤ 1 := by
      let y := min x (H + 1)
      have hHy : H ≤ y := le_min hHx (by linarith)
      have hyx : y ≤ x := min_le_left _ _
      have hZero : (∫ r in y..x, F r) = 0 := by
        by_cases hb : x ≤ H + 1
        · simp [y, min_eq_left hb]
        · rw [show y = H + 1 from min_eq_right (le_of_not_ge hb),
            intervalIntegral.integral_of_le (le_of_not_ge hb)]
          apply setIntegral_eq_zero_of_forall_eq_zero
          intro r hr
          have h₀ : H + 1 - r ≤ 0 := by linarith [hr.1]
          simp [F, criticalEntropyCurvature, entropyCutoff,
            min_eq_right (h₀.trans zero_le_one), max_eq_left h₀]
      have hBound : (∫ r in H..y, F r) ≤ ∫ _ in H..y, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on hHy (hcont.intervalIntegrable _ _)
          (intervalIntegrable_const)
        intro r hr
        have hden : 1 ≤ max 0 r + ν := by
          linarith [hr.1, le_max_right (0 : ℝ) r, hν.le]
        exact (div_le_iff₀ (zero_lt_one.trans_le hden)).2
          (by simpa only [one_mul] using (entropyCutoff_le_one H r).trans hden)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable H y) (hcont.intervalIntegrable y x), hZero, add_zero]
      exact hBound.trans (by
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        linarith [min_le_right x (H + 1)])
    rw [hAdd', criticalEntropySlope_eq hν ⟨hHpos.le, le_rfl⟩]
    linarith [show Real.log (H + ν) ≤ 1 + Real.log H by simpa [max_eq_right hH] using hlog H hHpos.le]

/-- Endpoint bound for the smooth cutoff entropy test. -/
theorem criticalEntropyTest_le_clipped_log {ν H x : ℝ}
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hH : 1 ≤ H) (hx : 0 ≤ x) :
    criticalEntropyTest ν H x ≤ x * (3 + min (Real.log H) (Real.log (max 1 x))) := by
  let B := (3 + min (Real.log H) (Real.log (max 1 x)))
  have hc := continuous_iff_continuousAt.mpr (fun r =>
    (hasDerivAt_criticalEntropySlope (H := H) hν r).continuousAt)
  have hBound : criticalEntropyTest ν H x ≤ ∫ _ in (0 : ℝ)..x, B := by
    apply intervalIntegral.integral_mono_on hx (hc.intervalIntegrable _ _) intervalIntegrable_const
    intro r hr
    have hm : Real.log (max 1 r) ≤ Real.log (max 1 x) :=
      Real.strictMonoOn_log.monotoneOn (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _)))
        (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _))) (max_le_max le_rfl hr.2)
    exact (criticalEntropySlope_le_clipped_log hν hν₁ hH hr.1).trans
      (add_le_add_left (min_le_min_left _ hm) _)
  simpa only [B, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hBound

private theorem monotone_criticalEntropySlope {ν H : ℝ} (hν : 0 < ν) :
    Monotone (criticalEntropySlope ν H) :=
  monotone_of_deriv_nonneg (fun r => (hasDerivAt_criticalEntropySlope (H := H) hν r).differentiableAt)
    (fun r => by
      rw [(hasDerivAt_criticalEntropySlope (H := H) hν r).deriv]
      exact (criticalEntropyCurvature_bounds hν r).1)

private theorem criticalEntropySlope_nonneg_of_one_le {ν H x : ℝ}
    (hν : 0 < ν) (hH : 1 ≤ H) (hx : 1 ≤ x) :
    0 ≤ criticalEntropySlope ν H x := by
  refine le_trans ?_ (monotone_criticalEntropySlope hν hx)
  rw [criticalEntropySlope_eq hν ⟨zero_le_one, hH⟩]
  linarith [Real.log_nonneg (show 1 ≤ 1 + ν by linarith)]

/-- The entropy slope is positive past one and the regularized entropy
has a uniform lower bound on the nonnegative half line. -/
theorem criticalEntropyTest_ge_neg_one {ν H x : ℝ}
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hH : 1 ≤ H) (hx : 0 ≤ x) :
    -1 ≤ criticalEntropyTest ν H x := by
  have hSmall (r : ℝ) (hr : r ∈ Icc 0 1) : -1 ≤ criticalEntropyTest ν H r := by
    have hpos : 0 < r + ν := add_pos_of_nonneg_of_pos hr.1 hν
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hh := mul_le_mul_of_nonneg_right h hpos.le
    rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul, neg_mul] at hh
    have hνlog := mul_nonpos_of_nonneg_of_nonpos hν.le (Real.log_nonpos hν.le hν₁)
    rw [criticalEntropyTest_eq hν ⟨hr.1, hr.2.trans hH⟩]
    linarith
  by_cases hs : x ≤ 1
  · exact hSmall x ⟨hx, hs⟩
  have hMono : MonotoneOn (criticalEntropyTest ν H) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun r _ => (hasDerivAt_criticalEntropyTest (H := H) hν r).continuousAt.continuousWithinAt
    · exact fun r _ => (hasDerivAt_criticalEntropyTest (H := H) hν r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hasDerivAt_criticalEntropyTest (H := H) hν r).deriv]
      rw [interior_Ici] at hr
      exact criticalEntropySlope_nonneg_of_one_le hν hH (mem_Ioi.mp hr).le
  exact (hSmall 1 ⟨zero_le_one, le_rfl⟩).trans
    (hMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_not_ge hs)) (le_of_not_ge hs))

/-- Two-sided bounds on the truncated logarithmic entropy. -/
theorem clipped_log_sub_one_le_criticalEntropyTest {ν H x : ℝ}
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hH : 1 ≤ H) (hx : 0 ≤ x) :
    x * min (Real.log H) (Real.log (max 1 x)) - 1 ≤ criticalEntropyTest ν H x := by
  by_cases hSmall : x ≤ 1
  · rw [max_eq_left hSmall, Real.log_one, min_eq_right (Real.log_nonneg hH), mul_zero, zero_sub]
    exact criticalEntropyTest_ge_neg_one hν hν₁ hH hx
  have hx₁ : 1 ≤ x := le_of_not_ge hSmall
  have hCore (r : ℝ) (hr : r ∈ Icc 1 H) : r * Real.log r ≤ criticalEntropyTest ν H r := by
    have hpos : 0 < r := zero_lt_one.trans_le hr.1
    have hpos' : 0 < r + ν := add_pos hpos hν
    have hlog := Real.strictMonoOn_log.monotoneOn (mem_Ioi.mpr hpos) (mem_Ioi.mpr hpos')
      (le_add_of_nonneg_right hν.le)
    have hProd := mul_le_mul (le_add_of_nonneg_right hν.le) hlog (Real.log_nonneg hr.1) hpos'.le
    have hνlog := mul_nonpos_of_nonneg_of_nonpos hν.le (Real.log_nonpos hν.le hν₁)
    rw [criticalEntropyTest_eq hν ⟨hpos.le, hr.2⟩]
    linarith
  have hlogMono (r s : ℝ) (hr : 1 ≤ r) (hrs : r ≤ s) : Real.log r ≤ Real.log s := by
    have hp : 0 < r := zero_lt_one.trans_le hr
    exact Real.strictMonoOn_log.monotoneOn (mem_Ioi.mpr hp) (mem_Ioi.mpr (hp.trans_le hrs)) hrs
  rw [max_eq_right hx₁]
  by_cases hxH : x ≤ H
  · rw [min_eq_right (hlogMono x H hx₁ hxH)]
    linarith [hCore x ⟨hx₁, hxH⟩]
  have hHx := le_of_not_ge hxH
  rw [min_eq_left (hlogMono H x hH hHx)]
  have hSlope : Real.log H ≤ criticalEntropySlope ν H H := by
    rw [criticalEntropySlope_eq hν ⟨zero_le_one.trans hH, le_rfl⟩]
    linarith [hlogMono H (H + ν) hH (le_add_of_nonneg_right hν.le)]
  have hcont := continuous_iff_continuousAt.mpr (fun r =>
    (hasDerivAt_criticalEntropySlope (H := H) hν r).continuousAt)
  have hBound : (∫ _ in H..x, Real.log H) ≤ ∫ r in H..x, criticalEntropySlope ν H r := by
    apply intervalIntegral.integral_mono_on hHx intervalIntegrable_const (hcont.intervalIntegrable _ _)
    exact fun r hr => hSlope.trans (monotone_criticalEntropySlope hν hr.1)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 H) (hcont.intervalIntegrable H x)
  change criticalEntropyTest ν H H + _ = criticalEntropyTest ν H x at hAdd
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_mul] at hBound
  linarith [hCore H ⟨hH, le_rfl⟩]

/-- The entropy drift product is bounded uniformly in the smoothing parameter.
The nonnegative mass upper bound controls the large-gap range. -/
theorem abs_criticalEntropySlope_mul_drift_le {ν H p A b C : ℝ}
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hH : 1 ≤ H) (hp : 0 ≤ p) (hpA : p ≤ A)
    (hC : 0 ≤ C) (hb : |b| ≤ C * Real.sqrt (p * A)) :
    |criticalEntropySlope ν H p * b| ≤
      3 * C * Real.sqrt A + C * A * (3 + min (Real.log H) (Real.log (max 1 A))) := by
  have hA : 0 ≤ A := hp.trans hpA
  have hlogA := Real.log_nonneg (le_max_left (1 : ℝ) A)
  have hTerm : 0 ≤ 3 + min (Real.log H) (Real.log (max 1 A)) :=
    add_nonneg (by norm_num) (le_min (Real.log_nonneg hH) hlogA)
  rw [Real.sqrt_mul hp] at hb
  rw [abs_mul]
  by_cases hp₁ : p ≤ 1
  · calc
      _ ≤ |criticalEntropySlope ν H p| * (C * (Real.sqrt p * Real.sqrt A)) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = (|criticalEntropySlope ν H p| * Real.sqrt p) * (C * Real.sqrt A) := by ring
      _ ≤ 3 * (C * Real.sqrt A) := mul_le_mul_of_nonneg_right
        (abs_criticalEntropySlope_mul_sqrt_le hν hν₁ hH ⟨hp, hp₁⟩) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC hA) hTerm)
  · have hPa : p ≤ max 1 A := hpA.trans (le_max_right _ _)
    have hp₁' : 1 ≤ p := le_of_not_ge hp₁
    have hlog : Real.log (max 1 p) ≤ Real.log (max 1 A) :=
      Real.strictMonoOn_log.monotoneOn
        (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _)))
        (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _)))
        (max_le (le_max_left _ _) hPa)
    have hSlope := (criticalEntropySlope_le_clipped_log hν hν₁ hH hp).trans
      (add_le_add_left (min_le_min_left _ hlog) 3)
    have hB : |b| ≤ C * A := by
      refine hb.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpA) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hA)
    rw [abs_of_nonneg (criticalEntropySlope_nonneg_of_one_le hν hH hp₁')]
    exact (mul_le_mul hSlope hB (abs_nonneg _) hTerm).trans
      (by rw [mul_comm (3 + min (Real.log H) (Real.log (max 1 A)))]; exact le_add_of_nonneg_left (by positivity))

open SBM.SelectionLatticeNegativePart SBM.SelectionLatticeScalarGrid

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ}

/-- The entropy lies above every tangent line, also beyond the cutoff. -/
theorem criticalEntropy_tangent_le {ν H : ℝ} (hν : 0 < ν) (x y : ℝ) :
    criticalEntropyTest ν H x + criticalEntropySlope ν H x * (y - x) ≤
      criticalEntropyTest ν H y := by
  let S := criticalEntropySlope ν H
  have hc : Continuous S := continuous_iff_continuousAt.mpr fun r =>
    (hasDerivAt_criticalEntropySlope (H := H) hν r).continuousAt
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 x) (hc.intervalIntegrable x y)
  change criticalEntropyTest ν H x + (∫ r in x..y, S r) = criticalEntropyTest ν H y at hAdd
  rw [← hAdd]
  refine add_le_add_left ?_ _
  rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
  by_cases hxy : x ≤ y
  · exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const
      (hc.intervalIntegrable _ _) (fun r hr => monotone_criticalEntropySlope hν hr.1)
  · rw [intervalIntegral.integral_symm y x, intervalIntegral.integral_symm y x, neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on (le_of_not_ge hxy) (hc.intervalIntegrable _ _)
      intervalIntegrable_const (fun r hr => monotone_criticalEntropySlope hν hr.2)

/-- An integrable scalar variable remains integrable under the smooth
cutoff entropy. -/
theorem integrable_criticalEntropyTest {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {ν H : ℝ} (hν : 0 < ν) (hf : Integrable f μ) :
    Integrable (fun ω => criticalEntropyTest ν H (f ω)) μ := by
  obtain ⟨R, hR₀, hR⟩ := criticalEntropySlope_bounded (H := H) hν
  have hCont := continuous_iff_continuousAt.mpr
    (fun r => (hasDerivAt_criticalEntropyTest (H := H) hν r).continuousAt)
  apply (hf.norm.const_mul R).mono' (hCont.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  filter_upwards [] with ω
  unfold criticalEntropyTest
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := f ω) (f := criticalEntropySlope ν H) (C := R)
    (fun r _ => by simpa only [Real.norm_eq_abs] using hR r)

/-- Exact expected Itô identity for the smoothly clipped entropy after
localization and removal of the stopping. -/
theorem expected_criticalEntropyTest_ito
    {T ν H K₀ : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) (hK₀ : 0 ≤ K₀)
    (X M A E b a : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hE : Adapted F E) (hM : Martingale M F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hAc : ∀ ω, Continuous (fun t => A t ω))
    (hEc : ∀ ω, Continuous (fun t => E t ω))
    (h₀ : ∀ ω, M 0 ω = 0 ∧ |X 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀)
    (hb : Measurable (uncurry b)) (ha : Measurable (uncurry a))
    (hbI : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (haI : Integrable (fun z : Ω × ℝ => a z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hcap : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E r ω ∧ a r ω ∈ Icc 0 (E r ω))
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω + (∫ r in Ioc 0 t, b r ω) ∧ A t ω = ∫ r in Ioc 0 t, a r ω) :
    (∫ ω, criticalEntropyTest ν H (X T ω) ∂P) =
      (∫ ω, criticalEntropyTest ν H (X 0 ω) ∂P) +
      ∫ s in Ioc 0 T, ∫ ω, criticalEntropySlope ν H (X s ω) * b s ω +
        criticalEntropyCurvature ν H (X s ω) * a s ω / 2 ∂P := by
  obtain ⟨R, hR₀, hSlope⟩ := criticalEntropySlope_bounded (H := H) hν
  let test (x : ℝ) := criticalEntropyTest ν H x / R
  let slope (x : ℝ) := criticalEntropySlope ν H x / R
  let curvature (x : ℝ) := criticalEntropyCurvature ν H x / R
  let k := (2 * ν⁻¹ + (ν ^ 2)⁻¹) / R
  let L := ν⁻¹ / R
  have hTest (x : ℝ) : HasDerivAt test (slope x) x :=
    (hasDerivAt_criticalEntropyTest (H := H) hν x).div_const R
  have hDeriv (x : ℝ) : HasDerivAt slope (curvature x) x :=
    (hasDerivAt_criticalEntropySlope (H := H) hν x).div_const R
  have hSm : Continuous slope := continuous_iff_continuousAt.mpr fun x => (hDeriv x).continuousAt
  have hCm : Continuous curvature := (continuous_criticalEntropyCurvature (H := H) hν).div_const R
  have hTm : Measurable test := (continuous_iff_continuousAt.mpr fun x => (hTest x).continuousAt).measurable
  have hSL (x : ℝ) : |slope x| ≤ 1 := by
    unfold slope
    rw [abs_div, abs_of_pos hR₀, div_le_one hR₀]
    exact hSlope x
  have hCL (x : ℝ) : |curvature x| ≤ L := by
    unfold curvature L
    rw [abs_div, abs_of_pos hR₀, abs_of_nonneg (criticalEntropyCurvature_bounds hν x).1]
    exact div_le_div_of_nonneg_right (criticalEntropyCurvature_bounds hν x).2 hR₀.le
  have hCurvLip (x y : ℝ) : |curvature y - curvature x| ≤ k * |y - x| := by
    unfold curvature k
    rw [← sub_div, abs_div, abs_of_pos hR₀]
    exact (div_le_div_of_nonneg_right (abs_criticalEntropyCurvature_sub_le (H := H) hν y x) hR₀.le).trans_eq
      (by ring)
  have hk : 0 ≤ k := by unfold k; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hLip (x y : ℝ) : |test x - test y| ≤ |x - y| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (univ : Set ℝ))
      (fun r _ => (hTest r).hasDerivWithinAt)
      (fun r _ => by simpa only [Real.norm_eq_abs] using hSL r)
      convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs, one_mul] using H
  have hFormula := expected_test_ito (P := P) (F := F) hT test slope curvature hTm hSm hCm hLip hSL hCL hk hL
    (abs_scalar_compensated_step_le hk hTest hDeriv hCL hCurvLip)
    hK₀ X M A E b a hX hE hM hA hXc hMc hAc hEc h₀ hb ha hbI haI hcap hI
  unfold test slope curvature at hFormula
  simp_rw [show ∀ x y r s : ℝ, x / R * y + r / R * s / 2 = (x * y + r * s / 2) / R by
    intro x y r s; ring, integral_div] at hFormula
  apply (div_left_inj' hR₀.ne').mp
  simpa only [add_div] using hFormula

end SBM

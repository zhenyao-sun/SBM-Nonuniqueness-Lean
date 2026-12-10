import SBM.PhysicalProposalKernelEstimates

open MeasureTheory Set
open scoped NNReal

namespace SBM

/-- On the inverse-square slab the kernel has a uniform lower bound of
order `q` when both endpoints are within one inverse strength of the
pole. This is the early factor for each of the two inserted derivatives. -/
theorem exists_finitePointSourceKilledHeatKernel_proposal_slab_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : PhysicalBridgeDrivingLaw μ) :
    ∃ C > (0 : ℝ), ∀ {q c : ℝ}, 0 < q → ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q c v →
      ∀ {r y x : ℝ}, (q ^ 2)⁻¹ ≤ r → r ≤ 2 * (q ^ 2)⁻¹ →
        |y - c| ≤ q⁻¹ → |x - c| ≤ q⁻¹ →
        C * q ≤ finitePointSourceKilledHeatKernel v 0 r y x := by
  let A := Real.sqrt (2 * Real.pi)
  let D := 2 * Real.sqrt 2 / A
  let C := (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-2) * Real.exp (-D)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro q c hq v hv r y x hr hr' hy hx
  have hr₀ : 0 < r := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le hr
  have hdist : |x - y| ≤ 2 * q⁻¹ := by
    rw [show x - y = (x - c) - (y - c) by ring]
    have h := abs_sub_le (x - c) 0 (y - c)
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith
  have hsq : (x - y) ^ 2 ≤ 4 * r := by
    calc
      (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * q⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist 2
      _ = 4 * (q ^ 2)⁻¹ := by rw [mul_pow, inv_pow]; norm_num
      _ ≤ 4 * r := by linarith
  have hGexp : Real.exp (-2) ≤ Real.exp (-(x - y) ^ 2 / (2 * r)) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hqr : q * Real.sqrt r ≤ Real.sqrt 2 := by
    have hq₂ : q ^ 2 * r ≤ 2 := by
      calc
        q ^ 2 * r ≤ q ^ 2 * (2 * (q ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hr' (sq_nonneg q)
        _ = 2 := by field_simp
    simpa only [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le] using Real.sqrt_le_sqrt hq₂
  have hGnorm : q * (Real.sqrt (4 * Real.pi))⁻¹ ≤ (Real.sqrt (2 * Real.pi * r))⁻¹ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv_rev]
    have hP : Real.sqrt (4 * Real.pi) = A * Real.sqrt 2 := by
      dsimp [A]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      congr 1
      ring
    rw [hP, mul_inv_rev, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hA.le)
    rw [← one_div (Real.sqrt r)]
    exact (le_div_iff₀ (Real.sqrt_pos.2 hr₀)).2
      (by
        have hh := mul_le_mul_of_nonneg_right hqr (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)
        calc
          q * (Real.sqrt 2)⁻¹ * Real.sqrt r = (q * Real.sqrt r) * (Real.sqrt 2)⁻¹ := by ring
          _ ≤ Real.sqrt 2 * (Real.sqrt 2)⁻¹ := hh
          _ = 1 := mul_inv_cancel₀ (by positivity))
  have hG : q * (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-2) ≤ heatKernel r (x - y) := by
    rw [heatKernel, if_pos hr₀]
    exact mul_le_mul hGnorm hGexp (Real.exp_pos _).le (by positivity)
  have hK : Real.exp (-D) ≤ Real.exp (-(2 * (q / A) * Real.sqrt r)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    calc
      2 * (q / A) * Real.sqrt r = (2 / A) * (q * Real.sqrt r) := by ring
      _ ≤ (2 / A) * Real.sqrt 2 := mul_le_mul_of_nonneg_left hqr (by positivity)
      _ = D := by dsimp [D]; ring
  calc
    C * q = (q * (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-2)) * Real.exp (-D) := by
      dsimp [C]
      ring
    _ ≤ heatKernel r (x - y) * Real.exp (-(2 * (q / A) * Real.sqrt r)) :=
      mul_le_mul hG hK (Real.exp_pos _).le (heatKernel_nonneg _ _)
    _ ≤ _ := finitePointSourceKilledHeatKernel_shortTime_lower_of_drivingLaw W hq.le hr₀ hv y x

end SBM

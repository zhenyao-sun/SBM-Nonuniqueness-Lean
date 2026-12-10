import SBM.TiltedMartingale

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem clipped_log_negative_loss {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) :
    x * min K (Real.log (max 1 x)) - 1 ≤ x * min K (Real.log x) := by
  rcases eq_or_lt_of_le hx with he | hpos
  · simp [← he]
  by_cases h : 1 ≤ x
  · simp [max_eq_right h]
  · have h₁ : x ≤ 1 := le_of_not_ge h
    have hl := Real.log_nonpos hx h₁
    have hm := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hm
    have hg := mul_le_mul_of_nonneg_left hm hx
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hg
    rw [max_eq_left h₁, Real.log_one, min_eq_right hK, min_eq_right (hl.trans hK), mul_zero, zero_sub]
    linarith

/-- Passing to the gap-size-biased probability loses at most one in
the clipped logarithmic reward, accounting for the negative logarithm. -/
theorem critical_sizeBiased_clip_reward
    {A : Ω → ℝ} (hA : Measurable A) (hAi : Integrable A P) (hA₀ : ∀ᵐ ω ∂P, 0 ≤ A ω)
    {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun ω => min K (Real.log (A ω))) (likelihoodMeasure P A) ∧
      (∫ ω, A ω * min K (Real.log (max 1 (A ω))) ∂P) - 1 ≤
        ∫ ω, min K (Real.log (A ω)) ∂likelihoodMeasure P A := by
  let L (ω : Ω) := min K (Real.log (A ω))
  let C (ω : Ω) := A ω * min K (Real.log (max 1 (A ω)))
  have hLm : Measurable L := measurable_const.min hA.log
  have hCm : Measurable C := hA.mul (measurable_const.min ((measurable_const.max hA).log))
  have hc₀ (x : ℝ) : 0 ≤ min K (Real.log (max 1 x)) :=
    le_min hK (Real.log_nonneg (le_max_left _ _))
  have hC : Integrable C P := (hAi.const_mul K).mono' hCm.aestronglyMeasurable (by
    filter_upwards [hA₀] with ω hω
    change ‖A ω * min K (Real.log (max 1 (A ω)))‖ ≤ K * A ω
    rw [Real.norm_of_nonneg (mul_nonneg hω (hc₀ _)), mul_comm K]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hω)
  have hAL : Integrable (fun ω => A ω * L ω) P :=
    ((hAi.const_mul K).add (integrable_const (1 : ℝ))).mono'
      (hA.mul hLm).aestronglyMeasurable (by
        filter_upwards [hA₀] with ω ho
        have hlo := clipped_log_negative_loss ho hK
        have hUp := mul_le_mul_of_nonneg_left (min_le_left K (Real.log (A ω))) ho
        have hC₀ := mul_nonneg ho (hc₀ (A ω))
        change ‖A ω * L ω‖ ≤ K * A ω + 1
        rw [Real.norm_eq_abs, abs_le]
        unfold L
        constructor <;> linarith only [hlo, hUp, hC₀, mul_nonneg hK ho])
  have hm : Measurable (fun ω => ENNReal.ofReal (A ω)) := hA.ennreal_ofReal
  have ht : ∀ᵐ ω ∂P, ENNReal.ofReal (A ω) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun ω => (ENNReal.ofReal (A ω)).toReal • L ω) =ᵐ[P] fun ω => A ω * L ω :=
    hA₀.mono fun ω hω => by
      change (ENNReal.ofReal (A ω)).toReal • L ω = A ω * L ω
      rw [ENNReal.toReal_ofReal hω, smul_eq_mul]
  refine ⟨(integrable_withDensity_iff_integrable_smul' hm ht).2 (hAL.congr he.symm), ?_⟩
  rw [likelihoodMeasure, integral_withDensity_eq_integral_toReal_smul hm ht, integral_congr_ae he]
  have h := integral_mono_ae (hC.sub (integrable_const 1)) hAL
    (hA₀.mono fun _ hw => clipped_log_negative_loss hw hK)
  change (∫ ω, C ω ∂P) - 1 ≤ _
  rw [show (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P by simp, ← integral_sub hC (integrable_const 1)]
  exact h

end SBM

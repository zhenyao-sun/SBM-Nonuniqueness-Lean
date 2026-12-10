import SBM.SelectionLimitPath
import SBM.SelectionSignedScreenKernelRestart
import SBM.SelectionTwoTimeLaplace
import SBM.HeatFlowInitialDerivative

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionTerminalAtomLimit

open SBM SBM.SelectionLimit SBM.SelectionTwoTimeLaplace
open SBM.SelectionSignedScreenKernelRestart SBM.SelectionPhysicalScreenPerturbation
open SBM.SelectionScreenedVariance

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem integrable_exp_abs_standard :
    Integrable (fun z : ℝ => Real.exp |z|) pointSourceStandardGaussian := by
  have hp : Integrable (fun z : ℝ => Real.exp z) pointSourceStandardGaussian := by
    simpa only [pointSourceStandardGaussian,one_mul] using
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
  have hm : Integrable (fun z : ℝ => Real.exp (-z)) pointSourceStandardGaussian := by
    simpa only [pointSourceStandardGaussian,neg_one_mul] using
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1))
  refine (hp.add hm).mono' (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h.le]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Heat testing converges to atom evaluation while the profile also
moves. A single exponential majorant on the rescaled standard Gaussian
controls the whole spatial line. -/
theorem heat_pairing_tendsto_atom {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0))
    {W : ℕ → WeightedProfile} {w : WeightedProfile} (hW : Tendsto W atTop (𝓝 w)) (x : ℝ) :
    Tendsto (fun n => ∫ y, heatKernel (ε n) (y-x)*fieldValue (W n) y)
      atTop (𝓝 (fieldValue w x)) := by
  have hNear : ∀ᶠ n in atTop, ε n < 1 := hε₀.eventually_lt_const zero_lt_one
  have hNorm : ∀ᶠ n in atTop, ‖W n‖ < ‖w‖+1 :=
    (continuous_norm.continuousAt.tendsto.comp hW).eventually_lt_const
      (lt_add_of_pos_right _ zero_lt_one)
  have hSqrt : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hε₀
  have hRep (n : ℕ) : (∫ y, heatKernel (ε n) (y-x)*fieldValue (W n) y) =
      ∫ z, fieldValue (W n) (Real.sqrt (ε n)*z+x) ∂pointSourceStandardGaussian := by
    simp_rw [show ∀ y : ℝ, heatKernel (ε n) (y-x) = heatKernel (ε n) (x-y) by
      intro y; rw [← heatKernel_neg (ε n) (x-y),neg_sub]]
    rw [← heatFlow_eq_standardGaussian _ (hε n),heatFlow,if_pos (hε n)]
  simp_rw [hRep]
  rw [← show (∫ _ : ℝ, fieldValue w x ∂pointSourceStandardGaussian) = fieldValue w x by simp]
  let C := Real.exp |x| * (‖w‖+1)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => C*Real.exp |z|) (Eventually.of_forall fun n => ?_) ?_
    (integrable_exp_abs_standard.const_mul C) (ae_of_all _ fun z => ?_)
  · exact (continuous_fieldValue.comp (continuous_const.prodMk (by fun_prop))).aestronglyMeasurable
  · filter_upwards [hNear,hNorm] with n hn hnorm
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (fieldValue_nonneg _ _)]
      refine (fieldValue_le _ _).trans ?_
      have hz : |Real.sqrt (ε n)*z+x| ≤ |z|+|x| := by
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (by simpa using Real.sqrt_le_sqrt hn.le)
      have hp := mul_le_mul (Real.exp_le_exp.mpr hz) hnorm.le (norm_nonneg _) (Real.exp_pos _).le
      rw [Real.exp_add] at hp
      exact hp.trans_eq (by dsimp [C]; ring)
  · change Tendsto (fun n => fieldValue (W n) (Real.sqrt (ε n)*z+x)) atTop (𝓝 (fieldValue w x))
    have hArg : Tendsto (fun n => Real.sqrt (ε n)*z+x) atTop (𝓝 x) := by
      simpa only [zero_mul,zero_add] using (hSqrt.mul_const z).add_const x
    have hp : Tendsto (fun n => (W n, Real.sqrt (ε n)*z+x)) atTop (𝓝 (w,x)) :=
      hW.prodMk_nhds hArg
    have hh : Tendsto (fun p : WeightedProfile × ℝ => fieldValue p.1 p.2)
        (𝓝 (w,x)) (𝓝 (fieldValue w x)) := continuous_fieldValue.continuousAt
    have ht := hh.comp hp
    exact ht

private theorem heat_pairing_integrable (w : WeightedProfile) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (fun y => heatKernel ε (y-x)*fieldValue w y) := by
  have he (y : ℝ) : heatKernel ε (y-x) = heatKernel ε (x-y) := by
    rw [← heatKernel_neg ε (x-y),neg_sub]
  simpa only [he] using integrable_heatKernel_fieldValue w hε x

/-- Relative heat error passes to the moving-profile atom limit,
including signed kernels and signed coefficients. -/
theorem heat_perturbed_pairing_tendsto_atom {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) {W : ℕ → WeightedProfile} {w : WeightedProfile}
    (hW : Tendsto W atTop (𝓝 w)) (x C : ℝ)
    {F : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (F n))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hErr : ∀ n y, |F n y-C*heatKernel (ε n) (y-x)| ≤ δ n*heatKernel (ε n) (y-x)) :
    Tendsto (fun n => ∫ y, F n y*fieldValue (W n) y) atTop (𝓝 (C*fieldValue w x)) := by
  let B (n : ℕ) := ∫ y, heatKernel (ε n) (y-x)*fieldValue (W n) y
  have hB : Tendsto B atTop (𝓝 (fieldValue w x)) := heat_pairing_tendsto_atom hε hε₀ hW x
  have hErrInt (n : ℕ) :
      |(∫ y, F n y*fieldValue (W n) y)-C*B n| ≤ δ n*B n := by
    have hi := heat_pairing_integrable (W n) (hε n) x
    have hField : Measurable (fieldValue (W n)) :=
      (continuous_fieldValue.comp (continuous_const.prodMk continuous_id)).measurable
    have hC : Integrable (fun y => (C*heatKernel (ε n) (y-x))*fieldValue (W n) y) := by
      simpa only [mul_assoc] using hi.const_mul C
    have hBound (y : ℝ) : |F n y| ≤ (δ n+|C|)*heatKernel (ε n) (y-x) := calc
      _ ≤ |F n y-C*heatKernel (ε n) (y-x)|+|C*heatKernel (ε n) (y-x)| := by
        simpa only [sub_add_cancel] using abs_add_le (F n y-C*heatKernel (ε n) (y-x))
          (C*heatKernel (ε n) (y-x))
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _),add_mul]
        exact add_le_add_right (hErr n y) _
    have hF : Integrable (fun y => F n y*fieldValue (W n) y) :=
      (hi.const_mul (δ n+|C|)).mono' ((hm n).mul hField).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (fieldValue_nonneg _ _),← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hBound y) (fieldValue_nonneg _ _))
    have he : (∫ y, (C*heatKernel (ε n) (y-x))*fieldValue (W n) y) = C*B n := by
      simp only [B,mul_assoc,integral_const_mul]
    rw [← he, ← integral_sub hF hC]
    refine abs_integral_le_integral_abs.trans ?_
    change _ ≤ δ n * ∫ y, heatKernel (ε n) (y-x)*fieldValue (W n) y
    rw [← integral_const_mul]
    refine integral_mono (hF.sub hC).abs (hi.const_mul _) (fun y => ?_)
    change |F n y*fieldValue (W n) y-(C*heatKernel (ε n) (y-x))*fieldValue (W n) y| ≤ _
    rw [← sub_mul, abs_mul, abs_of_nonneg (fieldValue_nonneg _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hErr n y) (fieldValue_nonneg _ _)
  have hCL := hB.const_mul C
  have hE := hδ.mul hB
  simp only [zero_mul] at hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hCL.sub hE) (by simpa only [add_zero] using hCL.add hE) ?_ ?_
  · exact Eventually.of_forall fun n => by
      have h := (abs_le.mp (hErrInt n)).1
      linarith only [h]
  · exact Eventually.of_forall fun n => by
      have h := (abs_le.mp (hErrInt n)).2
      linarith only [h]

end SBM.SelectionTerminalAtomLimit

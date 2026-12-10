import SBM.RegularizedTwelfthIncrements
import SBM.RegularizedTwelfthMoments
import SBM.WalshPredictableTwelfthDensity

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Remove the deterministic tent heat flow. The stochastic convolution
is prescribed to vanish at time zero. -/
noncomputable def regularizedTentConvolutionPart (u : Field Ω) : Field Ω :=
  fun ω t x => if 0 < t then u ω t x - heatFlow tent t x else 0

/-- The tent reference convolution obeys the uniform anisotropic
twelfth-moment estimate on every finite horizon. -/
theorem WhiteNoise.regularizedTentConvolutionPart_increment_twelfth (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η) (u : Field Ω)
    (hMild : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω)
    {T : ℝ} (hNorm : ∀ p : SpaceTime, p.1 ∈ Ioo 0 T →
      MemLp (fun ω => u ω p.1 p.2) 12 P ∧
        eLpNorm (fun ω => u ω p.1 p.2) 12 P ≤ ENNReal.ofReal (regularizedTwelfthMomentBound T))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x y : ℝ) :
    let D (ω : Ω) := regularizedTentConvolutionPart u ω t x - regularizedTentConvolutionPart u ω s y
    MemLp D 12 P ∧
      eLpNorm D 12 P ^ 2 ≤ ENNReal.ofReal ((44 * regularizedTwelfthMomentBound T / Real.sqrt Real.pi) *
        (|x - y| + Real.sqrt |t - s|)) ∧
      (∫ ω, D ω ^ 12 ∂P) ≤
        (44 * regularizedTwelfthMomentBound T / Real.sqrt Real.pi) ^ 6 *
          (|x - y| ^ (1 / 2 : ℝ) + |t - s| ^ (1 / 4 : ℝ)) ^ 12 := by
  intro D
  have hAt (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u r z ∧
        (fun ω => regularizedTentConvolutionPart u ω r z) =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ) := by
    by_cases hp : 0 < r
    · obtain ⟨g, hg, he⟩ := hMild r hp z
      exact ⟨g, hg, he.mono fun ω hω => by simp [regularizedTentConvolutionPart, hp, hω]⟩
    · have hr₀ : r = 0 := le_antisymm (le_of_not_gt hp) hr
      subst r
      let g : PredictableL2 F := ⟨0, measurable_const, MemLp.zero⟩
      have hi : W.walshIntegral.integral g = 0 := by
        simpa using W.walshIntegral.linear 0 0 g g g (ae_of_all _ fun _ => by simp [g])
      refine ⟨g, ?_, ?_⟩
      · funext z
        have hz : ¬(0 < z.2.1 ∧ z.2.1 < 0) := fun h => lt_asymm h.1 h.2
        simp [g, regularizedConvolutionIntegrand, convolutionKernel, hz]
      · rw [hi]
        have hZero : (fun ω => regularizedTentConvolutionPart u ω 0 z) =ᵐ[P] (0 : Ω → ℝ) :=
          ae_of_all _ fun _ => by simp [regularizedTentConvolutionPart]
        exact hZero.trans (Lp.coeFn_zero ℝ 2 P).symm
  obtain ⟨g, hg, hGt⟩ := hAt t ht.1 x
  obtain ⟨h, hh, hHs⟩ := hAt s hs.1 y
  have hEq := hGt.sub hHs
  let M := regularizedTwelfthMomentBound T
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_regularizedTwelfthMomentBound T)
  let K := 44 * M / Real.sqrt Real.pi
  have hK : 0 ≤ K := by unfold K; positivity
  let a := |x - y| ^ (1 / 2 : ℝ)
  let b := |t - s| ^ (1 / 4 : ℝ)
  have ha : a ^ 2 = |x - y| := by
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one]
  have hb : b ^ 2 = Real.sqrt |t - s| := by
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hAniso : Real.sqrt (|t - s| / 2) + |x - y| ≤ (a + b) ^ 2 := by
    have hroot := Real.sqrt_le_sqrt (show |t - s| / 2 ≤ |t - s| by linarith [abs_nonneg (t - s)])
    have hcross : 0 ≤ a * b := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← hb] at hroot
    rw [← ha]
    nlinarith
  have hInput (p : SpaceTime) (hp : p.1 ∈ Ioo 0 T) :
      eLpNorm (fun ω => u ω p.1 p.2) 6 P ≤ ENNReal.ofReal M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hNorm p hp).1.aestronglyMeasurable).trans (hNorm p hp).2
  have hW := W.walshIntegral.eLpNorm_twelve_sq_sub_regularizedConvolution
    (fun g hg => (W.walshIntegral_memLp_twelve_of_mixed g hg).2) hη hs.1 ht.1 hs.2 ht.2 u x y
    ENNReal.ofReal_ne_top hInput g h hg hh
  have hW' : eLpNorm (fun ω => W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) 12 P ^ 2 ≤
      ENNReal.ofReal (K * (|x - y| + Real.sqrt |t - s|)) := by
    refine hW.trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 11), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsqrt := Real.sqrt_le_sqrt (show |t - s| / 2 ≤ |t - s| by linarith [abs_nonneg (t - s)])
    convert mul_le_mul_of_nonneg_left (add_le_add_right hsqrt |x - y|) hK using 1 <;> ring
  have hCap : 11 * (4 * (Real.sqrt (|t - s| / 2) + |x - y|) / Real.sqrt Real.pi) * M ≤
      K * (a + b) ^ 2 := by
    convert mul_le_mul_of_nonneg_left hAniso hK using 1
    ring
  have hCap' : eLpNorm (fun ω => W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) 12 P ^ 2 ≤
      ENNReal.ofReal (K * (a + b) ^ 2) := by
    refine hW.trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 11), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hCap
  have hI := integral_twelfth_le_of_eLpNorm_twelve_sq_le
    ((Lp.aestronglyMeasurable (W.walshIntegral.integral g)).sub (Lp.aestronglyMeasurable (W.walshIntegral.integral h)))
    (mul_nonneg hK (sq_nonneg _)) hCap'
  have hEq' : D =ᵐ[P] fun ω => W.walshIntegral.integral g ω - W.walshIntegral.integral h ω := hEq
  refine ⟨MemLp.ae_eq hEq'.symm hI.1, ?_, ?_⟩
  · rw [eLpNorm_congr_ae hEq']
    exact hW'
  · rw [integral_congr_ae (hEq'.mono fun _ he => congrArg (fun z : ℝ => z ^ 12) he)]
    exact hI.2.trans_eq (by change (K * (a + b) ^ 2) ^ 6 = K ^ 6 * (a + b) ^ 12; ring)

end SBM

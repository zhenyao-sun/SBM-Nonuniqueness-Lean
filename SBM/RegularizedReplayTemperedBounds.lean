import SBM.RegularizedReplayContinuousLaw

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} {Q : Measure Ξ}

/-- Squared L¹² increment norms of the convolution parts agree when
the original fields have the same positive-time observation laws. -/
theorem eLpNorm_convolutionPart_increment_eq_of_positiveObservationLaw {v : Field Ω} {u : Field Ξ}
    (hv : ∀ p : SpaceTime, Measurable (fun ω => v ω p.1 p.2))
    (hu : ∀ p : SpaceTime, Measurable (fun ω => u ω p.1 p.2))
    (hLaw : ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
      P.map (fun ω i => v ω (site i).1 (site i).2) = Q.map (fun ω i => u ω (site i).1 (site i).2))
    (z w : SpaceTime) :
    eLpNorm (fun ω => regularizedTentConvolutionPart v ω z.1 z.2 -
      regularizedTentConvolutionPart v ω w.1 w.2) 12 P =
    eLpNorm (fun ω => regularizedTentConvolutionPart u ω z.1 z.2 -
      regularizedTentConvolutionPart u ω w.1 w.2) 12 Q := by
  let site : Fin 2 → SpaceTime := fun i => if i = 0 then z else w
  let X (ω : Ω) (i : Fin 2) := regularizedTentConvolutionPart v ω (site i).1 (site i).2
  let Y (ω : Ξ) (i : Fin 2) := regularizedTentConvolutionPart u ω (site i).1 (site i).2
  let getDifference (a : Fin 2 → ℝ) := a 0 - a 1
  have hMeas : Measurable getDifference := (measurable_pi_apply 0).sub (measurable_pi_apply 1)
  have hX : Measurable X := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : 0 < (site i).1
    · simpa only [X, regularizedTentConvolutionPart, if_pos hi] using (hv (site i)).sub_const _
    · simp only [X, regularizedTentConvolutionPart, if_neg hi]
      exact measurable_const
  have hY : Measurable Y := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : 0 < (site i).1
    · simpa only [Y, regularizedTentConvolutionPart, if_pos hi] using (hu (site i)).sub_const _
    · simp only [Y, regularizedTentConvolutionPart, if_neg hi]
      exact measurable_const
  have he := convolutionPart_law_of_positiveObservationLaw hv hu hLaw site
  change P.map X = Q.map Y at he
  calc
    _ = eLpNorm (getDifference ∘ X) 12 P := rfl
    _ = eLpNorm getDifference 12 (P.map X) := (eLpNorm_map_measure hMeas.aestronglyMeasurable hX.aemeasurable).symm
    _ = eLpNorm getDifference 12 (Q.map Y) := by rw [he]
    _ = eLpNorm (getDifference ∘ Y) 12 Q := eLpNorm_map_measure hMeas.aestronglyMeasurable hY.aemeasurable
    _ = _ := rfl

variable [IsProbabilityMeasure Q] {F : StochasticBasis Ξ Q}

/-- Uniform finite-horizon bounds for the convolution part of a copy
with the actual unforced tent observation law. -/
theorem regularizedReplayConvolution_twelfthNormBounds (W : WhiteNoise F) {η : ℝ} (hη : 0 ≤ η)
    (u : Field Ξ) (v : Field Ω)
    (hv : ∀ p : SpaceTime, Measurable (fun ω => v ω p.1 p.2))
    (hu : ∀ p : SpaceTime, Measurable (fun ω => u ω p.1 p.2))
    (hLaw : ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
      P.map (fun ω i => v ω (site i).1 (site i).2) = Q.map (fun ω i => u ω (site i).1 (site i).2))
    (hMild : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂Q, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω)
    (hNorm : ∀ p : SpaceTime, MemLp (fun ω => u ω p.1 p.2) 12 Q ∧
      eLpNorm (fun ω => u ω p.1 p.2) 12 Q ≤ ENNReal.ofReal (regularizedTwelfthMomentBound p.1))
    {T : ℝ} (hT : 0 ≤ T) :
    let C := (44 * regularizedTwelfthMomentBound T / Real.sqrt Real.pi) * (1 + Real.sqrt T)
    let X (z : SpaceTime) (ω : Ω) := regularizedTentConvolutionPart v ω z.1 z.2
    0 ≤ C ∧
    (∀ z : SpaceTime, z.1 ∈ Icc 0 T → eLpNorm (X z) 12 P ^ 2 ≤ ENNReal.ofReal C) ∧
    ∀ z w : SpaceTime, z.1 ∈ Icc 0 T → w.1 ∈ Icc 0 T →
      eLpNorm (fun ω => X z ω - X w ω) 12 P ^ 2 ≤
        ENNReal.ofReal (C * (|z.2 - w.2| + Real.sqrt |z.1 - w.1|)) := by
  intro C X
  let K := 44 * regularizedTwelfthMomentBound T / Real.sqrt Real.pi
  have hM := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_regularizedTwelfthMomentBound T)
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hCW : K ≤ C := by
    change K ≤ K * (1 + Real.sqrt T)
    exact le_mul_of_one_le_right hK (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hInput (p : SpaceTime) (hp : p.1 ∈ Ioo 0 T) :
      MemLp (fun ω => u ω p.1 p.2) 12 Q ∧
        eLpNorm (fun ω => u ω p.1 p.2) 12 Q ≤ ENNReal.ofReal (regularizedTwelfthMomentBound T) :=
    ⟨(hNorm p).1, (hNorm p).2.trans (ENNReal.ofReal_le_ofReal (monotone_regularizedTwelfthMomentBound hp.2.le))⟩
  have hInc (z w : SpaceTime) (hz : z.1 ∈ Icc 0 T) (hw : w.1 ∈ Icc 0 T) :
      eLpNorm (fun ω => X z ω - X w ω) 12 P ^ 2 ≤ ENNReal.ofReal (K * (|z.2 - w.2| + Real.sqrt |z.1 - w.1|)) := by
    change eLpNorm (fun ω => regularizedTentConvolutionPart v ω z.1 z.2 -
      regularizedTentConvolutionPart v ω w.1 w.2) 12 P ^ 2 ≤ _
    rw [eLpNorm_convolutionPart_increment_eq_of_positiveObservationLaw hv hu hLaw z w]
    exact (W.regularizedTentConvolutionPart_increment_twelfth hη u hMild hInput hw hz z.2 w.2).2.1
  refine ⟨hC, ?_, fun z w hz hw => (hInc z w hz hw).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · intro z hz
    have h := hInc z (0, z.2) hz ⟨le_rfl, hT⟩
    have hc : K * Real.sqrt z.1 ≤ C := by
      change K * Real.sqrt z.1 ≤ K * (1 + Real.sqrt T)
      exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hz.2).trans (le_add_of_nonneg_left zero_le_one)) hK
    exact (by simpa only [X, regularizedTentConvolutionPart, lt_self_iff_false, if_false, sub_zero,
      sub_self, abs_zero, zero_add, abs_of_nonneg hz.1] using h :
      eLpNorm (X z) 12 P ^ 2 ≤ ENNReal.ofReal (K * Real.sqrt z.1)).trans (ENNReal.ofReal_le_ofReal hc)
  · exact mul_le_mul_of_nonneg_right hCW (by positivity)

end SBM

import SBM.PredictableVersion
import SBM.RegularizedPicardStep

open MeasureTheory
open scoped NNReal

namespace SBM

theorem regularizedCoeff_sq_le_lipschitz {η : ℝ} (hη : 0 < η) (a : ℝ) :
    regularizedCoeff η a ^ 2 ≤ (2 * Real.sqrt η)⁻¹ ^ 2 * a ^ 2 := by
  have h := abs_regularizedCoeff_sub_le hη a 0
  have hc : regularizedCoeff η 0 = 0 := by simp [regularizedCoeff]
  rw [hc, sub_zero, sub_zero, div_eq_mul_inv] at h
  have hn : 0 ≤ (2 * Real.sqrt η : ℝ)⁻¹ := by positivity
  have hs : regularizedCoeff η a ^ 2 ≤ (a * (2 * Real.sqrt η)⁻¹) ^ 2 := by
    apply sq_le_sq.mpr
    rwa [abs_mul, abs_of_nonneg hn]
  exact hs.trans_eq (by rw [mul_pow, mul_comm])

/-- A uniform second moment yields a jointly predictable version of the
regularized Walsh update and a pointwise bound on its second moment. -/
theorem WhiteNoise.exists_predictable_regularizedConvolution {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) {η : ℝ} (hη : 0 < η) (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ p : SpaceTime, Integrable (fun ω => u ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) :
    ∃ v : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → v ω t x = 0) ∧ ∀ p : ℝ≥0 × ℝ,
        (∃ g : PredictableL2 F, g.val = regularizedConvolutionIntegrand η u p.1 p.2 ∧
          (fun ω => v ω p.1 p.2) =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ)) ∧
        Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧
        (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤
          (2 * Real.sqrt η)⁻¹ ^ 2 * M * (Real.sqrt p.1 / Real.sqrt Real.pi) := by
  let c (z : Ω × SpaceTime) := regularizedCoeff η (u z.1 z.2.1 z.2.2)
  let C : ℝ := (2 * Real.sqrt η)⁻¹ ^ 2
  have hc : Measurable c := by
    unfold c regularizedCoeff
    exact (Real.continuous_sqrt.measurable.comp (((hu.mono F.predictable_le le_rfl).max
      measurable_const).add_const η)).sub_const _
  have hpoint (z : Ω × SpaceTime) : c z ^ 2 ≤ C * u z.1 z.2.1 z.2.2 ^ 2 :=
    regularizedCoeff_sq_le_lipschitz hη _
  have hci (p : SpaceTime) : Integrable (fun ω => c (ω, p) ^ 2) P :=
    ((hi p).const_mul C).mono'
      (((hc.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg (c (ω, p)))]; exact hpoint (ω, p))
  have hcb (p : SpaceTime) : (∫ ω, c (ω, p) ^ 2 ∂P) ≤ C * M := by
    calc
      _ ≤ ∫ ω, C * u ω p.1 p.2 ^ 2 ∂P :=
        integral_mono (hci p) ((hi p).const_mul C) (fun ω => hpoint (ω, p))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hb p) (sq_nonneg _)
  let g (p : ℝ≥0 × ℝ) : PredictableL2 F :=
    PredictableL2.ofRegularizedConvolution hη.le u hu hi hb p.1.coe_nonneg p.2
  obtain ⟨Y, hYm, hY₀, hY⟩ := W.exists_predictable_walshConvolution c hc
    (mul_nonneg (sq_nonneg _) hM) hci hcb g (fun _ _ => rfl)
  refine ⟨Y, hYm, hY₀, fun p => ?_⟩
  have hsq : (fun ω => Y ω p.1 p.2 ^ 2) =ᵐ[P]
      fun ω => W.walshIntegral.integral (g p) ω ^ 2 :=
    (hY p).mono fun _ h => congrArg (fun a : ℝ => a ^ 2) h
  refine ⟨⟨g p, rfl, hY p⟩, ?_, ?_⟩
  · exact (Lp.memLp (W.walshIntegral.integral (g p))).integrable_sq.congr
      hsq.symm
  · have hbound := (integral_convolutionEnergy_le p.1.coe_nonneg p.2
      (fun z => c z ^ 2) (hc.pow_const 2) (fun _ => sq_nonneg _) hci hcb).2
    calc
      _ = ∫ ω, W.walshIntegral.integral (g p) ω ^ 2 ∂P := integral_congr_ae hsq
      _ = ∫ z, (g p).val z ^ 2 ∂noiseProductMeasure P := W.integral_sq_walshIntegral (g p)
      _ ≤ _ := by simpa only [g, PredictableL2.ofRegularizedConvolution,
        regularizedConvolutionIntegrand, mul_pow] using hbound

end SBM

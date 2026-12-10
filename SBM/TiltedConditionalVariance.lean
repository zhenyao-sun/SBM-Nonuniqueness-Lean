import SBM.ConditionalGaussianVariance

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace SBM

variable {Ω : Type} {mₐ mᵦ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integral_test_mul_centered_density {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {L R : Ω → ℝ} (hL : Integrable L P) (hR : Measurable[m] R)
    (hLR : Integrable (L * R) P) (hDR : Integrable (P[L | m] * R) P)
    {H : Ω → ℂ} (hH : Measurable[m] H) (hK : ∀ ω, ‖H ω‖ ≤ 1) :
    (∫ ω, H ω * ((L ω - P[L | m] ω) * R ω : ℝ) ∂P) = 0 := by
  letI : MeasurableSpace Ω := mΩ
  let D := P[L | m]
  let U := L * R - D * R
  have hμ := condExp_mul_of_stronglyMeasurable_right hR.stronglyMeasurable hLR hL
  have hU : Integrable U P := hLR.sub hDR
  have hUcond : P[U | m] =ᵐ[P] 0 := by
    refine (condExp_sub hLR hDR m).trans ?_
    have hDRc : P[D * R | m] = D * R :=
      condExp_of_stronglyMeasurable hm
        ((stronglyMeasurable_condExp (μ := P) (f := L) (m := m)).mul hR.stronglyMeasurable) hDR
    filter_upwards [hμ] with ω hω
    rw [hDRc, Pi.sub_apply, hω, sub_self, Pi.zero_apply]
  have heq : U = (fun ω => (L ω - D ω) * R ω) := by
    ext ω
    simp only [U, Pi.sub_apply, Pi.mul_apply, sub_mul]
  simpa only [heq, D] using integral_test_mul_eq_zero_of_condExp hm hU hUcond hH hK

/-- A bounded change of law alters the tested conditional variance
by at most the L² oscillation of its density times the L² norm of
the centered Gaussian square. -/
theorem norm_test_centeredSquare_likelihood_le
    (hab : mₐ ≤ mᵦ) (hb : mᵦ ≤ mΩ) {L X : Ω → ℝ}
    (hL : Measurable L) (hL₀ : ∀ ω, 0 ≤ L ω) {M : ℝ}
    (hLb : ∀ᵐ ω ∂P, L ω ≤ M) (hXm : Measurable[mᵦ] X)
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    (hI : Indep ((borel ℝ).comap X) mₐ P)
    {H : Ω → ℂ} (hH : Measurable[mₐ] H) (hK : ∀ ω, ‖H ω‖ ≤ 1) :
    ‖∫ ω, H ω * ((X ω ^ 2 - (v : ℝ) : ℝ) : ℂ) ∂likelihoodMeasure P L‖ ≤
      Real.sqrt (∫ ω, (P[L | mᵦ] ω - P[L | mₐ] ω) ^ 2 ∂P) * (Real.sqrt 2 * v) := by
  let A := P[L | mₐ]
  let B := P[L | mᵦ]
  let R := fun ω => X ω ^ 2 - (v : ℝ)
  have ha := hab.trans hb
  have hRm : Measurable[mᵦ] R := by
    letI : MeasurableSpace Ω := mᵦ
    exact (hXm.pow_const 2).sub_const _
  have hRL : MemLp R 2 P := (memLp_sq_of_gaussian_increment hX).sub (memLp_const _)
  have hLp : MemLp L 2 P := by
    apply (memLp_const M).mono' hL.aestronglyMeasurable
    filter_upwards [hLb] with ω hω
    rw [Real.norm_of_nonneg (hL₀ ω)]
    exact hω
  have hLi := hLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hAL : MemLp A 2 P := hLp.condExp
  have hBL : MemLp B 2 P := hLp.condExp
  have hAR := hAL.integrable_mul hRL
  have hBR := hBL.integrable_mul hRL
  have hLR := hLp.integrable_mul hRL
  have hRc : P[R | mₐ] =ᵐ[P] 0 := condExp_centeredGaussianSquare ha (hXm.mono hb le_rfl) hX hI
  have hAc : P[A * R | mₐ] =ᵐ[P] 0 := by
    have hAm : StronglyMeasurable[mₐ] A := stronglyMeasurable_condExp
    refine (condExp_mul_of_stronglyMeasurable_left hAm hAR
      (hRL.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))).trans ?_
    exact hRc.mono fun ω hω => by rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
  have hzeroA := integral_test_mul_eq_zero_of_condExp ha hAR hAc hH hK
  have hzeroB := integral_test_mul_centered_density hb hLi hRm hLR hBR (hH.mono hab le_rfl) hK
  have hH' := hH.mono ha le_rfl
  have htest {U : Ω → ℝ} (hU : Integrable U P) :
      Integrable (fun ω => H ω * (U ω : ℂ)) P := by
    apply (hU.norm.const_mul 1).mono'
      (hH'.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hU.1))
    exact ae_of_all _ fun ω => by
      rw [Pi.mul_apply, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hK ω) (norm_nonneg _)
  let U := (L - B) * R
  let V := (B - A) * R
  have hUi := htest ((hLp.sub hBL).integrable_mul hRL)
  have hVi := htest ((hBL.sub hAL).integrable_mul hRL)
  have hdecomp : (fun ω => (L ω : ℂ) * (H ω * (R ω : ℂ))) =
      ((fun ω => H ω * (U ω : ℂ)) + (fun ω => H ω * (V ω : ℂ))) +
        (fun ω => H ω * ((A * R) ω : ℂ)) := by
    ext ω
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, U, V, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  change ‖∫ ω, H ω * (R ω : ℂ) ∂likelihoodMeasure P L‖ ≤ _
  rw [integral_likelihoodMeasure_complex hL hL₀, hdecomp, integral_add' (hUi.add hVi) (htest hAR),
    integral_add' hUi hVi, show (∫ ω, H ω * (U ω : ℂ) ∂P) = 0 from hzeroB,
    hzeroA, zero_add, add_zero]
  have hnorm : ‖∫ ω, H ω * (V ω : ℂ) ∂P‖ ≤ ∫ ω, |B ω - A ω| * |R ω| ∂P := by
    apply (norm_integral_le_integral_norm _).trans
    have hi := ((hBL.sub hAL).norm.integrable_mul hRL.norm)
    refine integral_mono hVi.norm hi fun ω => ?_
    simp only [V, Pi.mul_apply, Pi.sub_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right (hK ω) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hp (μ := P)
    (f := fun ω => |B ω - A ω|) (g := fun ω => |R ω|)
    (ae_of_all _ (fun _ => abs_nonneg _)) (ae_of_all _ (fun _ => abs_nonneg _))
    (by simpa [Real.norm_eq_abs] using (hBL.sub hAL).norm)
    (by simpa [Real.norm_eq_abs] using hRL.norm)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] at hCS
  refine hnorm.trans (hCS.trans_eq ?_)
  rw [show (∫ ω, R ω ^ 2 ∂P) = 2 * (v : ℝ) ^ 2 from integral_centeredGaussianSquare_sq hX,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (show 0 ≤ (v : ℝ) from v.property)]

end SBM

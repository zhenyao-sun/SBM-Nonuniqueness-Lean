import SBM.SourceSignChoice
import SBM.SourceBumpLikelihood

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

open SelectionSignedSourceMass

/-- Both stopped source signs use the same unperturbed coordinate and
stopping time. Their densities give the exact fair-sign mixture and
the original law of the past at the source start. -/
theorem WhiteNoise.exists_stoppedSource_signLaw_at_end
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) {s T a : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T)
    (hτs : ∀ ω, s ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) (hY₀ : Y s =ᵐ[P] 0)
    (hbound : ∀ᵐ ω ∂P, |a * Y (τ ω) ω| ≤ 1 / 2) :
    ∃ plus minus : Ω → ℝ,
      Measurable[F.filtration T] plus ∧ Measurable[F.filtration T] minus ∧
      Integrable plus P ∧ Integrable minus P ∧
      (∀ ω, 0 ≤ plus ω) ∧ (∀ ω, 0 ≤ minus ω) ∧
      (∫ ω, plus ω ∂P) = 1 ∧ (∫ ω, minus ω ∂P) = 1 ∧
      (plus =ᵐ[P] fun ω => 1 + a * Y (τ ω) ω) ∧
      (minus =ᵐ[P] fun ω => 1 - a * Y (τ ω) ω) ∧
      (∀ t ≤ T, P[plus | F.filtration t] =ᵐ[P] fun ω => 1 + a * Y (min t (τ ω)) ω) ∧
      (∀ t ≤ T, P[minus | F.filtration t] =ᵐ[P] fun ω => 1 - a * Y (min t (τ ω)) ω) ∧
      (sourceSignChoice P plus minus).map Prod.snd = P ∧
      ∀ (e : Bool) (A : Set Ω), MeasurableSet[F.filtration s] A →
        sourceSignChoice P plus minus ({e} ×ˢ A) = (1 / 2 : ℝ≥0∞) * P A := by
  have hp₀ : ∀ᵐ ω ∂P, 0 ≤ 1 + a * Y (τ ω) ω := by
    filter_upwards [hbound] with ω hω
    linarith [(abs_le.mp hω).1]
  have hm₀ : ∀ᵐ ω ∂P, 0 ≤ 1 + (-a) * Y (τ ω) ω := by
    filter_upwards [hbound] with ω hω
    rw [neg_mul]
    linarith [(abs_le.mp hω).2]
  obtain ⟨plus, hpm, hpi, hp, hp₁, hpLaw, hpC⟩ :=
    W.exists_stopped_affine_likelihood_at_end g Y hYc hYe hτ hs hsT hτs hτT hY₀ a hp₀
  obtain ⟨minus, hmm, hmi, hm, hm₁, hmLaw, hmC⟩ :=
    W.exists_stopped_affine_likelihood_at_end g Y hYc hYe hτ hs hsT hτs hτT hY₀ (-a) hm₀
  simp only [neg_mul, ← sub_eq_add_neg] at hmLaw hmC
  have hpc : (1 : Ω → ℝ) =ᵐ[P] P[plus | F.filtration s] := by
    refine Filter.EventuallyEq.trans ?_ (hpC s hsT).symm
    filter_upwards [hY₀] with ω hω
    change 1 = 1 + a * Y (min s (τ ω)) ω
    rw [min_eq_left (hτs ω), show Y s ω = 0 from hω, mul_zero, add_zero]
  have hmc : (1 : Ω → ℝ) =ᵐ[P] P[minus | F.filtration s] := by
    refine Filter.EventuallyEq.trans ?_ (hmC s hsT).symm
    filter_upwards [hY₀] with ω hω
    change 1 = 1 - a * Y (min s (τ ω)) ω
    rw [min_eq_left (hτs ω), show Y s ω = 0 from hω, mul_zero, sub_zero]
  have hpm' : Measurable plus := hpm.mono (F.filtration.le T) le_rfl
  have hmm' : Measurable minus := hmm.mono (F.filtration.le T) le_rfl
  exact ⟨plus, minus, hpm, hmm, hpi, hmi, hp, hm, hp₁, hm₁, hpLaw, hmLaw, hpC, hmC,
    sourceSignChoice_map_sample hpm' (ae_of_all _ hp) (ae_of_all _ hm) hpLaw hmLaw,
    fun e _ hA => sourceSignChoice_apply_sign_past F.filtration s hpm' hmm' hpi hmi
      hp hm hp₁ hm₁ hpc hmc e hA⟩

theorem WhiteNoise.exists_stoppedSource_signLaw
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) {s T a : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T)
    (hτs : ∀ ω, s ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) (hY₀ : Y s =ᵐ[P] 0)
    (hbound : ∀ᵐ ω ∂P, |a * Y (τ ω) ω| ≤ 1 / 2) :
    ∃ plus minus : Ω → ℝ,
      Measurable plus ∧ Measurable minus ∧
      Integrable plus P ∧ Integrable minus P ∧
      (∀ ω, 0 ≤ plus ω) ∧ (∀ ω, 0 ≤ minus ω) ∧
      (∫ ω, plus ω ∂P) = 1 ∧ (∫ ω, minus ω ∂P) = 1 ∧
      (plus =ᵐ[P] fun ω => 1 + a * Y (τ ω) ω) ∧
      (minus =ᵐ[P] fun ω => 1 - a * Y (τ ω) ω) ∧
      (∀ t ≤ T, P[plus | F.filtration t] =ᵐ[P] fun ω => 1 + a * Y (min t (τ ω)) ω) ∧
      (∀ t ≤ T, P[minus | F.filtration t] =ᵐ[P] fun ω => 1 - a * Y (min t (τ ω)) ω) ∧
      (sourceSignChoice P plus minus).map Prod.snd = P ∧
      ∀ (e : Bool) (A : Set Ω), MeasurableSet[F.filtration s] A →
        sourceSignChoice P plus minus ({e} ×ˢ A) = (1 / 2 : ℝ≥0∞) * P A := by
  obtain ⟨plus, minus, hpm, hmm, rest⟩ :=
    W.exists_stoppedSource_signLaw_at_end g Y hYc hYe hτ hs hsT hτs hτT hY₀ hbound
  exact ⟨plus, minus, hpm.mono (F.filtration.le T) le_rfl, hmm.mono (F.filtration.le T) le_rfl, rest⟩

end SBM

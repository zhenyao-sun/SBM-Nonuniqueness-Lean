import SBM.WalshTestedHeat

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A jointly measurable representative of the stochastic convolution
has the tested Walsh integral as its spatial pairing almost surely. -/
theorem WhiteNoise.testedField_ae_eq_walshTestedHeat (W : WhiteNoise F)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hI : Integrable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (g : ℝ → PredictableL2 F) (hg : ∀ x z, (g x).val z = convolutionKernel t x z.2 * c z)
    {S : Ω → ℝ → ℝ} (hS : Measurable (Function.uncurry S))
    (he : ∀ x, (W.walshIntegral.integral (g x) : Ω → ℝ) =ᵐ[P] fun ω => S ω x) :
    (W.walshIntegral.integral (PredictableL2.ofTestedHeat φ hφ.measurable hI hB t c hc hi hb) : Ω → ℝ) =ᵐ[P]
      fun ω => ∫ x, φ x * S ω x := by
  have hc' := hc.mono F.predictable_le le_rfl
  rw [W.integral_testedHeat hφ hI hB ht c hc hi hb g hg]
  let U (x : ℝ) := φ x • W.walshIntegral.integral (g x)
  let r (z : ℝ × Ω) := φ z.1 * S z.2 z.1
  have hU : Integrable U := W.integrable_weight_smul_walshConvolution c hc' hi hb ht hφ hI g hg
  have hr : Measurable r := (hφ.measurable.comp measurable_fst).mul (hS.comp measurable_swap)
  have hRep (x : ℝ) : (U x : Ω → ℝ) =ᵐ[P] fun ω => r (x, ω) := by
    filter_upwards [Lp.coeFn_smul (φ x) (W.walshIntegral.integral (g x)), he x] with ω hω heω
    change (φ x • W.walshIntegral.integral (g x) : Lp ℝ 2 P) ω = φ x * S ω x
    simpa only [Pi.smul_apply, smul_eq_mul, heω] using hω
  exact coeFn_lpTwo_integral_of_representatives U hU r hr.aestronglyMeasurable (ae_of_all _ hRep)

/-- Integrating tested stochastic-convolution observations in time
agrees almost surely with integrating their jointly measurable field
representative. -/
theorem WhiteNoise.integral_testedField_ae_eq_integral_walshTestedHeat (W : WhiteNoise F)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hI : Integrable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (g : ℝ≥0 × ℝ → PredictableL2 F) (hg : ∀ p z, (g p).val z = convolutionKernel p.1 p.2 z.2 * c z)
    {S : Field Ω} (hS : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2))
    (he : ∀ s ∈ Ioc 0 t, ∀ x, (W.walshIntegral.integral (g (s.toNNReal, x)) : Ω → ℝ) =ᵐ[P] fun ω => S ω s x) :
    ((∫ s in 0..t, W.walshIntegral.integral
        (PredictableL2.ofTestedHeat φ hφ.measurable hI hB s c hc hi hb) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∫ s in 0..t, ∫ x, φ x * S ω s x := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let U (s : ℝ) := W.walshIntegral.integral (PredictableL2.ofTestedHeat φ hφ.measurable hI hB s c hc hi hb)
  let Sφ (a : ℝ × Ω) := ∫ x, φ x * S a.2 a.1 x
  have hU₀ := W.continuous_walshTestedHeat hφ hI hB c hc hM hi hb g hg
  have hU : ContinuousOn U (Icc 0 t) := by
    refine (hU₀.comp continuous_real_toNNReal).continuousOn.congr ?_
    intro s hs
    simp only [U, Real.coe_toNNReal _ hs.1, Function.comp_apply]
  have hUI : Integrable U μ := (hU.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hφS : Measurable (fun z : (ℝ × Ω) × ℝ => φ z.2 * S z.1.2 z.1.1 z.2) :=
    (hφ.measurable.comp measurable_snd).mul (hS.comp (measurable_fst.snd.prodMk
      (measurable_fst.fst.prodMk measurable_snd)))
  have hSφ : Measurable Sφ := hφS.stronglyMeasurable.integral_prod_right'.measurable
  have hRep : ∀ᵐ s ∂μ, (U s : Ω → ℝ) =ᵐ[P] fun ω => Sφ (s, ω) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs
    have hs₀ : 0 < s := hs.1
    have hgs (x : ℝ) (z : Ω × SpaceTime) : (g (s.toNNReal, x)).val z = convolutionKernel s x z.2 * c z := by
      simpa only [Real.coe_toNNReal _ hs₀.le] using hg (s.toNNReal, x) z
    have hSs : Measurable (Function.uncurry (fun ω x => S ω s x)) :=
      hS.comp (measurable_fst.prodMk ((measurable_const (a := s)).prodMk measurable_snd))
    exact W.testedField_ae_eq_walshTestedHeat hφ hI hB hs₀.le c hc hi hb
      (fun x => g (s.toNNReal, x)) hgs hSs (he s hs)
  have h := coeFn_lpTwo_integral_of_representatives U hUI Sφ hSφ.aestronglyMeasurable hRep
  simpa only [intervalIntegral.integral_of_le ht, μ, U, Sφ] using h

set_option maxHeartbeats 1000000 in
/-- A tested stochastic convolution satisfies the weak heat equation
against a fixed smooth spatial test, almost surely at its terminal time. -/
theorem WhiteNoise.testedField_weak_heat (W : WhiteNoise F)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 < t)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (g : ℝ≥0 × ℝ → PredictableL2 F) (hg : ∀ p z, (g p).val z = convolutionKernel p.1 p.2 z.2 * c z)
    {S : Field Ω} (hS : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2))
    (he : ∀ s ∈ Ioc 0 t, ∀ x, (W.walshIntegral.integral (g (s.toNNReal, x)) : Ω → ℝ) =ᵐ[P] fun ω => S ω s x) :
    let N := PredictableL2.ofDirectSpatialTest φ hφ.continuous.measurable hφ₂ t c hc hi hb
    ∀ᵐ ω ∂P, (∫ x, φ x * S ω t x) = W.walshIntegral.integral N ω +
      (1 / 2) * ∫ s in 0..t, ∫ x, deriv (deriv φ) x * S ω s x := by
  intro N
  have hΔc : Continuous (deriv (deriv φ)) := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2
  let T := PredictableL2.ofTestedHeat φ hφ.continuous.measurable hφ₁ hB t c hc hi hb
  let J : Lp ℝ 2 P := ∫ s in 0..t, W.walshIntegral.integral
    (PredictableL2.ofTestedHeat (deriv (deriv φ)) hΔc.measurable hΔ hE s c hc hi hb)
  have hT : W.walshIntegral.integral T = W.walshIntegral.integral N + (1 / 2 : ℝ) • J :=
    W.walshTestedHeat_eq_direct_add_generator hφ hφ₁ hφ₂ hΔ hB hD hE ht.le c hc hM hi hb g hg
  have hSt : Measurable (Function.uncurry (fun ω x => S ω t x)) :=
    hS.comp (measurable_fst.prodMk ((measurable_const (a := t)).prodMk measurable_snd))
  have hgs (x : ℝ) (z : Ω × SpaceTime) : (g (t.toNNReal, x)).val z = convolutionKernel t x z.2 * c z := by
    simpa only [Real.coe_toNNReal _ ht.le] using hg (t.toNNReal, x) z
  have hST := W.testedField_ae_eq_walshTestedHeat hφ.continuous hφ₁ hB ht.le c hc hi hb
    (fun x => g (t.toNNReal, x)) hgs hSt (he t ⟨ht, le_rfl⟩)
  have hJ := W.integral_testedField_ae_eq_integral_walshTestedHeat hΔc hΔ hE ht.le c hc hM hi hb g hg hS he
  filter_upwards [hST, hJ, Lp.coeFn_add (W.walshIntegral.integral N) ((1 / 2 : ℝ) • J),
    Lp.coeFn_smul (1 / 2 : ℝ) J] with ω hω hJω hAdd hSmul
  have hω' : W.walshIntegral.integral T ω = ∫ x, φ x * S ω t x := hω
  rw [← hω', hT]
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSmul, show J ω = _ from hJω] using hAdd

end SBM

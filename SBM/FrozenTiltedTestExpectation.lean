import SBM.FrozenGapTestCompensation

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1200000 in
/-- The mean of a future Walsh test under terminal size bias is the
expected cross energy with the gap, on each event in the freeze past.
There is no lower cutoff for this expectation identity. -/
theorem WhiteNoise.frozen_tilted_test_setIntegral (W : WhiteNoise F)
    {a t T : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    (g k : PredictableL2 F) {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d)
    {B : ℝ} (hdB : ∀ ω, ‖d ω‖ ≤ B)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ ω, 0 ≤ D T ω) (hD₂ : MemLp (D T) 2 P)
    (hDnoise : ∀ r ∈ Icc a T, D r =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k r ω)
    (hga : (g.restrictTime a).val =ᵐ[noiseProductMeasure P] 0)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) :
    (∫ ω in E, W.walshProcess g t ω ∂likelihoodMeasure P (D T)) =
      ∫ ω in E, d ω * k.crossEnergy g t ω ∂P := by
  let ℱ : Filtration (Icc a T) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
    fun r => F.filtration.le r⟩
  let r₀ : Icc a T := ⟨a, le_rfl, hat.trans htT⟩
  let r₁ : Icc a T := ⟨t, hat, htT⟩
  let X := W.walshProcess g
  let C (r : ℝ) (ω : Ω) := d ω * k.crossEnergy g r ω
  have hW := W.frozenGap_test_product_compensated (T := T) ha g k hd hdB
    (fun r _ => hD.adapted r) hDnoise
  have hW₀ : X a =ᵐ[P] 0 := by
    have hZ : W.walshIntegral.integral (g.restrictTime a) = 0 := by
      simpa only [zero_smul, add_zero] using
        W.walshIntegral.linear 0 0 g g (g.restrictTime a) (hga.trans (ae_of_all _ fun _ => by simp))
    exact (W.walshProcess_ae_eq g a).trans (hZ ▸ Lp.coeFn_zero ℝ 2 P)
  have hC₀ : C a =ᵐ[P] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hga] with ω hw
    have he : (∫ z, (k.restrictTime a).val (ω, z) * (g.restrictTime a).val (ω, z) ∂intensity) = 0 := by
      rw [integral_congr_ae (hw.mono fun z hz => by rw [hz, Pi.zero_apply, mul_zero]), integral_zero]
    change d ω * (∫ z, (k.restrictTime a).val (ω, z) * (g.restrictTime a).val (ω, z) ∂intensity) = _
    rw [he, mul_zero, Pi.zero_apply]
  have hInt := hW.setIntegral_eq (i := r₀) (j := r₁) hat (s := E) hE
  have hInitial : (∫ ω in E, D a ω * X a ω - C a ω ∂P) = 0 := by
    have he : (fun ω => D a ω * X a ω - C a ω) =ᵐ[P.restrict E] 0 := by
      filter_upwards [ae_restrict_of_ae hW₀, ae_restrict_of_ae hC₀] with ω h₁ h₂
      simp only [h₁, h₂, Pi.zero_apply, mul_zero, sub_zero]
    simp only [integral_congr_ae he, Pi.zero_apply, integral_zero]
  change (∫ ω in E, D a ω * X a ω - C a ω ∂P) =
    (∫ ω in E, D t ω * X t ω - C t ω ∂P) at hInt
  have hCX : Integrable (C t) P := by
    have hm : Measurable d := (hd.mono (F.filtration.le a)).measurable
    exact (k.integrable_crossEnergy g t).bdd_mul hm.aestronglyMeasurable ⟨B, hdB⟩
  have hDtX : Integrable (fun ω => D t ω * X t ω) P :=
    (hW.integrable r₁).add hCX |>.congr (ae_of_all _ fun ω => by
      change (D t ω * X t ω - C t ω) + C t ω = _
      exact sub_add_cancel _ _)
  have hE' : MeasurableSet[F.filtration t] E := F.filtration.mono hat _ hE
  have hSet := setIntegral_likelihoodMeasure F.filtration t ((hD.adapted T).mono (F.filtration.le T)).measurable
    (hD.integrable T) hD₀ ((W.walshProcess_martingale g).adapted t)
    (hD₂.integrable_mul (W.memLp_walshProcess g t)) (hD.condExp_ae_eq htT).symm hE'
  rw [hInitial, integral_sub hDtX.integrableOn hCX.integrableOn] at hInt
  exact hSet.trans (sub_eq_zero.mp hInt.symm)

end SBM

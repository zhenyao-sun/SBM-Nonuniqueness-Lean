import SBM.WhiteNoiseSpatialWeight
import SBM.WalshCrossRate

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A deterministic spatial envelope bounds the Walsh increment's
variance by its spatial energy times the elapsed time. -/
theorem WhiteNoise.integral_sq_walsh_increment_le_spatialEnvelope
    (W : WhiteNoise F) (k : PredictableL2 F) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {b : ℝ → ℝ} (hL : MemLp b 2 volume)
    (hb : ∀ ω, ∀ r ∈ Ioc s t, ∀ y, |k.val (ω, r, y)| ≤ |b y|) :
    (∫ ω, (W.walshProcess k t ω - W.walshProcess k s ω) ^ 2 ∂P) ≤
      (t - s) * ∫ y, b y ^ 2 := by
  rw [← setIntegral_univ,
    W.setIntegral_sq_walsh_increment k univ hs hst MeasurableSet.univ]
  let S := futureEvent (univ : Set Ω) s ∩ timeCut Ω t
  have hS : MeasurableSet S := by
    exact (MeasurableSet.univ.prod (measurableSet_Ioi.prod MeasurableSet.univ)).inter
      (MeasurableSet.univ.prod (measurableSet_Ioc.prod MeasurableSet.univ))
  rw [← integral_indicator hS]
  let g := fun z : Ω × SpaceTime => spatialWeightIntegrand b s t z.2 ^ 2
  have hg : Integrable g (noiseProductMeasure P) := (integrable_sq_spatialWeightIntegrand hL s t).comp_snd P
  have hi : Integrable (fun z => k.val z ^ 2) (noiseProductMeasure P) := k.squareIntegrable.integrable_sq
  calc
    _ ≤ ∫ z, g z ∂noiseProductMeasure P := by
      apply integral_mono (hi.indicator hS) hg
      rintro ⟨ω, r, y⟩
      by_cases hz : (ω, r, y) ∈ S
      · have hr : r ∈ Ioc s t := ⟨hz.1.2.1, hz.2.2.1.2⟩
        simp only [indicator_of_mem hz, g, spatialWeightIntegrand, indicator_of_mem hr]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb ω r hr y) 2
      · rw [indicator_of_notMem hz]
        exact sq_nonneg _
    _ = _ := by
      change (∫ z, g z ∂P.prod intensity) = _
      rw [integral_prod _ hg]
      change (∫ _ : Ω, (∫ p, spatialWeightIntegrand b s t p ^ 2 ∂intensity) ∂P) = _
      rw [integral_const, measureReal_univ_eq_one, one_smul, integral_sq_spatialWeightIntegrand hs hst]

set_option maxHeartbeats 700000 in
/-- The cross-energy increment is the time integral of its
spatial cross-rate on the elapsed interval. -/
theorem PredictableL2.crossEnergy_sub_ae_eq_intervalIntegral (k g : PredictableL2 F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (k.crossEnergy g t - k.crossEnergy g s) =ᵐ[P]
      fun ω => ∫ r in s..t, k.crossRate g ω r := by
  let f := k.crossRate g
  have hI : Integrable (uncurry f) (P.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
    k.integrable_crossRate g le_rfl
  have h₁ := k.crossEnergy_ae_eq_integral_crossRate g hs
  have h₂ := k.crossEnergy_ae_eq_integral_crossRate g (hs.trans hst)
  filter_upwards [hI.prod_right_ae, h₁, h₂] with ω hω hsω htω
  change IntegrableOn (f ω) (Ioc 0 t) volume at hω
  have ht' : IntervalIntegrable (f ω) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).2 hω
  have hs' : IntervalIntegrable (f ω) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hω.mono_set (Ioc_subset_Ioc_right hst))
  change k.crossEnergy g t ω - k.crossEnergy g s ω = ∫ r in s..t, f ω r
  rw [hsω, htω, intervalIntegral.integral_interval_sub_left ht' hs']

/-- A spatial product envelope yields a uniform time-Lipschitz
bound for the cross-energy drift. -/
theorem PredictableL2.abs_crossEnergy_sub_le_spatialEnvelope (k g : PredictableL2 F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {b : ℝ → ℝ}
    (hb : Integrable b volume)
    (hdom : ∀ ω, ∀ r ∈ Ioc s t, ∀ y, |k.val (ω, r, y) * g.val (ω, r, y)| ≤ b y) :
    ∀ᵐ ω ∂P, |k.crossEnergy g t ω - k.crossEnergy g s ω| ≤
      (∫ y, b y) * (t - s) := by
  filter_upwards [k.crossEnergy_sub_ae_eq_intervalIntegral g hs hst] with ω hω
  rw [← Pi.sub_apply, hω]
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hst)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [uIoc_of_le hst] at hr
  exact norm_integral_le_of_norm_le hb (ae_of_all _ fun y => hdom ω r hr y)

end SBM

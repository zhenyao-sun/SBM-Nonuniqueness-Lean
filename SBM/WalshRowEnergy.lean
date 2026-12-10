import SBM.WalshSpatialEnvelope

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A spatial envelope on a bounded time interval supplies uniform
square integrability of the predictable drift's sample sections. -/
theorem PredictableL2.rowEnergy_le_of_spatialEnvelope (k : PredictableL2 F)
    {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ z, z.2.1 ∉ Ioc 0 T → k.val z = 0)
    {b : ℝ → ℝ} (hbm : Measurable b) (hL : MemLp b 2 volume)
    (hb : ∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y, |k.val (ω, r, y)| ≤ |b y|) :
    ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ T * ∫ y, b y ^ 2 := by
  let g := spatialWeightIntegrand b 0 T
  have hg := (measurable_spatialWeightIntegrand hbm 0 T).comp
    (measurable_snd : Measurable (Prod.snd : Ω × SpaceTime → SpaceTime))
  have hk := k.predictable.mono F.predictable_le le_rfl
  have hm : MeasurableSet {z : Ω × SpaceTime | |k.val z| ≤ |g z.2|} :=
    measurableSet_le hk.abs hg.abs
  have hprod : ∀ᵐ z ∂P.prod intensity, |k.val z| ≤ |g z.2| := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    refine ae_of_all _ fun p => ?_
    by_cases hp : p.1 ∈ Ioc 0 T
    · exact (hb p.1 hp).mono fun ω hω => by
        simpa only [g, spatialWeightIntegrand, indicator_of_mem hp] using hω p.2
    · exact ae_of_all _ fun ω => by rw [hzero (ω, p) hp, abs_zero]; exact abs_nonneg _
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with ω hω
  rw [← sub_zero T, ← integral_sq_spatialWeightIntegrand (s := 0) (t := T) (w := b) le_rfl hT]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_sq_spatialWeightIntegrand hL 0 T)
  exact hω.mono fun _ h => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

end SBM

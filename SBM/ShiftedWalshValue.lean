import SBM.WalshSpatialEnvelope
import SBM.WhiteNoiseWeightedProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The Walsh value with the predictable spatial drift subtracted. -/
noncomputable def WhiteNoise.shiftedWalshValue (W : WhiteNoise F) (k g : PredictableL2 F) : Ω → ℝ :=
  fun ω => W.walshIntegral.integral g ω - ∫ z, k.val (ω, z) * g.val (ω, z) ∂intensity

/-- The shifted value respects the same almost-sure linearity of the
integrand as the original Walsh integral. -/
theorem WhiteNoise.shiftedWalshValue_linear (W : WhiteNoise F) (k : PredictableL2 F)
    (a b : ℝ) (g h j : PredictableL2 F)
    (hval : j.val =ᵐ[noiseProductMeasure P] fun z => a * g.val z + b * h.val z) :
    W.shiftedWalshValue k j =ᵐ[P] fun ω =>
      a * W.shiftedWalshValue k g ω + b * W.shiftedWalshValue k h ω := by
  have hI := W.walshIntegral.linear a b g h j hval
  have hg := (k.squareIntegrable.integrable_mul g.squareIntegrable).prod_right_ae
  have hh := (k.squareIntegrable.integrable_mul h.squareIntegrable).prod_right_ae
  have hx : ∀ᵐ ω ∂P, (fun z => j.val (ω, z)) =ᵐ[intensity] fun z =>
      a * g.val (ω, z) + b * h.val (ω, z) :=
    Measure.ae_ae_of_ae_prod hval
  have hI' : (W.walshIntegral.integral j : Ω → ℝ) =ᵐ[P] fun ω =>
      a * W.walshIntegral.integral g ω + b * W.walshIntegral.integral h ω := by
    rw [hI]
    filter_upwards [Lp.coeFn_add (a • W.walshIntegral.integral g) (b • W.walshIntegral.integral h),
      Lp.coeFn_smul a (W.walshIntegral.integral g), Lp.coeFn_smul b (W.walshIntegral.integral h)] with
      ω h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  filter_upwards [hI', hg, hh, hx] with ω hω hgi hhi he
  have hkg : Integrable (fun z => k.val (ω, z) * g.val (ω, z)) intensity := hgi
  have hkh : Integrable (fun z => k.val (ω, z) * h.val (ω, z)) intensity := hhi
  have he' : (fun z => k.val (ω, z) * j.val (ω, z)) =ᵐ[intensity]
      fun z => a * (k.val (ω, z) * g.val (ω, z)) + b * (k.val (ω, z) * h.val (ω, z)) := by
    filter_upwards [he] with z hz
    rw [hz]
    ring
  simp only [shiftedWalshValue, hω, integral_congr_ae he',
    integral_add (hkg.const_mul a) (hkh.const_mul b), integral_const_mul]
  ring

/-- Spatially weighted shifted increments are the shifted integrals
over the elapsed time interval. -/
theorem WhiteNoise.shiftedWalshValue_spatialWeight_ae_eq (W : WhiteNoise F) (k : PredictableL2 F)
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {w : ℝ → ℝ} (hw : Measurable w) (hW : MemLp w 2 volume) :
    let g : PredictableL2 F := PredictableL2.ofSpatialWeight le_rfl (hs.trans (hst.trans ht)) hw hW
    let j : PredictableL2 F := PredictableL2.ofSpatialWeight hs hst hw hW
    W.shiftedWalshValue k j =ᵐ[P] fun ω =>
      (W.walshProcess g t ω - k.crossEnergy g t ω) -
        (W.walshProcess g s ω - k.crossEnergy g s ω) := by
  intro g j
  have he := W.walshProcess_spatialWeight_increment le_rfl hs hst ht hw hW
  have hcross : (fun ω => ∫ z, k.val (ω, z) * j.val (ω, z) ∂intensity) =ᵐ[P]
      (k.crossEnergy g t - k.crossEnergy g s) := by
    have hi (u : ℝ) : ∀ᵐ ω ∂P, Integrable
        (fun z => (k.restrictTime u).val (ω, z) * (g.restrictTime u).val (ω, z)) intensity :=
      ((k.restrictTime u).squareIntegrable.integrable_mul
      (g.restrictTime u).squareIntegrable).prod_right_ae
    filter_upwards [hi t, hi s] with ω htω hsω
    change _ = (∫ z, (k.restrictTime t).val (ω, z) * (g.restrictTime t).val (ω, z) ∂intensity) -
      (∫ z, (k.restrictTime s).val (ω, z) * (g.restrictTime s).val (ω, z) ∂intensity)
    rw [← integral_sub htω hsω]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    change k.val (ω, z) * spatialWeightIntegrand w s t z =
      (timeCut Ω t).indicator k.val (ω, z) *
        (timeCut Ω t).indicator (fun p => spatialWeightIntegrand w 0 T p.2) (ω, z) -
      (timeCut Ω s).indicator k.val (ω, z) *
        (timeCut Ω s).indicator (fun p => spatialWeightIntegrand w 0 T p.2) (ω, z)
    have h₂ (r : ℝ) : (ω, z) ∈ timeCut Ω r ↔ 0 < z.1 ∧ z.1 ≤ r := by simp [timeCut]
    by_cases hp : 0 < z.1
    · by_cases hq : z.1 ≤ s
      · have ht' := hq.trans hst
        have hT' := ht'.trans ht
        simp [h₂, spatialWeightIntegrand, Set.indicator, hp, hq, ht', hT', not_lt_of_ge hq]
      · have hs' := lt_of_not_ge hq
        by_cases ht' : z.1 ≤ t
        · simp [h₂, spatialWeightIntegrand, Set.indicator, hp, hq, hs', ht', ht'.trans ht]
        · simp [h₂, spatialWeightIntegrand, Set.indicator, hp, hq, ht']
    · have hp' : ¬ s < z.1 := fun h => hp (hs.trans_lt h)
      simp [h₂, spatialWeightIntegrand, Set.indicator, hp, hp']
  filter_upwards [he, hcross] with ω hω hco
  simp only [Pi.sub_apply] at hω hco
  rw [shiftedWalshValue, ← hω, hco]
  ring

end SBM

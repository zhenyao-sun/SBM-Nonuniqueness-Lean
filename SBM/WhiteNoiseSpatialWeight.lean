import SBM.PredictableConvolution
import SBM.WalshApproximation

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The deterministic spatial test weight on one positive-time interval. -/
noncomputable def spatialWeightIntegrand (w : ℝ → ℝ) (s t : ℝ) (p : SpaceTime) : ℝ :=
  (Ioc s t).indicator (fun _ => w p.2) p.1

theorem measurable_spatialWeightIntegrand {w : ℝ → ℝ} (hw : Measurable w) (s t : ℝ) :
    Measurable (spatialWeightIntegrand w s t) := by
  classical
  exact Measurable.ite (measurable_fst measurableSet_Ioc) (hw.comp measurable_snd) measurable_const

omit [IsProbabilityMeasure P] in
private theorem StochasticBasis.predictable_interval_spatial (F : StochasticBasis Ω P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet[F.predictable] (univ ×ˢ (Ioc s t ×ˢ A)) := by
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  have heq : (univ : Set Ω) ×ˢ (Ioc s t ×ˢ A) =
        (univ ×ˢ (Ioc 0 t ×ˢ A)) \ (univ ×ˢ (Ioc 0 s ×ˢ (univ : Set ℝ))) := by
    ext z
    simp only [mem_prod, mem_univ, true_and, and_true, mem_Ioc, mem_diff]
    exact ⟨fun ⟨h, h'⟩ => ⟨⟨⟨hs.trans_lt h.1, h.2⟩, h'⟩,
      fun hh => (not_le_of_gt h.1) hh.2⟩,
      fun ⟨⟨⟨hp, ht⟩, hA⟩, hn⟩ => ⟨⟨lt_of_not_ge fun h => hn ⟨hp, h⟩, ht⟩, hA⟩⟩
  rw [heq]
  exact (F.predictable_timeCut_spatial (hs.trans hst) hA).diff
    (F.predictable_timeCut_spatial hs MeasurableSet.univ)

omit [IsProbabilityMeasure P] in
private theorem StochasticBasis.predictable_spatialWeightIntegrand (F : StochasticBasis Ω P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => spatialWeightIntegrand w s t z.2) := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  intro B hB
  let S : Set (Ω × SpaceTime) := univ ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))
  have hS : MeasurableSet S := F.predictable_interval_spatial hs hst MeasurableSet.univ
  have heq : (fun z : Ω × SpaceTime => spatialWeightIntegrand w s t z.2) ⁻¹' B =
      (univ ×ˢ (Ioc s t ×ˢ (w ⁻¹' B))) ∪ (if (0 : ℝ) ∈ B then Sᶜ else ∅) := by
    ext z
    by_cases hz : s < z.2.1 ∧ z.2.1 ≤ t <;> by_cases hzero : (0 : ℝ) ∈ B <;>
      simp [spatialWeightIntegrand, Set.indicator, S, mem_Ioc, hz, hzero]
  rw [heq]
  apply (F.predictable_interval_spatial hs hst (hw hB)).union
  split
  · exact hS.compl
  · exact MeasurableSet.empty

private theorem spatialWeightIntegrand_sq_eq (w : ℝ → ℝ) (s t : ℝ) (p : SpaceTime) :
    spatialWeightIntegrand w s t p ^ 2 = (Ioc s t).indicator (fun _ => 1) p.1 * w p.2 ^ 2 := by
  classical
  by_cases hp : p.1 ∈ Ioc s t <;> simp [spatialWeightIntegrand, hp]

private theorem integrable_time_interval_indicator (s t : ℝ) :
    Integrable ((Ioc s t).indicator (fun _ => (1 : ℝ))) (volume.restrict (Ioi 0)) := by
  apply Integrable.mono_measure _ Measure.restrict_le_self
  rw [integrable_indicator_iff measurableSet_Ioc]
  letI : IsFiniteMeasure (volume.restrict (Ioc s t)) := ⟨by simp [Real.volume_Ioc]⟩
  exact integrable_const _

theorem integrable_sq_spatialWeightIntegrand {w : ℝ → ℝ} (hw : MemLp w 2 volume) (s t : ℝ) :
    Integrable (fun p => spatialWeightIntegrand w s t p ^ 2) intensity := by
  rw [intensity_eq_prod]
  simp_rw [spatialWeightIntegrand_sq_eq]
  exact (integrable_time_interval_indicator s t).mul_prod hw.integrable_sq

theorem integral_sq_spatialWeightIntegrand {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {w : ℝ → ℝ} :
    (∫ p, spatialWeightIntegrand w s t p ^ 2 ∂intensity) = (t - s) * ∫ y, w y ^ 2 := by
  rw [intensity_eq_prod]
  simp_rw [spatialWeightIntegrand_sq_eq]
  rw [integral_prod_mul (f := (Ioc s t).indicator (fun _ => (1 : ℝ))) (g := fun y => w y ^ 2),
    integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc s t ⊆ Ioi 0 from fun _ hp => hs.trans_lt hp.1),
    integral_const, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul, mul_one]

/-- A measurable spatial L² weight has a valid Walsh integrand on any
bounded positive-time interval. -/
noncomputable def PredictableL2.ofSpatialWeight {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume) : PredictableL2 F where
  val := fun z => spatialWeightIntegrand w s t z.2
  predictable := F.predictable_spatialWeightIntegrand hs hst hw
  squareIntegrable := (memLp_two_iff_integrable_sq
    (((measurable_spatialWeightIntegrand hw s t).comp measurable_snd).aestronglyMeasurable)).mpr
      ((integrable_sq_spatialWeightIntegrand hL s t).comp_snd P)

/-- The spatially weighted single-interval Walsh integral has variance
given by interval length times the spatial squared norm. -/
theorem WhiteNoise.integral_sq_spatialWeight (W : WhiteNoise F) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume) :
    (∫ ω, W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst hw hL) ω ^ 2 ∂P) =
      (t - s) * ∫ y, w y ^ 2 := by
  rw [W.integral_sq_walshIntegral]
  have hi := (integrable_sq_spatialWeightIntegrand hL s t).comp_snd P
  change (∫ z : Ω × SpaceTime, spatialWeightIntegrand w s t z.2 ^ 2 ∂P.prod intensity) = _
  rw [integral_prod _ hi]
  change (∫ _ : Ω, (∫ p, spatialWeightIntegrand w s t p ^ 2 ∂intensity) ∂P) = _
  rw [integral_const, integral_sq_spatialWeightIntegrand hs hst]
  simp [measureReal_def]

end SBM

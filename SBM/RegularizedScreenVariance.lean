import SBM.RegularizedConditionalVariance

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The eventwise energy of the future convolution in the iterated
space-time form used in the screened second-moment estimate. -/
theorem PredictableL2.setIntegral_regularizedConvolutionEnergy_future
    (g : PredictableL2 F) {η : ℝ} {u : Field Ω} {s t x : ℝ} (hs : 0 ≤ s)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (A : Set Ω) :
    (∫ z in (futureEvent A s ∩ timeCut Ω t), g.val z ^ 2 ∂noiseProductMeasure P) =
      ∫ r in Ioo s t, ∫ y, heatKernel (t - r) (x - y) ^ 2 *
        (∫ ω in A, regularizedCoeff η (u ω r y) ^ 2 ∂P) := by
  let Q : Measure Ω := P.restrict A
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  let ν : Measure SpaceTime := μ.prod volume
  have hevent : futureEvent A s ∩ timeCut Ω t = A ×ˢ (Ioc s t ×ˢ univ) := by
    ext z
    change (z.1 ∈ A ∧ s < z.2.1 ∧ z.2.2 ∈ (univ : Set ℝ)) ∧
      (z.1 ∈ (univ : Set Ω) ∧ z.2.1 ∈ Ioc 0 t ∧ z.2.2 ∈ (univ : Set ℝ)) ↔
      z.1 ∈ A ∧ z.2.1 ∈ Ioc s t ∧ z.2.2 ∈ (univ : Set ℝ)
    simp only [mem_Ioc, mem_univ, and_true, true_and]
    exact ⟨fun ⟨⟨ha, hrs⟩, _, hrt⟩ => ⟨ha, hrs, hrt⟩,
      fun ⟨ha, hrs, hrt⟩ => ⟨⟨ha, hrs⟩, hs.trans_lt hrs, hrt⟩⟩
  have hiμ : (intensity.restrict (Ioc s t ×ˢ (univ : Set ℝ))) = ν := by
    rw [intensity_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc s t ⊆ Ioi 0 from fun _ hr => hs.trans_lt hr.1)]
  have hmeasure : (noiseProductMeasure P).restrict (futureEvent A s ∩ timeCut Ω t) =
      Q.prod ν := by
    rw [hevent, noiseProductMeasure, ← Measure.prod_restrict, hiμ]
  let J (z : Ω × SpaceTime) := g.val z ^ 2
  have hJ : Integrable J (Q.prod ν) := by
    rw [← hmeasure]
    exact g.squareIntegrable.integrable_sq.integrableOn
  rw [show (∫ z in (futureEvent A s ∩ timeCut Ω t), g.val z ^ 2 ∂noiseProductMeasure P) =
    ∫ z, J z ∂(Q.prod ν) by rw [← hmeasure], integral_prod_symm _ hJ,
    integral_prod _ hJ.integral_prod_right]
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using (measure_singleton t : volume {t} = 0)
  have hr : ∀ᵐ r ∂μ, r ∈ Ioo s t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
      ae_restrict_of_ae hne] with r hr hrt
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩
  have hme : μ = volume.restrict (Ioo s t) := by
    apply Measure.restrict_congr_set
    filter_upwards [hne] with r hrt
    exact propext (and_congr_right fun _ => ⟨fun h : r ≤ t => lt_of_le_of_ne h hrt, le_of_lt⟩)
  rw [← show μ = volume.restrict (Ioo s t) from hme]
  apply integral_congr_ae
  filter_upwards [hr] with r hr
  congr 1
  funext y
  change (∫ ω, g.val (ω, r, y) ^ 2 ∂Q) = _
  simp only [hg, regularizedConvolutionIntegrand, convolutionKernel,
    if_pos (show 0 < r ∧ r < t from ⟨hs.trans_lt hr.1, hr.2⟩), mul_pow, integral_const_mul, Q]

end SBM

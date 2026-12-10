import SBM.TemperedLimitBasis
import SBM.RationalNoiseFactor
import SBM.FiniteFutureFamily

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped BigOperators

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- Reconstruct white noise indexed by all rectangles on the limiting
joint basis, using the original full noise marginal and the limiting
future-phase identities. -/
theorem exists_temperedLimitWhiteNoise
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (B : GaussianNoiseSample → BrownianCoordinatePathSpace)
    (hB : canonicalWhiteNoise.HasRationalSpatialNoisePaths B)
    (hNoise : μ.map (fun q : TemperedJointLawSpace => q.2.2) = gaussianNoiseMeasure.map B)
    (hFuture : ∀ (s : ℝ), 0 ≤ s → ∀ (n : ℕ) (r : Fin n → RationalNoiseInterval) (a : Fin n → ℝ),
      (∀ j, s ≤ (r j).start) → ∀ (ξ : ℝ) {g : TemperedJointLawSpace → ℝ},
      Measurable[jointRightPast μ s] g →
      ∀ {C : ℝ}, (∀ᵐ q ∂μ, ‖g q‖ ≤ C) →
      (∫ q, (g q : ℂ) * gaussianPhase ξ (rationalFutureValue r a q) ∂μ) =
        (∫ q, (g q : ℂ) ∂μ) * Complex.exp (-(ξ ^ 2 * rationalFutureVariance r a / 2 : ℝ))) :
    ∃ W : WhiteNoise (temperedLimitBasis μ),
      ∀ r : RationalNoiseInterval,
        W.value r.rectangle =ᵐ[μ.completion]
          fun q : TemperedLimitSample μ => r.increment q.2.2 := by
  obtain ⟨read, hRead⟩ := canonicalWhiteNoise.exists_rectangleRead_from_rationalPaths B hB
  letI : IsProbabilityMeasure μ.completion :=
    ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let I : TemperedLimitSample μ → TemperedJointLawSpace := id
  let project (q : TemperedLimitSample μ) : BrownianCoordinatePathSpace := (I q).2.2
  have hI := measurePreserving_temperedLimitSample μ
  have hP : MeasurePreserving project μ.completion (gaussianNoiseMeasure.map B) := by
    have hProj : Measurable (fun q : TemperedJointLawSpace => q.2.2) := measurable_snd.comp measurable_snd
    exact ⟨hProj.comp hI.measurable, by
      change μ.completion.map ((fun q : TemperedJointLawSpace => q.2.2) ∘ I) = _
      rw [← Measure.map_map hProj hI.measurable, hI.map_eq, hNoise]⟩
  have hReadM (r : Rectangle) : Measurable (read r) :=
    (hRead r).2.mono (rationalIntervalInformation_le r.start r.stop r.nonneg_start r.start_le_stop) le_rfl
  let val (r : Rectangle) := read r ∘ project
  have hCoord (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      Measurable[(temperedLimitBasis μ).filtration t]
        (fun q => project q k ⟨t, ht⟩) :=
    measurable_temperedLimit_observations μ t (.inr (k, ⟨t, ht, le_rfl⟩))
  have hAdapted (r : Rectangle) :
      Measurable[(temperedLimitBasis μ).filtration r.stop] (val r) := by
    apply (hRead r).2.comp (Measurable.of_comap_le ?_)
    have hObs : Measurable[(temperedLimitBasis μ).filtration r.stop]
        (rationalIntervalObservations r.start r.stop r.nonneg_start r.start_le_stop ∘ project) := by
      refine @measurable_pi_lambda _ _ _ ((temperedLimitBasis μ).filtration r.stop)
        _ _ (fun k => ?_)
      exact (hCoord k r.stop (r.nonneg_start.trans r.start_le_stop)).sub
        ((hCoord k r.start r.nonneg_start).mono ((temperedLimitBasis μ).filtration.mono r.start_le_stop) le_rfl)
    rw [rationalIntervalInformation, MeasurableSpace.comap_comp]
    exact hObs.comap_le
  refine ⟨⟨val, hAdapted, ?_, ?_⟩, ?_⟩
  · intro n R a
    let f (q : BrownianCoordinatePathSpace) := ∑ j, a j * read (R j) q
    have hf : Measurable f := Finset.measurable_sum _ fun j _ => (hReadM (R j)).const_mul _
    change μ.completion.map (f ∘ project) = _
    rw [← Measure.map_map hf hP.measurable, hP.map_eq, Measure.map_map hf hB.1]
    refine (Measure.map_congr ?_).trans (canonicalWhiteNoise.gaussian n R a)
    filter_upwards [ae_all_iff.mpr (fun j : Fin n => (hRead (R j)).1)] with ω hω
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x => a j * x) (hω j)
  · intro s hs n R hR
    let X (q : TemperedLimitSample μ) (r : {r : RationalNoiseInterval // s ≤ r.start}) :=
      r.val.increment (project q)
    have hX : Measurable X :=
      measurable_pi_lambda _ fun r => r.val.continuous_increment.measurable.comp hP.measurable
    have hI' : Indep (MeasurableSpace.comap X inferInstance) ((temperedLimitBasis μ).filtration s)
        μ.completion := by
      apply indep_family_of_fin_vectors ((temperedLimitBasis μ).filtration.le s) X hX
      intro k r
      exact (temperedLimit_rationalFutureLaw μ s (fun j => (r j).val)
        (fun a ξ _ hg C hC => hFuture s hs k (fun j => (r j).val) a (fun j => (r j).property) ξ hg hC)).2
    apply indep_of_indep_of_le_right hI'.symm
    have hV : Measurable[MeasurableSpace.comap X inferInstance] (fun q (j : Fin n) => val (R j) q) := by
      letI : MeasurableSpace (TemperedLimitSample μ) := MeasurableSpace.comap X inferInstance
      apply measurable_pi_lambda
      intro j
      apply (hRead (R j)).2.comp (Measurable.of_comap_le ?_)
      have hm : Measurable ((rationalIntervalObservations (R j).start (R j).stop
          (R j).nonneg_start (R j).start_le_stop) ∘ project) := by
        apply measurable_pi_lambda
        intro k
        let r : RationalNoiseInterval :=
          ⟨k, (R j).start, (R j).stop, (R j).nonneg_start, (R j).start_le_stop⟩
        exact (measurable_pi_apply ⟨r, hR j⟩).comp
          (show Measurable[MeasurableSpace.comap X inferInstance] X from Measurable.of_comap_le le_rfl)
      rw [rationalIntervalInformation, MeasurableSpace.comap_comp]
      exact hm.comap_le
    exact hV.comap_le
  · intro r
    have hAE : read r.rectangle =ᵐ[gaussianNoiseMeasure.map B] r.increment := by
      change ∀ᵐ q ∂gaussianNoiseMeasure.map B, read r.rectangle q = r.increment q
      rw [ae_map_iff (hB.1.aemeasurable)]
      · exact (hRead r.rectangle).1.trans (hB.2.2.2 r.index r.start r.stop r.nonneg_start r.start_le_stop).symm
      · exact measurableSet_eq_fun (hReadM r.rectangle) r.continuous_increment.measurable
    exact hAE.comp_tendsto hP.quasiMeasurePreserving.tendsto_ae

end SBM

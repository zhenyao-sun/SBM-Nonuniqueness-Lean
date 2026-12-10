import SBM.AuxiliaryNoiseProduct
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace

namespace SBM

variable {Ω Seed : Type} [MeasurableSpace Ω] [mSeed : MeasurableSpace Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Seed}
variable {F : StochasticBasis Ω P}

/-- The noise record and initial seed in their completed canonical
product space. -/
def WhiteNoise.canonicalAuxiliarySample (W : WhiteNoise F) (seed : Ω → Seed) (ω : Ω) :
    AuxiliarySample gaussianNoiseMeasure ν :=
  (W.canonicalSample ω, seed ω)

private theorem WhiteNoise.measurePreserving_raw_auxiliarySample
    (W : WhiteNoise F) {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed)
    (hseedLaw : HasLaw seed ν P) :
    MeasurePreserving (fun ω => (W.canonicalSample ω, seed ω)) P (gaussianNoiseMeasure.prod ν) := by
  have hW := W.measurePreserving_canonicalSample
  have hm : Measurable seed := hseed.mono (F.filtration.le _) le_rfl
  have hI : IndepFun W.canonicalSample seed P :=
    indep_of_indep_of_le_right W.indep_canonicalSample_initial hseed.comap_le
  refine ⟨hW.measurable.prodMk hm, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hW.measurable.aemeasurable hm.aemeasurable).mp hI,
    hW.map_eq, hseedLaw.map_eq]

/-- The canonical noise record with its initial seed preserves the law
of the completed product. -/
theorem WhiteNoise.measurePreserving_canonicalAuxiliarySample
    (W : WhiteNoise F) {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed)
    (hseedLaw : HasLaw seed ν P) :
    MeasurePreserving (W.canonicalAuxiliarySample seed) P (auxiliaryMeasure gaussianNoiseMeasure ν) := by
  have hraw := W.measurePreserving_raw_auxiliarySample hseed hseedLaw
  have hmeas : Measurable (W.canonicalAuxiliarySample (ν := ν) seed) := by
    intro A hA
    obtain ⟨B, hB, hAB⟩ := hA
    have hpre : (W.canonicalAuxiliarySample (ν := ν) seed) ⁻¹' A =ᵐ[P]
        (W.canonicalAuxiliarySample (ν := ν) seed) ⁻¹' B :=
      hAB.comp_tendsto hraw.quasiMeasurePreserving.tendsto_ae
    obtain ⟨h₁, h₂⟩ := ae_eq_set.mp hpre
    have h₁m := F.filtration.le 0 _ (F.complete₀ _ h₁)
    have h₂m := F.filtration.le 0 _ (F.complete₀ _ h₂)
    have hBm : MeasurableSet ((W.canonicalAuxiliarySample (ν := ν) seed) ⁻¹' B) := hraw.measurable hB
    let U := (W.canonicalAuxiliarySample (ν := ν) seed) ⁻¹' A
    let V := (W.canonicalAuxiliarySample (ν := ν) seed) ⁻¹' B
    have he : U = (V \ (V \ U)) ∪ (U \ V) := by
      ext ω
      by_cases hu : ω ∈ U <;> by_cases hv : ω ∈ V <;> simp [hu, hv]
    change MeasurableSet U
    rw [he]
    exact (hBm.diff h₂m).union h₁m
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA]
  obtain ⟨B, hB, hAB⟩ := hA
  change P ((W.canonicalAuxiliarySample (ν := ν) seed) ⁻¹' A) = (gaussianNoiseMeasure.prod ν) A
  have hpre : (W.canonicalAuxiliarySample (ν := ν) seed) ⁻¹' A =ᵐ[P]
      (W.canonicalAuxiliarySample (ν := ν) seed) ⁻¹' B :=
    hAB.comp_tendsto hraw.quasiMeasurePreserving.tendsto_ae
  rw [measure_congr hpre, measure_congr hAB]
  exact hraw.measure_preimage hB.nullMeasurableSet

/-- The joint record respects the completed right-continuous auxiliary
filtration, so predictable fields on the canonical product can be
pulled back with both the noise and the seed. -/
theorem WhiteNoise.measurable_canonicalAuxiliarySample_filtration
    (W : WhiteNoise F) {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed)
    (hseedLaw : HasLaw seed ν P) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[F.filtration t, (gaussianNoiseBasis.withAuxiliary ν).filtration t]
      (W.canonicalAuxiliarySample seed) := by
  have hraw := W.measurePreserving_raw_auxiliarySample hseed hseedLaw
  intro A hA
  apply F.rightContinuous t ht
  intro r hr
  obtain ⟨B, hB, hAB⟩ := measurableSet_iInf.mp hA ⟨r, hr⟩
  have hr₀ : 0 ≤ r := ht.trans hr.le
  have hpre (q : ℝ) (hq : 0 ≤ q) :
      Measurable[F.filtration q, (gaussianNoiseBasis.filtration q).prod mSeed]
        (W.canonicalAuxiliarySample (ν := ν) seed) :=
    (W.measurable_canonicalSample_filtration hq).prodMk (hseed.mono (F.filtration.mono hq) le_rfl)
  exact F.measurableSet_filtration_congr_ae hr₀ (hpre r hr₀ hB)
    (hAB.comp_tendsto hraw.quasiMeasurePreserving.tendsto_ae)

end SBM

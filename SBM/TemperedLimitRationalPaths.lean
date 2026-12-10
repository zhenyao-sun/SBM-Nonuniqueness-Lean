import SBM.TemperedLimitTestedNoiseCross

open MeasureTheory Set Filter

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The common limiting rational noise paths admit a zero-at-zero
normalization that agrees almost surely at every fixed observation. -/
theorem exists_temperedLimit_rationalNoisePaths
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (B : GaussianNoiseSample → BrownianCoordinatePathSpace)
    (hB : canonicalWhiteNoise.HasRationalSpatialNoisePaths B)
    (hNoise : μ.map (fun q : TemperedJointLawSpace => q.2.2) = gaussianNoiseMeasure.map B)
    (W : WhiteNoise (temperedLimitBasis μ))
    (hInc : ∀ r : RationalNoiseInterval, W.value r.rectangle =ᵐ[μ.completion]
      fun q : TemperedLimitSample μ => r.increment q.2.2) :
    ∃ Z : TemperedLimitSample μ → BrownianCoordinatePathSpace, W.HasRationalSpatialNoisePaths Z ∧
      ∀ k (t : Ici (0 : ℝ)), (fun q => Z q k t) =ᵐ[μ.completion] fun q => q.2.2 k t := by
  let Ω := TemperedLimitSample μ
  let F := temperedLimitBasis μ
  let zeroT : Ici (0 : ℝ) := ⟨0, mem_Ici.mpr le_rfl⟩
  let Z (q : Ω) (k : ℕ) : C(Ici (0 : ℝ), ℝ) :=
    ⟨fun t => q.2.2 k t - q.2.2 k zeroT, (q.2.2 k).continuous.sub continuous_const⟩
  have hA (k : ℕ) (t : Ici (0 : ℝ)) :
      Measurable[F.filtration t] (fun q : Ω => q.2.2 k t) :=
    measurable_temperedLimit_observations μ t (.inr (k, ⟨t, t.2, le_rfl⟩))
  have hZ (k : ℕ) (t : Ici (0 : ℝ)) : Measurable[F.filtration t] (fun q => Z q k t) :=
    (hA k t).sub ((hA k zeroT).mono (F.filtration.mono t.2) le_rfl)
  refine ⟨Z, ⟨measurable_pi_lambda _ (fun k => measurable_continuousNoisePath_of_eval _
    (fun t => (hZ k t).mono (F.filtration.le t) le_rfl)), hZ, ?_, ?_⟩, ?_⟩
  · exact fun q k => sub_self _
  · intro k s t hs hst
    let r : RationalNoiseInterval := ⟨k, s, t, hs, hst⟩
    have he : (fun q : Ω => Z q k ⟨t, hs.trans hst⟩ - Z q k ⟨s, hs⟩) =ᵐ[μ.completion]
        fun q => r.increment q.2.2 := ae_of_all _ fun q => by
      change (q.2.2 k ⟨t, hs.trans hst⟩ - q.2.2 k zeroT) -
        (q.2.2 k ⟨s, hs⟩ - q.2.2 k zeroT) = q.2.2 k ⟨t, hs.trans hst⟩ - q.2.2 k ⟨s, hs⟩
      ring
    exact he.trans (hInc r).symm
  · intro k t
    let V (q : BrownianCoordinatePathSpace) := q k zeroT
    have hV : Measurable V := ((continuous_eval_const zeroT).comp (continuous_apply k)).measurable
    have hZero : V =ᵐ[gaussianNoiseMeasure.map B] fun _ => 0 := by
      change ∀ᵐ q ∂(gaussianNoiseMeasure.map B), V q = 0
      rw [ae_map_iff hB.1.aemeasurable (measurableSet_eq_fun hV measurable_const)]
      exact ae_of_all _ fun ω => hB.2.2.1 ω k
    let I : Ω → TemperedJointLawSpace := id
    have hI := measurePreserving_temperedLimitSample μ
    have hProj : Measurable (fun q : TemperedJointLawSpace => q.2.2) := measurable_snd.comp measurable_snd
    have hp : MeasurePreserving (fun q : Ω => (I q).2.2) μ.completion (gaussianNoiseMeasure.map B) :=
      ⟨hProj.comp hI.measurable, by
        change μ.completion.map ((fun q : TemperedJointLawSpace => q.2.2) ∘ I) = _
        rw [← Measure.map_map hProj hI.measurable, hI.map_eq, hNoise]⟩
    filter_upwards [hZero.comp_tendsto hp.quasiMeasurePreserving.tendsto_ae] with q hq
    change q.2.2 k t - q.2.2 k zeroT = q.2.2 k t
    change q.2.2 k zeroT = 0 at hq
    rw [hq, sub_zero]

end SBM

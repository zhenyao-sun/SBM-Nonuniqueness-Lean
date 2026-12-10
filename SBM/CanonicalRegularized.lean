import SBM.CanonicalWhiteNoise
import SBM.RegularizedMoments

open MeasureTheory Set

namespace SBM

/-- The regularized tent equation on the canonical white-noise space has a
global predictable mild solution with a uniform pointwise moment bound. -/
theorem exists_canonical_regularized_tent {η : ℝ} (hη : 0 < η) :
    ∃ u : Field GaussianNoiseSample,
      Measurable[gaussianNoiseBasis.predictable]
        (fun z : GaussianNoiseSample × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω x, u ω 0 x = tent x) ∧
      (∀ B ≥ 0, ∀ t ∈ Icc 0 B, ∀ x,
        Integrable (fun ω => u ω t x ^ 2) gaussianNoiseMeasure ∧
        (∫ ω, u ω t x ^ 2 ∂gaussianNoiseMeasure) ≤
          (1 + Real.sqrt B / Real.sqrt Real.pi) ^ 2) ∧
      ∀ t > 0, ∀ x, ∃ g : PredictableL2 gaussianNoiseBasis,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂gaussianNoiseMeasure, u ω t x = heatFlow tent t x +
          canonicalWhiteNoise.walshIntegral.integral g ω := by
  obtain ⟨u, hm, hzero, hb, hueq⟩ := canonicalWhiteNoise.exists_global_regularized_tent hη
  refine ⟨u, hm, hzero, ?_, hueq⟩
  intro B hB t ht x
  obtain ⟨M, _, hM⟩ := hb B
  exact ⟨(hM (t, x) ht.2).1,
    canonicalWhiteNoise.integral_sq_regularized_tent_le hη.le u hm hzero hB
      (fun p hp => hM p hp.2) (fun s hs => hueq s hs.1) t ht x⟩

end SBM

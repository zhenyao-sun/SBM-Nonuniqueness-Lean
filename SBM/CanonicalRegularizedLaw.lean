import SBM.CanonicalNoiseRealization
import SBM.RegularizedPullback
import SBM.RegularizedAgreementThroughStop

open MeasureTheory ProbabilityTheory Filter Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Two regularized tent fields on the same noise agree at every fixed
site. The time horizon may be chosen separately for each site. -/
theorem WhiteNoise.regularized_tent_ae_eq (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    {u v : Field Ω}
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hv : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (hM : ∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hN : ∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hU : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω)
    (hV : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η v t x ∧
      ∀ᵐ ω ∂P, v ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) :
    ∀ t > 0, ∀ x, (fun ω => u ω t x) =ᵐ[P] fun ω => v ω t x := by
  intro t ht x
  let d : BoundedPredictableField F := BoundedPredictableField.freeHeat tent
    continuous_tent.measurable (R := 1) (fun y => by
      rw [abs_of_nonneg (tent_nonneg y)]
      exact tent_le_one y)
  let b : Field Ω := fun _ _ _ => 0
  have hZ (w : Field Ω) (r y : ℝ) (ω : Ω) :
      driftConvolution (regularizedDriftSource η b w) ω r y = 0 := by
    simp [driftConvolution, regularizedDriftSource, b]
  have hc (u : Field Ω)
      (H : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) :
      ∀ r > 0, r ≤ t → ∀ y, ControlledMildAt W η d b u r y := by
    intro r hr _ y
    obtain ⟨g, hg, hEq⟩ := H r hr y
    refine ⟨g, hg, ?_⟩
    simpa only [hZ, add_zero, d, BoundedPredictableField.freeHeat, if_pos hr.le] using hEq
  obtain ⟨Mu, _, huM⟩ := hM t
  obtain ⟨Mv, _, hvM⟩ := hN t
  have he := W.regularized_ae_agrees_throughStoppingTime
    (isStoppingTime_const F.filtration t) (fun _ => ht.le) hη d b b u v
    (fun _ _ _ _ => rfl) measurable_const (le_refl (0 : ℝ)) (by simp [b])
    hu hv ht.le huM hvM (hc u hU) (hc v hV) t ht le_rfl x
  exact he.mono fun ω hω => hω le_rfl

/-- A fixed canonical tent solution evaluates to the same fixed-site
field as any regularized tent solution driven by a supplied white noise.
The same canonical solution works on every stochastic basis. -/
theorem exists_canonical_regularized_representation {η : ℝ} (hη : 0 < η) :
    ∃ U : Field GaussianNoiseSample,
      Measurable[gaussianNoiseBasis.predictable]
        (fun z : GaussianNoiseSample × SpaceTime => U z.1 z.2.1 z.2.2) ∧
      (∀ ω x, U ω 0 x = tent x) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : StochasticBasis Ω P} (W : WhiteNoise F) (u : Field Ω),
        Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) →
        (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
          Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) →
        (∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
          g.val = regularizedConvolutionIntegrand η u t x ∧
          ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) →
        ∀ t > 0, ∀ x, (fun ω => u ω t x) =ᵐ[P] fun ω => U (W.canonicalSample ω) t x := by
  obtain ⟨U, hU, hU₀, hUbound, hUmild⟩ := canonicalWhiteNoise.exists_global_regularized_tent hη
  refine ⟨U, hU, hU₀, ?_⟩
  intro Ξ _ Q _ F' W u hu hb he
  obtain ⟨hv, _, hvb, hve⟩ := canonicalWhiteNoise.regularized_tent_pullback W
    W.measurePreserving_canonicalSample (fun _ ht => W.measurable_canonicalSample_filtration ht)
    (fun _ => ae_eq_refl _) U hU hU₀ hUbound hUmild
  exact W.regularized_tent_ae_eq hη hu hv hb hvb he hve

end SBM

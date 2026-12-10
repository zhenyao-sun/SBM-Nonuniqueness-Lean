import SBM.RegularizedAgreementThroughStop

open MeasureTheory ProbabilityTheory Filter Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The controlled identity at a fixed site only uses the
multiplier before the observation, almost everywhere in time and space. -/
theorem ControlledMildAt.congr_control_before_ae {W : WhiteNoise F} {η : ℝ}
    {d : BoundedPredictableField F} {b c u : Field Ω} {t x : ℝ}
    (hu : ControlledMildAt W η d b u t x)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂intensity, 0 < p.1 → p.1 < t → b ω p.1 p.2 = c ω p.1 p.2) :
    ControlledMildAt W η d c u t x := by
  obtain ⟨g, hg, hEq⟩ := hu
  refine ⟨g, hg, ?_⟩
  filter_upwards [hEq, he] with ω hω hbc
  have hdrift : driftConvolution (regularizedDriftSource η b u) ω t x =
      driftConvolution (regularizedDriftSource η c u) ω t x := by
    apply integral_congr_ae
    filter_upwards [hbc] with p hp'
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · simp only [regularizedDriftSource, hp' hp.1 hp.2]
    · simp [convolutionKernel, hp]
  exact hω.trans (congrArg (d.val ω t x + W.walshIntegral.integral g ω + ·) hdrift)

/-- Fixed-site regularized mild identities are invariant under a
change of multiplier on a single null set of samples. -/
theorem ControlledMildAt.congr_control_sample_ae {W : WhiteNoise F} {η : ℝ}
    {d : BoundedPredictableField F} {b c u : Field Ω} {t x : ℝ}
    (hu : ControlledMildAt W η d b u t x)
    (he : ∀ᵐ ω ∂P, ∀ r y, 0 < r → b ω r y = c ω r y) :
    ControlledMildAt W η d c u t x :=
  hu.congr_control_before_ae (he.mono fun _ h => ae_of_all _ fun p hp _ => h p.1 p.2 hp)

/-- The stopped-field agreement principle can use simultaneous
almost-sure agreement of two multipliers up to the stop. -/
theorem WhiteNoise.regularized_ae_agrees_throughStoppingTime_of_ae (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F) (b c u v : Field Ω)
    (hbc : ∀ᵐ ω ∂P, ∀ r y, 0 < r → r ≤ τ ω → b ω r y = c ω r y)
    (hcm : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hca : ∀ ω r y, |c ω r y| ≤ B)
    (hum : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hvm : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    {T M₁ M₂ : ℝ} (hT : 0 ≤ T)
    (hU : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧
      (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M₁)
    (hV : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧
      (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M₂)
    (hu : ∀ t > 0, t ≤ T → ∀ x, ControlledMildAt W η d b u t x)
    (hv : ∀ t > 0, t ≤ T → ∀ x, ControlledMildAt W η d c v t x) :
    ∀ t > 0, t ≤ T → ∀ x, ∀ᵐ ω ∂P, t ≤ τ ω → u ω t x = v ω t x := by
  classical
  let Bad := {ω | ¬ ∀ r y, 0 < r → r ≤ τ ω → b ω r y = c ω r y}
  let b' (ω : Ω) (r y : ℝ) := if 0 < r ∧ ω ∉ Bad then b ω r y else c ω r y
  have hbc' (ω : Ω) (r y : ℝ) (hr : r ≤ τ ω) : b' ω r y = c ω r y := by
    change (if 0 < r ∧ ω ∉ Bad then b ω r y else c ω r y) = c ω r y
    by_cases h : 0 < r ∧ ω ∉ Bad
    · rw [if_pos h]
      exact (of_not_not h.2) r y h.1 hr
    · rw [if_neg h]
  have hum' (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (x : ℝ) :
      ControlledMildAt W η d b' u t x := by
    apply (hu t ht htT x).congr_control_sample_ae
    filter_upwards [hbc] with ω hω r y hr
    change b ω r y = (if 0 < r ∧ ω ∉ Bad then b ω r y else c ω r y)
    rw [if_pos ⟨hr, fun h => h hω⟩]
  exact W.regularized_ae_agrees_throughStoppingTime hτ hτ₀ hη d b' c u v hbc' hcm
    hB hca hum hvm hT hU hV hum' hv

end SBM

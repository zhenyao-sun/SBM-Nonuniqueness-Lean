import SBM.RegularizedStoppedControl
import SBM.WalshStoppingLocality

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The local mean-square mild identity with a prescribed multiplier. -/
def ControlledMildAt (W : WhiteNoise F) (η : ℝ) (d : BoundedPredictableField F)
    (b u : Field Ω) (t x : ℝ) : Prop :=
  ∃ g : PredictableL2 F,
    g.val = regularizedConvolutionIntegrand η u t x ∧
    ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω +
      driftConvolution (regularizedDriftSource η b u) ω t x

/-- Before a stop, a mild identity can use the stopped field inside its
stochastic and deterministic convolutions and any multiplier that
agrees through the stop. -/
theorem WhiteNoise.controlledMildAt_throughStoppingTime (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (η : ℝ) (d : BoundedPredictableField F) (b c u : Field Ω)
    (hbc : ∀ ω r y, r ≤ τ ω → b ω r y = c ω r y)
    (t x : ℝ) (h : ControlledMildAt W η d b u t x) :
    ∃ k : PredictableL2 F,
      k.val = regularizedConvolutionIntegrand η (stopControl τ u) t x ∧
      ∀ᵐ ω ∂P, t ≤ τ ω → stopControl τ u ω t x =
        d.val ω t x + W.walshIntegral.integral k ω +
          driftConvolution (regularizedDriftSource η c (stopControl τ u)) ω t x := by
  obtain ⟨g, hg, he⟩ := h
  let k := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
  have hzero : regularizedCoeff η 0 = 0 := by simp [regularizedCoeff]
  have hk : k.val = regularizedConvolutionIntegrand η (stopControl τ u) t x := by
    funext z
    change {z | z.2.1 ≤ τ z.1}.indicator g.val z = _
    by_cases hz : z.2.1 ≤ τ z.1
    · rw [Set.indicator_of_mem (show z ∈ {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} from hz), hg]
      simp only [regularizedConvolutionIntegrand, stopControl, if_pos hz]
    · rw [Set.indicator_of_notMem (show z ∉ {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} from hz)]
      simp only [regularizedConvolutionIntegrand, stopControl, if_neg hz, hzero, mul_zero]
  have hsupp (z : Ω × SpaceTime) (hz : t < z.2.1) : g.val z = 0 := by
    rw [hg]
    have htime : ¬(0 < z.2.1 ∧ z.2.1 < t) := by exact fun h => hz.asymm h.2
    simp [regularizedConvolutionIntegrand, convolutionKernel, htime]
  have hd (ω : Ω) (hω : t ≤ τ ω) :
      driftConvolution (regularizedDriftSource η b u) ω t x =
        driftConvolution (regularizedDriftSource η c (stopControl τ u)) ω t x := by
    apply integral_congr_ae
    apply ae_of_all
    intro p
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · have hr : p.1 ≤ τ ω := hp.2.le.trans hω
      simp only [regularizedDriftSource, stopControl, if_pos hr, hbc ω p.1 p.2 hr]
    · simp [convolutionKernel, hp]
  refine ⟨k, hk, ?_⟩
  filter_upwards [he, W.integral_restrict_throughStoppingTime_ae_agrees hτ hτ₀ g t hsupp]
    with ω hω hz hτt
  rw [stopControl, if_pos hτt, hω, hz hτt, hd ω hτt]

end SBM

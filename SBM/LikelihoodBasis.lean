import SBM.Statement
import SBM.TiltedMartingale

open MeasureTheory Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A strictly positive likelihood preserves the null events. -/
theorem likelihoodMeasure_ae_eq {L : Ω → ℝ} (hL : Measurable L)
    (hL₀ : ∀ᵐ ω ∂P, 0 < L ω) : ae (likelihoodMeasure P L) = ae P := by
  apply le_antisymm
  · exact (withDensity_absolutelyContinuous _ _).ae_le
  · exact (withDensity_absolutelyContinuous' hL.ennreal_ofReal.aemeasurable
      (hL₀.mono fun _ h => ENNReal.ofReal_ne_zero_iff.mpr h)).ae_le

/-- An equivalent change of measure retains the same completed
right-continuous filtration and predictable sets. -/
def StochasticBasis.ofLikelihood (F : StochasticBasis Ω P) {L : Ω → ℝ}
    (hL : Measurable L) (hL₀ : ∀ᵐ ω ∂P, 0 < L ω) :
    StochasticBasis Ω (likelihoodMeasure P L) where
  filtration := F.filtration
  complete₀ := by
    intro A hA
    apply F.complete₀
    have h := withDensity_absolutelyContinuous' hL.ennreal_ofReal.aemeasurable
      (hL₀.mono fun _ h => ENNReal.ofReal_ne_zero_iff.mpr h)
    exact h hA
  rightContinuous := F.rightContinuous

end SBM

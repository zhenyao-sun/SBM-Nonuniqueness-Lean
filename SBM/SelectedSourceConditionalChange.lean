import SBM.SourceLikelihoodMixture
import SBM.FrozenInitialConditioning

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditioning on a start event commutes with a terminal likelihood
whose conditional mean is one at the start. The current source then
uses the exact conditional likelihood, including through a stop. -/
theorem selected_source_expectation_of_likelihood
    (F : Filtration ℝ mΩ) {a r : ℝ} (har : a ≤ r)
    {E : Set Ω} (hE : MeasurableSet[F a] E) (hEP : P E ≠ 0)
    {L A X : Ω → ℝ} (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hMean : (∫ ω, L ω ∂P) = 1)
    (hStart : P[L | F a] =ᵐ[P] 1) (hD : P[L | F r] =ᵐ[P] A)
    (hX : StronglyMeasurable[F r] X) (hLX : Integrable (fun ω => L ω * X ω) P) :
    let P₀ := P[|E]
    let Q := likelihoodMeasure P L
    let Q₀ := Q[|E]
    (∫ ω, X ω ∂Q₀) = ∫ ω, A ω * X ω ∂P₀ := by
  intro P₀ Q Q₀
  have hTrim := likelihoodMeasure_trim_eq_of_condExp_one F a hL hLi hL₀ hMean hStart.symm
  have hEeq : Q E = P E := by
    have he := congrArg (fun μ : @Measure Ω (F a) => μ E) hTrim
    simpa only [trim_measurableSet_eq _ hE] using he
  have hEq := setIntegral_likelihoodMeasure F r hL hLi hL₀ hX hLX hD.symm (F.mono har _ hE)
  change (∫ ω, X ω ∂((Q E)⁻¹ • Q.restrict E)) =
    ∫ ω, A ω * X ω ∂((P E)⁻¹ • P.restrict E)
  rw [integral_smul_measure, integral_smul_measure, hEeq, hEq]

end SBM

import SBM.FrozenInitialConditioning
import SBM.TiltedMartingale
import SBM.L2MeasureDomination

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

/-- Conditioning a square-integrable terminal likelihood on a
positive-probability event gives another square-integrable
likelihood on the same reference space. -/
theorem exists_likelihoodMeasure_cond_density
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : Measurable L) (hLp : MemLp L 2 P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hMean : (∫ ω, L ω ∂P) = 1)
    {E : Set Ω} (hE : MeasurableSet E) (hEQ : likelihoodMeasure P L E ≠ 0) :
    ∃ D : Ω → ℝ, Measurable D ∧ (∀ ω, 0 ≤ D ω) ∧ MemLp D 2 P ∧
      (∫ ω, D ω ∂P) = 1 ∧ likelihoodMeasure P D = (likelihoodMeasure P L)[|E] := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hLp.integrable (by norm_num)) (ae_of_all _ hL₀) hMean
  have hQne : Q E ≠ 0 := hEQ
  let c := ((Q E)⁻¹).toReal
  let D (ω : Ω) := c * E.indicator L ω
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hDm : Measurable D := (hL.indicator hE).const_mul c
  have hD₀ (ω : Ω) : 0 ≤ D ω := by
    change 0 ≤ c * E.indicator L ω
    apply mul_nonneg hc
    by_cases he : ω ∈ E
    · simpa only [indicator_of_mem he] using hL₀ ω
    · simp only [indicator_of_notMem he, le_refl]
  have hDp : MemLp D 2 P := (hLp.indicator hE).const_mul c
  have hDensity : likelihoodMeasure P D = Q[|E] := by
    have hFn : (fun ω => ENNReal.ofReal (D ω)) =
        (Q E)⁻¹ • E.indicator (fun ω => ENNReal.ofReal (L ω)) := by
      funext ω
      change ENNReal.ofReal (c * E.indicator L ω) =
        (Q E)⁻¹ * E.indicator (fun ω => ENNReal.ofReal (L ω)) ω
      rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hQne)]
      by_cases he : ω ∈ E <;> simp [he]
    rw [likelihoodMeasure, hFn, withDensity_smul _ (hL.ennreal_ofReal.indicator hE),
      withDensity_indicator hE, ← restrict_withDensity hE]
    rfl
  letI : IsProbabilityMeasure (Q[|E]) := cond_isProbabilityMeasure hEQ
  refine ⟨D, hDm, hD₀, hDp, ?_, hDensity⟩
  have he : (likelihoodMeasure P D) univ = 1 := by rw [hDensity, measure_univ]
  rw [likelihoodMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hDp.integrable (by norm_num)) (ae_of_all _ hD₀)] at he
  have hI : 0 ≤ ∫ ω, D ω ∂P := integral_nonneg hD₀
  simpa only [ENNReal.toReal_ofReal hI, ENNReal.toReal_one] using congrArg ENNReal.toReal he

end SBM

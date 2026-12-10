import SBM.FrozenInitialConditioning
import SBM.NormalizedGapMeasure

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- Conditioning further on an earlier event preserves a conditional
expectation identity at that same or a later observation time. -/
theorem condExp_cond_event_of_condExp {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet[m] E) (hEQ : Q E ≠ 0)
    {X Y : Ω → ℝ} (hXi : Integrable X Q) (hYi : Integrable Y Q)
    (hYm : StronglyMeasurable[m] Y) (hCE : Q[X | m] =ᵐ[Q] Y) :
    (Q[|E])[X | m] =ᵐ[Q[|E]] Y := by
  letI : MeasurableSpace Ω := mΩ
  let Q₀ := Q[|E]
  haveI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hX₀ := integrable_cond_initial_event hEQ hXi
  have hY₀ := integrable_cond_initial_event hEQ hYi
  change Q₀[X | m] =ᵐ[Q₀] Y
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hX₀ (fun _ _ _ => hY₀.integrableOn) ?_
    hYm.aestronglyMeasurable
  intro A hA _
  have hSet (f : Ω → ℝ) : (∫ ω in A, f ω ∂Q₀) =
      (Q E).toReal⁻¹ * ∫ ω in A ∩ E, f ω ∂Q := by
    rw [show Q₀ = (Q E)⁻¹ • Q.restrict E from rfl, Measure.restrict_smul,
      Measure.restrict_restrict (hm _ hA), integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have hInt := setIntegral_condExp hm hXi (hA.inter hE)
  rw [hSet, hSet, ← hInt]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae hCE.symm)

end SBM

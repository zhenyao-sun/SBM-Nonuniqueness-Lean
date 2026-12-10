import SBM.FrozenInitialConditioning

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

/-- Opposite signed gain on the same event gives the selected
normalized mean of the actual difference primitive. -/
theorem selected_gap_source_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hEP : P E ≠ 0)
    {SPlus SMinus S : Ω → ℝ} {K : ℝ}
    (hIPlus : IntegrableOn SPlus E P) (hIMinus : IntegrableOn SMinus E P)
    (hEq : S =ᵐ[P.restrict E] SPlus - SMinus)
    (hPlus : K * P.real E ≤ ∫ ω in E, SPlus ω ∂P)
    (hMinus : K * P.real E ≤ -∫ ω in E, SMinus ω ∂P) :
    2 * K ≤ ∫ ω, S ω ∂P[|E] := by
  have hp := ENNReal.toReal_pos hEP (measure_ne_top P E)
  have h : (2 * K) * P.real E ≤ ∫ ω in E, S ω ∂P := by
    rw [integral_congr_ae hEq]
    change _ ≤ ∫ ω in E, SPlus ω - SMinus ω ∂P
    rw [integral_sub hIPlus hIMinus]
    linarith only [hPlus,hMinus]
  change _ ≤ ∫ ω, S ω ∂((P E)⁻¹ • P.restrict E)
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← div_eq_inv_mul]
  exact (le_div_iff₀ hp).2 h

end SBM

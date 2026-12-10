import SBM.L2MeasureDomination
import SBM.TemperedSquareRateLimit
import SBM.TemperedTestedDriftMoments
import SBM.TestedSourceResidual

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem testedL2Norm_le_of_secondMoment {f : Ω → ℝ} {C : ℝ}
    (hf : Measurable f) (h : Integrable (fun ω => f ω ^ 2) P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ C) :
    MemLp f 2 P ∧ testedL2Norm P f ≤ Real.sqrt C := by
  have h₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h.1
  refine ⟨h₂, ?_⟩
  have hNorm : testedL2Norm P f = ‖h₂.toLp f‖ := by
    rw [testedL2Norm, Lp.norm_def, eLpNorm_congr_ae h₂.coeFn_toLp]
  rw [hNorm]
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_L2_eq_integral]
  exact le_trans (le_of_eq (integral_congr_ae (h₂.coeFn_toLp.mono fun _ he =>
    congrArg (fun x : ℝ => x ^ 2) he))) h.2

end SBM

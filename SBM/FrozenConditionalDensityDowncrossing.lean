import SBM.SelectionLikelihoodLowerTail
import Mathlib.Probability.ConditionalProbability

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

/-- A selected-start restriction has the same relative lower
downcrossing bound on each later deterministic interval. -/
theorem likelihoodMeasure_cond_interval_downcrossing_le
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (F : Filtration ℝ mΩ) {D : ℝ → Ω → ℝ} (hD : Martingale D F P)
    {s b T : ℝ} (hsb : s ≤ b) (hbT : b ≤ T) (hD₀ : ∀ r ω, 0 ≤ D r ω)
    (hcont : ∀ ω, ContinuousOn (D · ω) (Icc s b)) (hDT : (∫ ω, D T ω ∂P) = 1)
    {c : ℝ} (hc : 0 ≤ c) {E : Set Ω} (hE : MeasurableSet[F s] E)
    (hEQ : likelihoodMeasure P (D T) E ≠ 0) :
    let Q := likelihoodMeasure P (D T)
    (Q[|E]) {ω | ∃ t ∈ Icc s b, D t ω < c * D s ω} ≤ ENNReal.ofReal c := by
  intro Q
  let B := {ω | ∃ t ∈ Icc s b, D t ω < c * D s ω}
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  letI : IsProbabilityMeasure (Q[|E]) := cond_isProbabilityMeasure hEQ
  have h := likelihoodMeasure_interval_downcrossing_le F hD hsb hbT hD₀ hcont hc hE
  have hp : 0 < Q.real E := ENNReal.toReal_pos hEQ (measure_ne_top Q E)
  have hProb : (Q[|E]).real B = (Q.real E)⁻¹ * Q.real (E ∩ B) := by
    rw [measureReal_def, ProbabilityTheory.cond, Measure.smul_apply,
      Measure.restrict_apply' (F.le s _ hE), Set.inter_comm B E, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Q[|E]) B)]
  apply ENNReal.ofReal_le_ofReal
  change (Q[|E]).real B ≤ c
  rw [hProb]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)).trans_eq (by field_simp [hp.ne']; ring)

end SBM

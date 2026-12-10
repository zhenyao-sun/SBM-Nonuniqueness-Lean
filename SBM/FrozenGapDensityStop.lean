import SBM.FrozenGapContinuousLikelihood
import SBM.PredictableStopping

open MeasureTheory ProbabilityTheory Set Filter Function
open SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- The first time the gap density falls to the lower cutoff is a
stopping time, with the cutoff still valid at the stop. -/
theorem exists_frozen_gap_lower_stop {a T δ : ℝ} (haT : a ≤ T)
    (hδ : δ < 1) {D : ℝ → Ω → ℝ}
    (hStart : ∀ ω, D a ω = 1)
    (hAdapt : ∀ t ∈ Icc a T, Measurable[F.filtration t] (D t))
    (hCont : ∀ ω, ContinuousOn (fun t => D t ω) (Icc a T)) :
    ∃ τ : Ω → ℝ, IsStoppingTime F.filtration τ ∧
      (∀ ω, τ ω ∈ Icc a T) ∧
      (∀ ω r, r ∈ Icc a (τ ω) → δ ≤ D r ω) ∧
      (∀ ω, τ ω < T → D (τ ω) ω ≤ δ) := by
  let q (ω : Ω) (r : ℝ) := δ - D r ω
  let τ (ω : Ω) := clampedFirstHit T {r ∈ Icc a T | 0 ≤ q ω r}
  have hqM (r : ℝ) (hr : r ∈ Icc a T) : Measurable[F.filtration r] (fun ω => q ω r) :=
    measurable_const.sub (hAdapt r hr)
  have hqC (ω : Ω) : ContinuousOn (q ω) (Icc a T) := continuousOn_const.sub (hCont ω)
  have hHits (ω : Ω) : {r ∈ Icc a T | 0 ≤ q ω r} = {r ∈ Icc a T | -(δ : ℝ) ≤ -D r ω} := by
    ext r
    simp only [q, mem_setOf_eq, sub_nonneg, neg_le_neg_iff]
  have hSpec (ω : Ω) : τ ω ∈ Icc a T := by
    unfold τ
    rw [hHits ω]
    exact (clampedFirstHit_spec haT (fun _ h => h.1)).1
  have hCap (ω : Ω) (r : ℝ) (hr : r ∈ Icc a (τ ω)) : δ ≤ D r ω := by
    have he : τ ω = clampedFirstHit T {r ∈ Icc a T | (1 : ℝ) ≤ |(0 : ℝ)| ∨ -δ ≤ -D r ω} := by
      unfold τ
      rw [hHits ω]
      congr 1
      ext y
      simp
    have hx := clampedFirstHit_caps (C := fun _ => (0 : ℝ)) (A := fun r => -D r ω)
      (d := 1) (b := -δ) haT continuousOn_const
      (hCont ω).neg (by norm_num)
      (by change -D a ω ≤ -δ; rw [hStart ω]; linarith) r (he ▸ hr)
    exact neg_le_neg_iff.mp hx.2
  refine ⟨τ, isStoppingTime_clampedFirstHit F.filtration haT hqM hqC, hSpec, hCap, ?_⟩
  intro ω hτ
  let H := {r ∈ Icc a T | -δ ≤ -D r ω}
  have hEq : τ ω = clampedFirstHit T H := by unfold τ; rw [hHits ω]
  have hS := clampedFirstHit_spec haT (hits := H) (fun _ h => h.1)
  have hN : H.Nonempty := hS.2.2 (hEq ▸ hτ)
  have hClosed : IsClosed H := by
    exact isClosed_Icc.isClosed_le continuousOn_const (hCont ω).neg
  have hinf : sInf H ∈ H := hClosed.csInf_mem hN ⟨a, fun _ h => h.1.1⟩
  have hInfT : sInf H ≤ T := hinf.1.2
  have hτinf : τ ω = sInf H := by
    rw [hEq, clampedFirstHit, if_pos hN, min_eq_right hInfT]
  exact neg_le_neg_iff.mp (hτinf.symm ▸ hinf.2)

end SBM

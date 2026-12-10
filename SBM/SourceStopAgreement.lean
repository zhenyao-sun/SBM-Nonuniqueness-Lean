import SBM.SelectionSourceStoppingMeasurable

open MeasureTheory Set

namespace SBM

open SelectionSignedSourceMass

/-- A closed threshold set determines the clamped first hit from its
restriction through that hit. -/
theorem clampedFirstHit_congr_through {s T : ℝ} (hsT : s ≤ T)
    {A B : Set ℝ} (hA : A ⊆ Icc s T) (hB : B ⊆ Icc s T) (hclosed : IsClosed A)
    (he : ∀ r ≤ clampedFirstHit T A, r ∈ A ↔ r ∈ B) :
    clampedFirstHit T B = clampedFirstHit T A := by
  let τ := clampedFirstHit T A
  have hτ := clampedFirstHit_spec hsT hA
  have hτB := clampedFirstHit_spec hsT hB
  have hBge (r : ℝ) (hr : r ∈ B) : τ ≤ r := by
    by_contra! hlt
    exact (not_lt_of_ge (hτ.2.1 r ((he r hlt.le).mpr hr))) hlt
  have hlow : τ ≤ clampedFirstHit T B := by
    classical
    by_cases h : B.Nonempty
    · rw [clampedFirstHit, if_pos h]
      exact le_min hτ.1.2 (le_csInf h hBge)
    · rw [clampedFirstHit, if_neg h]
      exact hτ.1.2
  apply le_antisymm _ hlow
  rcases eq_or_lt_of_le hτ.1.2 with ht | ht
  · exact hτB.1.2.trans_eq ht.symm
  · have hAn := hτ.2.2 ht
    have hτmem : τ ∈ A := by
      have hb : BddBelow A := ⟨s, fun _ hr => (hA hr).1⟩
      have hTinf : sInf A ≤ T := by
        obtain ⟨r, hr⟩ := hAn
        exact (csInf_le hb hr).trans (hA hr).2
      have htau : τ = sInf A := by
        rw [show τ = clampedFirstHit T A from rfl, clampedFirstHit, if_pos hAn, min_eq_right hTinf]
      rw [htau]
      exact hclosed.csInf_mem hAn hb
    exact hτB.2.1 τ ((he τ le_rfl).mp hτmem)

/-- Agreeing on the coordinate and accumulated rate up to the original
stopping time preserves the actual two-threshold source stop. -/
theorem sourceStopTime_congr_through {m s D : ℝ} (hm : 0 < m)
    {C C' G G' : ℝ → ℝ} (hC : ContinuousOn C (Icc s (s + m)))
    (hG : IntervalIntegrable G volume s (s + m))
    (he : ∀ v ∈ Icc s (sourceStopTime m s D C G),
      C v = C' v ∧ (∫ r in s..v, G r) = ∫ r in s..v, G' r) :
    sourceStopTime m s D C' G' = sourceStopTime m s D C G := by
  let T := s + m
  let A := {r ∈ Icc s T |
    D * Real.sqrt m ≤ |C r| ∨ D * (m * Real.sqrt m) ≤ ∫ v in s..r, G v}
  let B := {r ∈ Icc s T |
    D * Real.sqrt m ≤ |C' r| ∨ D * (m * Real.sqrt m) ≤ ∫ v in s..r, G' v}
  have hle : s ≤ T := le_add_of_nonneg_right hm.le
  have hG' : ContinuousOn (fun v => ∫ r in s..v, G r) (Icc s T) := by
    change ContinuousOn (fun v => ∫ r in s..v, G r) (Icc s (s + m))
    rw [← uIcc_of_le (le_add_of_nonneg_right hm.le : s ≤ s + m)]
    exact
      intervalIntegral.continuousOn_primitive_interval' hG (left_mem_uIcc (a := s) (b := T))
  have hclosed : IsClosed A := by
    have h₁ : IsClosed ({r ∈ Icc s T | D * Real.sqrt m ≤ |C r|} : Set ℝ) :=
      isClosed_Icc.isClosed_le continuousOn_const hC.abs
    have h₂ : IsClosed ({r ∈ Icc s T | D * (m * Real.sqrt m) ≤ ∫ v in s..r, G v} : Set ℝ) :=
      isClosed_Icc.isClosed_le continuousOn_const hG'
    have hA : A = {r ∈ Icc s T | D * Real.sqrt m ≤ |C r|} ∪
        {r ∈ Icc s T | D * (m * Real.sqrt m) ≤ ∫ v in s..r, G v} := by
      ext r
      exact and_or_left
    rw [hA]
    exact h₁.union h₂
  change clampedFirstHit T B = clampedFirstHit T A
  apply clampedFirstHit_congr_through hle (fun _ h => h.1) (fun _ h => h.1) hclosed
  intro r hr
  by_cases h : r ∈ Icc s T
  · obtain ⟨hCeq, hGeq⟩ := he r ⟨h.1, hr⟩
    change (r ∈ Icc s T ∧ _) ↔ (r ∈ Icc s T ∧ _)
    rw [hCeq, hGeq]
  · change (r ∈ Icc s T ∧ _) ↔ (r ∈ Icc s T ∧ _)
    simp only [h, false_and]

end SBM

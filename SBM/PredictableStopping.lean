import SBM.WalshMartingale
import SBM.SelectionSourceStoppingMeasurable
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Set

namespace SBM

open SelectionSignedSourceMass

/-- A capped first hit of a continuous adapted test is a stopping time.
Only observations by the time being tested enter its crossing event. -/
theorem isStoppingTime_clampedFirstHit {Ω : Type} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ mΩ) {s b : ℝ} (hsb : s ≤ b) {q : Ω → ℝ → ℝ}
    (hm : ∀ t ∈ Icc s b, Measurable[ℱ t] (fun ω => q ω t))
    (hc : ∀ ω, ContinuousOn (q ω) (Icc s b)) :
    IsStoppingTime ℱ (fun ω => clampedFirstHit b
      {v ∈ Icc s b | 0 ≤ q ω v}) := by
  let H (ω : Ω) := {v ∈ Icc s b | 0 ≤ q ω v}
  let τ (ω : Ω) := clampedFirstHit b (H ω)
  have hspec (ω : Ω) := clampedFirstHit_spec hsb (hits := H ω) (fun _ hv => hv.1)
  intro t
  change MeasurableSet[ℱ t] {ω | τ ω ≤ t}
  by_cases ht : b ≤ t
  · rw [show {ω | τ ω ≤ t} = univ from Set.eq_univ_of_forall fun ω => (hspec ω).1.2.trans ht]
    exact MeasurableSet.univ
  by_cases hs : s ≤ t
  · have hincl : Icc s t ⊆ Icc s b := Icc_subset_Icc_right (le_of_not_ge ht)
    have hEq : {ω | τ ω ≤ t} = {ω | ∃ v ∈ Icc s t, 0 ≤ q ω v} := by
      ext ω
      constructor
      · intro h
        have hne := (hspec ω).2.2 (h.trans_lt (lt_of_not_ge ht))
        have hclosed : IsClosed (H ω) := isClosed_Icc.isClosed_le continuousOn_const (hc ω)
        have hcompact : IsCompact (H ω) :=
          isCompact_Icc.of_isClosed_subset hclosed (fun _ hr => hr.1)
        have hmin : sInf (H ω) ∈ H ω := hcompact.sInf_mem hne
        have hτ : τ ω = sInf (H ω) := by
          unfold τ clampedFirstHit
          rw [if_pos hne, min_eq_right hmin.1.2]
        exact ⟨sInf (H ω), ⟨hmin.1.1, hτ ▸ h⟩, hmin.2⟩
      · rintro ⟨v, hv, hq⟩
        exact ((hspec ω).2.1 v ⟨hincl hv, hq⟩).trans hv.2
    rw [hEq]
    letI : MeasurableSpace Ω := ℱ t
    exact SelectionSourceStoppingMeasurable.measurableSet_closed_crossing hs
      (fun v hv => (hm v (hincl hv)).mono (ℱ.mono hv.2) le_rfl)
      (fun ω => (hc ω).mono hincl)
  · rw [show {ω | τ ω ≤ t} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      fun ω h => hs ((hspec ω).1.1.trans h)]
    exact @MeasurableSet.empty Ω (ℱ t)

/-- The stochastic interval through a nonnegative stopping time belongs
to the project's predictable σ-algebra. -/
theorem StochasticBasis.predictable_throughStoppingTime {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (F : StochasticBasis Ω P) {τ : Ω → ℝ}
    (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω) :
    MeasurableSet[F.predictable] {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} := by
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  let A (r : ℚ) := if 0 ≤ (r : ℝ) then futureEvent {ω | τ ω ≤ (r : ℝ)} (r : ℝ) else ∅
  have hA (r : ℚ) : MeasurableSet (A r) := by
    unfold A
    split
    · exact F.predictable_futureEvent _ _ ‹_› (hτ r)
    · exact MeasurableSet.empty
  have he : {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} = (⋃ r : ℚ, A r)ᶜ := by
    ext z
    change z.2.1 ≤ τ z.1 ↔ z ∉ ⋃ r : ℚ, A r
    rw [← not_lt, mem_iUnion]
    apply not_congr
    constructor
    · intro hz
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hz
      exact ⟨r, by
        change z ∈ (if 0 ≤ (r : ℝ) then futureEvent {ω | τ ω ≤ (r : ℝ)} (r : ℝ) else ∅)
        rw [if_pos ((hτ₀ z.1).trans hr.le)]
        exact ⟨hr.le, hr', mem_univ _⟩⟩
    · rintro ⟨r, hr⟩
      unfold A at hr
      split at hr
      · exact hr.1.trans_lt hr.2.1
      · exact (notMem_empty _ hr).elim
  rw [he]
  exact (MeasurableSet.iUnion hA).compl

/-- The two-test source rule is a stopping time when the coordinate and
the accumulated rate are adapted. -/
theorem isStoppingTime_sourceStopTime {Ω : Type} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ mΩ) {s m D : ℝ} (hm : 0 < m) {C G : Ω → ℝ → ℝ}
    (hCm : ∀ v ∈ Icc s (s + m), Measurable[ℱ v] (fun ω => C ω v))
    (hCc : ∀ ω, ContinuousOn (C ω) (Icc s (s + m)))
    (hGm : ∀ v ∈ Icc s (s + m), Measurable[ℱ v] (fun ω => ∫ l in s..v, G ω l))
    (hGi : ∀ ω, IntervalIntegrable (G ω) volume s (s + m)) :
    IsStoppingTime ℱ (fun ω => sourceStopTime m s D (C ω) (G ω)) := by
  have hsb : s ≤ s + m := le_add_of_nonneg_right hm.le
  let q := fun ω v => max (|C ω v| - D * Real.sqrt m)
    ((∫ l in s..v, G ω l) - D * (m * Real.sqrt m))
  have hqm (v : ℝ) (hv : v ∈ Icc s (s + m)) : Measurable[ℱ v] (fun ω => q ω v) := by
    letI : MeasurableSpace Ω := ℱ v
    exact ((hCm v hv).abs.sub measurable_const).max ((hGm v hv).sub measurable_const)
  have hqc (ω : Ω) : ContinuousOn (q ω) (Icc s (s + m)) := by
    have hprim : ContinuousOn (fun v => ∫ l in s..v, G ω l) (Icc s (s + m)) := by
      simpa only [uIcc_of_le hsb] using
        (intervalIntegral.continuousOn_primitive_interval' (hGi ω)
          (left_mem_uIcc (a := s) (b := s + m)))
    exact ((hCc ω).abs.sub continuousOn_const).sup (hprim.sub continuousOn_const)
  convert isStoppingTime_clampedFirstHit ℱ hsb hqm hqc using 1
  funext ω
  unfold sourceStopTime
  congr 1
  ext v
  simp only [mem_setOf_eq, q, le_max_iff, sub_nonneg]

end SBM

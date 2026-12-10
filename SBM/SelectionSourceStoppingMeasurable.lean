import SBM.SelectionSignedSourceMass
import Mathlib.Topology.Instances.Rat

open MeasureTheory Set

namespace SBM.SelectionSourceStoppingMeasurable

open SBM.SelectionSignedSourceMass

/-- The event that a continuous test reaches a closed threshold on a
compact interval is measurable from the deterministic time sections.
Approximation takes place in the threshold as well as in time. -/
theorem measurableSet_closed_crossing {Ω : Type*} [MeasurableSpace Ω]
    {s t : ℝ} (hst : s ≤ t) {q : Ω → ℝ → ℝ}
    (hm : ∀ v ∈ Icc s t, Measurable (fun ω => q ω v))
    (hc : ∀ ω, ContinuousOn (q ω) (Icc s t)) :
    MeasurableSet {ω | ∃ v ∈ Icc s t, 0 ≤ q ω v} := by
  rcases hst.eq_or_lt with heq | hlt
  · subst t
    simpa [Set.Icc_self] using (measurableSet_le measurable_const (hm s ⟨le_rfl, le_rfl⟩) :
      MeasurableSet {ω | (0 : ℝ) ≤ q ω s})
  let S := Set.range (fun a : ℚ => (a : ℝ)) ∩ Ioo s t
  have hdense : Icc s t ⊆ closure S := by
    rw [← closure_Ioo hlt.ne]
    have hr : Dense (Set.range (fun a : ℚ => (a : ℝ))) := Rat.denseRange_cast
    apply closure_minimal _ isClosed_closure
    simpa only [S, inter_comm] using hr.open_subset_closure_inter (isOpen_Ioo (a := s) (b := t))
  have hclose : closure S ⊆ Icc s t :=
    closure_minimal (fun _ h => ⟨h.2.1.le, h.2.2.le⟩) isClosed_Icc
  let A (a p : ℚ) : Set Ω := {ω | (a : ℝ) < 0 → (p : ℝ) ∈ Ioo s t ∧ (a : ℝ) < q ω p}
  have hA (a p : ℚ) : MeasurableSet (A a p) := by
    by_cases ha : (a : ℝ) < 0
    · by_cases hp : (p : ℝ) ∈ Ioo s t
      · simpa only [A, ha, true_implies, hp, true_and] using
          (measurableSet_lt measurable_const (hm p ⟨hp.1.le, hp.2.le⟩) :
            MeasurableSet {ω | (a : ℝ) < q ω p})
      · simp only [A, ha, hp, true_implies, false_and, setOf_false, MeasurableSet.empty]
    · simp only [A, ha, false_implies, setOf_true, MeasurableSet.univ]
  have heq : {ω | ∃ v ∈ Icc s t, 0 ≤ q ω v} = ⋂ a : ℚ, ⋃ p : ℚ, A a p := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨v, hv, hq⟩ a
      by_cases ha : (a : ℝ) < 0
      · by_contra hn
        have hlim : q ω v ≤ (a : ℝ) := le_on_closure (fun u hu => by
          obtain ⟨⟨p, rfl⟩, hp⟩ := hu
          exact le_of_not_gt (fun hgt => hn ⟨p, fun _ => ⟨hp, hgt⟩⟩))
            ((hc ω).mono hclose) continuousOn_const (hdense hv)
        exact (not_le_of_gt ha) (hq.trans hlim)
      · exact ⟨0, fun h => (ha h).elim⟩
    · intro h
      obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le) (hc ω)
      refine ⟨v, hv, ?_⟩
      by_contra hn
      obtain ⟨a, hqa, ha⟩ := exists_rat_btwn (lt_of_not_ge hn)
      obtain ⟨p, hp⟩ := h a
      obtain ⟨hpst, hap⟩ := hp ha
      exact (not_lt_of_ge (hmax (show (p : ℝ) ∈ Icc s t from ⟨hpst.1.le, hpst.2.le⟩)))
        (hqa.trans hap)
  rw [heq]
  exact MeasurableSet.iInter (fun a => MeasurableSet.iUnion (hA a))

/-- Measurability of the clamped first hit, including hits that merely
touch the threshold. The closed hitting set attains its infimum. -/
theorem measurable_clampedFirstHit {Ω : Type*} [MeasurableSpace Ω]
    {s b : ℝ} (hsb : s ≤ b) {q : Ω → ℝ → ℝ}
    (hm : ∀ v ∈ Icc s b, Measurable (fun ω => q ω v))
    (hc : ∀ ω, ContinuousOn (q ω) (Icc s b)) :
    Measurable (fun ω => clampedFirstHit b {v ∈ Icc s b | 0 ≤ q ω v}) := by
  let hits := fun ω => {v ∈ Icc s b | 0 ≤ q ω v}
  let τ := fun ω => clampedFirstHit b (hits ω)
  have hs (ω : Ω) := clampedFirstHit_spec hsb (hits := hits ω) (fun _ hv => hv.1)
  change Measurable τ
  apply measurable_of_Iic
  intro v
  by_cases hvb : b ≤ v
  · have he : τ ⁻¹' Iic v = univ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (hs ω).1.2.trans hvb
    rw [he]
    exact MeasurableSet.univ
  · by_cases hsv : s ≤ v
    · have hsub : Icc s v ⊆ Icc s b := Icc_subset_Icc_right (le_of_not_ge hvb)
      have he : τ ⁻¹' Iic v = {ω | ∃ l ∈ Icc s v, 0 ≤ q ω l} := by
        ext ω
        change τ ω ≤ v ↔ _
        constructor
        · intro h
          have ht : τ ω < b := h.trans_lt (lt_of_not_ge hvb)
          have hne := (hs ω).2.2 ht
          have hclosed : IsClosed (hits ω) := isClosed_Icc.isClosed_le continuousOn_const (hc ω)
          have hcompact : IsCompact (hits ω) :=
            isCompact_Icc.of_isClosed_subset hclosed (fun _ hl => hl.1)
          have hmin : sInf (hits ω) ∈ hits ω := hcompact.sInf_mem hne
          have hτ : τ ω = sInf (hits ω) := by
            unfold τ clampedFirstHit
            rw [if_pos hne, min_eq_right hmin.1.2]
          exact ⟨sInf (hits ω), ⟨hmin.1.1, hτ ▸ h⟩, hmin.2⟩
        · rintro ⟨l, hl, hq⟩
          exact ((hs ω).2.1 l ⟨hsub hl, hq⟩).trans hl.2
      rw [he]
      exact measurableSet_closed_crossing hsv (fun l hl => hm l (hsub hl)) (fun ω => (hc ω).mono hsub)
    · have he : τ ⁻¹' Iic v = ∅ := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        exact fun h => hsv ((hs ω).1.1.trans h)
      rw [he]
      exact MeasurableSet.empty

/-- The actual two-test source stopping rule is measurable from the
Brownian sections and the jointly measurable, interval-integrable rate. -/
theorem measurable_sourceStopTime {Ω : Type*} [MeasurableSpace Ω]
    {s m D : ℝ} (hm : 0 < m) {C G : Ω → ℝ → ℝ}
    (hCm : ∀ v ∈ Icc s (s + m), Measurable (fun ω => C ω v))
    (hCc : ∀ ω, ContinuousOn (C ω) (Icc s (s + m)))
    (hGm : Measurable (Function.uncurry G))
    (hGi : ∀ ω, IntervalIntegrable (G ω) volume s (s + m)) :
    Measurable (fun ω => sourceStopTime m s D (C ω) (G ω)) := by
  have hsb : s ≤ s + m := le_add_of_nonneg_right hm.le
  let q := fun ω v => max (|C ω v| - D * Real.sqrt m)
    ((∫ l in s..v, G ω l) - D * (m * Real.sqrt m))
  have hqm (v : ℝ) (hv : v ∈ Icc s (s + m)) : Measurable (fun ω => q ω v) := by
    have hprim : Measurable (fun ω => ∫ l in s..v, G ω l) := by
      simp only [intervalIntegral.integral_of_le hv.1]
      exact (hGm.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc s v))).measurable
    have hb : Measurable (fun ω => |C ω v| - D * Real.sqrt m) :=
      (continuous_abs.measurable.comp (hCm v hv)).sub measurable_const
    exact hb.max (hprim.sub measurable_const)
  have hqc (ω : Ω) : ContinuousOn (q ω) (Icc s (s + m)) := by
    have hprim : ContinuousOn (fun v => ∫ l in s..v, G ω l) (Icc s (s + m)) := by
      simpa only [uIcc_of_le hsb] using
        (intervalIntegral.continuousOn_primitive_interval' (hGi ω)
          (left_mem_uIcc (a := s) (b := s + m)))
    have hb : ContinuousOn (fun v => |C ω v| - D * Real.sqrt m) (Icc s (s + m)) :=
      (hCc ω).abs.sub continuousOn_const
    exact hb.sup (hprim.sub continuousOn_const)
  convert measurable_clampedFirstHit hsb hqm hqc using 1
  funext ω
  unfold sourceStopTime
  congr 1
  ext v
  simp only [mem_setOf_eq, q, le_max_iff, sub_nonneg]

end SBM.SelectionSourceStoppingMeasurable

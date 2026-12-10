import SBM.FrozenGapDensityStop
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Function MeasureTheory ProbabilityTheory Set
open SBM.SelectionSignedSourceMass

namespace SBM

/-- Stop the actual selected mass when it reaches the moving growth
floor. The same stop works for every later response test. -/
theorem exists_selected_moving_mass_stop
    {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ mΩ)
    {a T m c q : ℝ} (haT : a ≤ T) (hm : 0 < m)
    {M : ℝ → Ω → ℝ}
    (hMm : ∀ r ∈ Icc a T, Measurable[F r] (M r))
    (hMc : ∀ ω, ContinuousOn (fun r => M r ω) (Icc a T))
    {E : Set Ω} (hE : MeasurableSet[F a] E)
    (hInit : ∀ ω ∈ E, c * m ^ q ≤ M a ω) :
    ∃ τ : Ω → ℝ, IsStoppingTime F τ ∧ (∀ ω, τ ω ∈ Icc a T) ∧
      (∀ ω ∈ E, ∀ r ∈ Icc a (τ ω), c * (m + (r - a)) ^ q ≤ M r ω) ∧
      (∀ ω, τ ω < T → ω ∈ E ∧ M (τ ω) ω ≤ c * (m + (τ ω - a)) ^ q) ∧
      (∀ ω ∈ E, ∀ t ∈ Ico a T, t < τ ω ↔ ∀ r ∈ Icc a t, c * (m + (r-a))^q < M r ω) := by
  classical
  let b (r : ℝ) := c * (m + (r - a)) ^ q
  let g (ω : Ω) (r : ℝ) := if ω ∈ E then b r - M r ω else -1
  let τ (ω : Ω) := clampedFirstHit T {r ∈ Icc a T | 0 ≤ g ω r}
  have hb : ContinuousOn b (Icc a T) := by
    intro t ht
    refine continuousAt_const.continuousWithinAt.mul
      (((Real.continuousAt_rpow_const _ q (Or.inl (by linarith [ht.1]))).comp ?_).continuousWithinAt)
    fun_prop
  have hgm (r : ℝ) (hr : r ∈ Icc a T) : Measurable[F r] (fun ω => g ω r) := by
    letI : MeasurableSpace Ω := F r
    exact Measurable.ite (F.mono hr.1 _ hE) ((measurable_const (a := b r)).sub (hMm r hr))
      (measurable_const (a := (-1 : ℝ)))
  have hgc (ω : Ω) : ContinuousOn (g ω) (Icc a T) := by
    by_cases hω : ω ∈ E
    · simpa only [g, if_pos hω] using hb.sub (hMc ω)
    · simpa only [g, if_neg hω] using continuousOn_const
  have hga (ω : Ω) : g ω a ≤ 0 := by
    by_cases hω : ω ∈ E
    · simpa only [g, if_pos hω, b, sub_self, add_zero, sub_nonpos] using hInit ω hω
    · simp [g, hω]
  have hSpec (ω : Ω) := clampedFirstHit_spec haT
    (hits := {r ∈ Icc a T | 0 ≤ g ω r}) (fun _ h => h.1)
  have hHit (ω : Ω) (hω : τ ω < T) : ω ∈ E ∧ M (τ ω) ω ≤ b (τ ω) := by
    let H := {r ∈ Icc a T | 0 ≤ g ω r}
    have hNE : H.Nonempty := (hSpec ω).2.2 hω
    have hClosed : IsClosed H := isClosed_Icc.isClosed_le continuousOn_const (hgc ω)
    have hinf : sInf H ∈ H := hClosed.csInf_mem hNE ⟨a, fun _ h => h.1.1⟩
    have hτinf : τ ω = sInf H := by
      change clampedFirstHit T H = sInf H
      rw [clampedFirstHit, if_pos hNE, min_eq_right hinf.1.2]
    have hAt : 0 ≤ g ω (τ ω) := hτinf.symm ▸ hinf.2
    have hωE : ω ∈ E := by
      by_contra! hh
      have he : (0 : ℝ) ≤ -1 := by simpa only [g, if_neg hh] using hAt
      linarith
    exact ⟨hωE, sub_nonneg.mp (by simpa only [g, if_pos hωE] using hAt)⟩
  refine ⟨τ, isStoppingTime_clampedFirstHit F haT hgm hgc, fun ω => (hSpec ω).1, ?_, hHit, ?_⟩
  · intro ω hω r hr
    have he : τ ω = clampedFirstHit T {r ∈ Icc a T | (1 : ℝ) ≤ |(0 : ℝ)| ∨ 0 ≤ g ω r} := by
      unfold τ
      congr 1
      ext u
      norm_num
    have hCap := clampedFirstHit_caps (C := fun _ => (0 : ℝ)) (A := g ω)
      (d := 1) (b := 0) haT continuousOn_const (hgc ω) (by norm_num) (hga ω) r (he ▸ hr)
    exact sub_nonpos.mp (by simpa only [g, if_pos hω] using hCap.2)
  · intro ω hω t ht
    constructor
    · intro hlt r hr
      apply lt_of_not_ge
      intro hn
      have hMem : r ∈ {r ∈ Icc a T | 0 ≤ g ω r} :=
        ⟨⟨hr.1, hr.2.trans ht.2.le⟩, by simpa only [g, if_pos hω] using sub_nonneg.mpr hn⟩
      exact (hr.2.trans_lt hlt).not_ge ((hSpec ω).2.1 r hMem)
    · intro hAbove
      by_contra! hle
      exact (hAbove (τ ω) ⟨(hSpec ω).1.1,hle⟩).not_ge (hHit ω (hle.trans_lt ht.2)).2

/-- A stronger mass envelope prevents any moving-floor stop before
the horizon, and pays at most its failure probability under any law. -/
theorem moving_mass_stop_bad_le {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    {a T m c c' q : ℝ} (hm : 0 < m) (hcc' : c < c')
    (M : ℝ → Ω → ℝ) (τ : Ω → ℝ)
    (hτ : ∀ ω, τ ω ∈ Icc a T)
    (hHit : ∀ ω, τ ω < T → M (τ ω) ω ≤ c * (m + (τ ω - a)) ^ q) :
    Q {ω | τ ω < T} ≤ Q {ω | ∃ r ∈ Icc a T, M r ω < c' * (m + (r - a)) ^ q} := by
  apply measure_mono
  intro ω hω
  have hp : 0 < (m + (τ ω - a)) ^ q :=
    Real.rpow_pos_of_pos (by linarith [(hτ ω).1]) _
  exact ⟨τ ω, hτ ω, (hHit ω hω).trans_lt (mul_lt_mul_of_pos_right hcc' hp)⟩

end SBM

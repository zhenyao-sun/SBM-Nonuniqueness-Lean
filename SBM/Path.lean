import SBM.Separation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Order.Archimedean

open MeasureTheory Set

namespace SBM

/-- Continuity for the weighted seminorms implies joint continuity in
space and nonnegative time. -/
theorem TemperedPath.continuousOn {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) :
    ContinuousOn (fun p : SpaceTime => v p.1 p.2) (Ici (0 : ℝ) ×ˢ univ) := by
  rintro ⟨t, x⟩ hp
  have ht : 0 ≤ t := hp.1
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C := Real.exp (|x| + 1)
  have hC : 0 < C := Real.exp_pos _
  obtain ⟨δ, hδ, htime⟩ :=
    hv.2.2 t ht 1 zero_lt_one (ε / (2 * C)) (by positivity)
  have hxcont := Metric.continuousAt_iff.mp ((hv.1 t ht).continuousAt (x := x))
  obtain ⟨ρ, hρ, hspace⟩ := hxcont (ε / 2) (by positivity)
  refine ⟨min 1 (min δ ρ), lt_min zero_lt_one (lt_min hδ hρ), ?_⟩
  rintro ⟨s, y⟩ hq hd
  have hs : 0 ≤ s := hq.1
  rw [Prod.dist_eq, max_lt_iff] at hd
  have hst : |s - t| < δ := by
    rw [← Real.dist_eq]
    exact hd.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyx : |y - x| < 1 := by
    rw [← Real.dist_eq]
    exact hd.2.trans_le (min_le_left _ _)
  have hy : |y| ≤ |x| + 1 := by
    have h := abs_add_le (y - x) x
    rw [sub_add_cancel] at h
    linarith
  have hE : Real.exp |y| ≤ C := Real.exp_le_exp.mpr hy
  have hweighted := htime s hs hst y
  have habs : |v s y - v t y| ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hweighted (Real.exp_nonneg |y|)
    simp only [weight, neg_mul, one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul] at hmul
    calc
      _ ≤ Real.exp |y| * (ε / (2 * C)) := hmul
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_right hE (by positivity)
      _ = ε / 2 := by field_simp
  have hsp := hspace (hd.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  calc
    dist (v s y) (v t x) ≤ dist (v s y) (v t y) + dist (v t y) (v t x) :=
      dist_triangle _ _ _
    _ < ε := by
      rw [Real.dist_eq (v s y) (v t y)]
      linarith

/-- The local squared distance is the integral of a continuous function on
a compact rectangle, so no infinite-integral convention affects it. -/
theorem TemperedPath.integrableOn_squaredDifference {u v : ℝ → ℝ → ℝ}
    (hu : TemperedPath u) (hv : TemperedPath v) :
    IntegrableOn (fun p : SpaceTime => (u p.1 p.2 - v p.1 p.2) ^ 2)
      (Icc (1 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) := by
  have hsubset : Icc (1 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 ⊆ Ici (0 : ℝ) ×ˢ univ :=
    fun _ hp => ⟨zero_le_one.trans hp.1.1, mem_univ _⟩
  exact (((hu.continuousOn.sub hv.continuousOn).pow 2).mono hsubset).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- For tempered random fields a single countable grid determines
indistinguishability. The grid uses positive rational times. -/
theorem indistinguishable_iff_ae_eq_rat {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {u v : Field Ω}
    (hu : ∀ᵐ ω ∂P, TemperedPath (u ω))
    (hv : ∀ᵐ ω ∂P, TemperedPath (v ω)) :
    Indistinguishable P u v ↔
      ∀ (r : {q : ℚ // 0 < q}) (q : ℚ), ∀ᵐ ω ∂P, u ω r.val q = v ω r.val q := by
  constructor
  · intro heq r q
    filter_upwards [heq] with ω hω
    exact hω _ (by exact_mod_cast r.property.le) _
  · intro hrat
    have hall : ∀ᵐ ω ∂P, ∀ (r : {q : ℚ // 0 < q}) (q : ℚ),
        u ω r.val q = v ω r.val q :=
      ae_all_iff.mpr fun r => ae_all_iff.mpr (hrat r)
    let S : Set ℝ := range (fun r : {q : ℚ // 0 < q} => (r.val : ℝ))
    have hS : S ⊆ Ici (0 : ℝ) := by
      rintro _ ⟨r, rfl⟩
      change (0 : ℝ) ≤ r.val
      exact_mod_cast r.property.le
    have hclosure : Ici (0 : ℝ) ⊆ closure S := by
      intro t ht
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, htr, hrt⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
      have hr : (0 : ℚ) < r := by
        exact_mod_cast (show (0 : ℝ) < (r : ℝ) from ht.trans_lt htr)
      refine ⟨r, ⟨⟨r, hr⟩, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htr.le)]
      linarith
    filter_upwards [hu, hv, hall] with ω huω hvω hω
    intro t ht x
    have hspace (r : {q : ℚ // 0 < q}) :
        u ω r.val x = v ω r.val x := by
      have hr : (0 : ℝ) ≤ r.val := by exact_mod_cast r.property.le
      have heq : EqOn (u ω r.val) (v ω r.val) (range ((↑) : ℚ → ℝ)) := by
        rintro _ ⟨q, rfl⟩
        exact hω r q
      exact heq.closure (huω.1 _ hr) (hvω.1 _ hr) (Rat.denseRange_cast x)
    have heq : EqOn (fun s : ℝ => u ω s x) (fun s : ℝ => v ω s x) S := by
      rintro _ ⟨r, rfl⟩
      exact hspace r
    have hcomp : MapsTo (fun s : ℝ => (s, x)) (Ici 0) (Ici 0 ×ˢ (univ : Set ℝ)) :=
      fun _ hs => ⟨hs, mem_univ _⟩
    have hcon : ContinuousOn (fun s : ℝ => (s, x)) (Ici 0) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact heq.of_subset_closure (huω.continuousOn.comp hcon hcomp)
      (hvω.continuousOn.comp hcon hcomp) hS hclosure ht

end SBM

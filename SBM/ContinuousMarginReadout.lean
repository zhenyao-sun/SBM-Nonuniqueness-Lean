import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Filter Set TopologicalSpace

namespace SBM

noncomputable def marginGrid (i : ℕ) : Icc (0 : ℝ) 1 :=
  letI : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  denseSeq _ i

theorem denseRange_marginGrid : DenseRange marginGrid := by
  letI : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  exact denseRange_denseSeq _

/-- A continuous path is strictly above zero on the whole compact
interval if its countable affine observations share a positive margin. -/
theorem continuous_margin_iff {a t : ℝ} (hat : a ≤ t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a t)) :
    (∀ r ∈ Icc a t, 0 < g r) ↔
      ∃ n : ℕ, ∀ i : ℕ, (1 : ℝ)/((n : ℝ)+1) ≤ g (a+(t-a)*(marginGrid i : ℝ)) := by
  have hMap (x : Icc (0 : ℝ) 1) : a+(t-a)*(x : ℝ) ∈ Icc a t := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hat) x.2.1)
    · linarith [mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.mpr hat)]
  constructor
  · intro hPos
    obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,⟨le_rfl,hat⟩⟩ hg
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (hPos r hr)
    exact ⟨n,fun i => hn.le.trans (hmin (hMap (marginGrid i)))⟩
  · rintro ⟨n,hn⟩ r hr
    let v (u : Icc (0 : ℝ) 1) : Icc a t := ⟨a+(t-a)*(u : ℝ),hMap u⟩
    have hv : Continuous v := (continuous_const.add
      (continuous_const.mul continuous_subtype_val)).subtype_mk _
    have hComp : Continuous (fun x : Icc (0 : ℝ) 1 => g (a+(t-a)*(x : ℝ))) :=
      (continuousOn_iff_continuous_restrict.mp hg).comp hv
    let C : Set (Icc (0 : ℝ) 1) := {x | (1 : ℝ)/((n : ℝ)+1) ≤ g (a+(t-a)*(x : ℝ))}
    have hC : IsClosed C := isClosed_le continuous_const hComp
    have hIn : ∀ x : Icc (0 : ℝ) 1, x ∈ C := by
      intro x
      have hSub : range marginGrid ⊆ C := by
        rintro _ ⟨i,rfl⟩
        exact hn i
      exact closure_minimal hSub hC (denseRange_marginGrid x)
    have hN : 0 < (1 : ℝ)/((n : ℝ)+1) := by positivity
    rcases lt_or_eq_of_le hat with hlt | he
    · let u : Icc (0 : ℝ) 1 := ⟨(r-a)/(t-a), div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hat),
        (div_le_iff₀ (sub_pos.mpr hlt)).2 (by linarith [hr.2])⟩
      have heq : a+(t-a)*(u : ℝ) = r := by
        change a+(t-a)*((r-a)/(t-a)) = r
        field_simp [ne_of_gt (sub_pos.mpr hlt)]
        ring
      have hh := hIn u
      change _ ≤ g (a+(t-a)*(u : ℝ)) at hh
      exact hN.trans_le (heq ▸ hh)
    · have hR : r = a := le_antisymm (hr.2.trans_eq he.symm) hr.1
      subst r
      apply hN.trans_le
      simpa only [← he, sub_self, zero_mul, add_zero] using hn 0

end SBM

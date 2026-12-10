import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact

open Set Filter Topology SignType
open scoped Convex

namespace SBM

private theorem secondDeriv_nonpos_at_localMax {f : ℝ → ℝ} {x : ℝ}
    (hMax : IsLocalMax f x) (hDiff : Differentiable ℝ f) :
    deriv (deriv f) x ≤ 0 := by
  by_contra hn
  have hP : 0 < deriv (deriv f) x := lt_of_not_ge hn
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ :=
    (eventually_nhdsWithin_sign_eq_of_deriv_pos hP hMax.deriv_eq_zero).exists_Ioo_subset
  have hMax' : ∀ᶠ y in 𝓝 x, f y ≤ f x := hMax
  obtain ⟨c, d, ⟨hc, hd⟩, hm⟩ := hMax'.exists_Ioo_subset
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hb hd)
  obtain ⟨r, hr, hder⟩ := exists_deriv_eq_slope f hxy hDiff.continuous.continuousOn hDiff.differentiableOn
  have hsign := hs (show r ∈ Ioo a b from ⟨ha.trans hr.1, hr.2.trans (hy.trans_le (min_le_left _ _))⟩)
  have hp : 0 < deriv f r := sign_eq_one_iff.mp (hsign.trans (sign_pos (sub_pos.mpr hr.1)))
  have hle : f y ≤ f x := hm ⟨hc.trans hxy, hy.trans_le (min_le_right _ _)⟩
  rw [hder] at hp
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hxy.le))) hp

/-- A field with nonpositive boundary values stays nonpositive if it
is a strict heat subsolution at each positive interior value. -/
theorem heatSubsolution_nonpos_on_rectangle_of_pos
    (v : ℝ → ℝ → ℝ) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc 0 T ×ˢ Icc (-R) R))
    (hSpace : ∀ t ∈ Icc 0 T, Differentiable ℝ (v t))
    (hTime : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-R) R, 0 < v t x →
      ∃ d, HasDerivWithinAt (fun s => v s x) d (Icc 0 T) t ∧ d < deriv (deriv (v t)) x / 2)
    (hInit : ∀ x ∈ Icc (-R) R, v 0 x ≤ 0)
    (hBoundary : ∀ t ∈ Icc 0 T, v t (-R) ≤ 0 ∧ v t R ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-R) R, v t x ≤ 0 := by
  obtain ⟨p, hp, hMax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show (Icc 0 T ×ˢ Icc (-R) R).Nonempty from ⟨(0, -R), ⟨le_rfl, hT⟩, ⟨le_rfl, by linarith⟩⟩) hCont
  suffices hz : v p.1 p.2 ≤ 0 from fun t ht x hx => (hMax (show (t, x) ∈ Icc 0 T ×ˢ Icc (-R) R from ⟨ht, hx⟩)).trans hz
  by_contra hn
  have hv : 0 < v p.1 p.2 := lt_of_not_ge hn
  have ht : 0 < p.1 := by
    rcases hp.1.1.eq_or_lt with he | h
    · exact ((not_lt_of_ge (he ▸ hInit p.2 hp.2)) hv).elim
    · exact h
  have hx : p.2 ∈ Ioo (-R) R := by
    constructor
    · rcases hp.2.1.eq_or_lt with he | h
      · exact ((not_lt_of_ge (he ▸ (hBoundary p.1 hp.1).1)) hv).elim
      · exact h
    · rcases hp.2.2.eq_or_lt with he | h
      · exact ((not_lt_of_ge (he.symm ▸ (hBoundary p.1 hp.1).2)) hv).elim
      · exact h
  have hSX : IsMaxOn (v p.1) (Icc (-R) R) p.2 :=
    fun y hy => hMax (show (p.1, y) ∈ Icc 0 T ×ˢ Icc (-R) R from ⟨hp.1, hy⟩)
  have hd₂ := secondDeriv_nonpos_at_localMax (hSX.isLocalMax (Icc_mem_nhds hx.1 hx.2)) (hSpace p.1 hp.1)
  have hTX : IsMaxOn (fun s => v s p.2) (Icc 0 T) p.1 :=
    fun s hs => hMax (show (s, p.2) ∈ Icc 0 T ×ˢ Icc (-R) R from ⟨hs, hp.2⟩)
  obtain ⟨d, hd, hlt⟩ := hTime p.1 ⟨ht, hp.1.2⟩ p.2 hx hv
  have hSeg : [p.1 -[ℝ] p.1 + (-p.1)] ⊆ Icc 0 T := by
    rw [add_neg_cancel]
    exact (convex_Icc 0 T).segment_subset hp.1 ⟨le_rfl, hT⟩
  have htan : -p.1 ∈ posTangentConeAt (Icc 0 T) p.1 := mem_posTangentConeAt_of_segment_subset hSeg
  have hder := hTX.localize.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt htan
  change (-p.1) * d ≤ 0 at hder
  have hd₀ : 0 ≤ d := by nlinarith
  linarith

/-- A strict heat subsolution is bounded above by its initial and
lateral boundary values on a compact time-space rectangle. -/
theorem heatSubsolution_nonpos_on_rectangle
    (v : ℝ → ℝ → ℝ) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc 0 T ×ˢ Icc (-R) R))
    (hSpace : ∀ t ∈ Icc 0 T, Differentiable ℝ (v t))
    (hTime : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-R) R,
      ∃ d, HasDerivWithinAt (fun s => v s x) d (Icc 0 T) t ∧ d < deriv (deriv (v t)) x / 2)
    (hInit : ∀ x ∈ Icc (-R) R, v 0 x ≤ 0)
    (hBoundary : ∀ t ∈ Icc 0 T, v t (-R) ≤ 0 ∧ v t R ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-R) R, v t x ≤ 0 :=
  heatSubsolution_nonpos_on_rectangle_of_pos v hT hR hCont hSpace
    (fun t ht x hx _ => hTime t ht x hx) hInit hBoundary

/-- Zero initial data determine the bounded classical solution of
the heat equation on the full real line. -/
theorem bounded_classicalHeat_eq_zero
    (u : ℝ → ℝ → ℝ) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hSpace : ∀ t ∈ Icc 0 T, Differentiable ℝ (u t) ∧ Differentiable ℝ (deriv (u t)))
    (hTime : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivWithinAt (fun s => u s x) (deriv (deriv (u t)) x / 2) (Icc 0 T) t)
    (hBound : ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M)
    (hInit : ∀ x, u 0 x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = 0 := by
  have hup (z : ℝ → ℝ → ℝ)
      (hc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2) (Icc 0 T ×ˢ (univ : Set ℝ)))
      (hs : ∀ t ∈ Icc 0 T, Differentiable ℝ (z t) ∧ Differentiable ℝ (deriv (z t)))
      (hd : ∀ t ∈ Ioc 0 T, ∀ x,
        HasDerivWithinAt (fun s => z s x) (deriv (deriv (z t)) x / 2) (Icc 0 T) t)
      (hb : ∀ t ∈ Icc 0 T, ∀ x, |z t x| ≤ M)
      (h₀ : ∀ x, z 0 x = 0) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : z t x ≤ 0 := by
    by_contra hn
    have hpos : 0 < z t x := lt_of_not_ge hn
    let A := 1 + x ^ 2 + 2 * t
    have hA : 0 < A := by dsimp [A]; linarith [sq_nonneg x, ht.1]
    let ε := z t x / (2 * A)
    have hε : 0 < ε := div_pos hpos (by linarith)
    let R := max |x| (M / ε + 1)
    have hR₀ : 0 ≤ M / ε := div_nonneg hM hε.le
    have hR : 0 ≤ R := (abs_nonneg x).trans (le_max_left _ _)
    have hxR : x ∈ Icc (-R) R := abs_le.mp (le_max_left _ _)
    have hRM : M ≤ ε * R ^ 2 := by
      have hh := le_max_right |x| (M / ε + 1)
      have hR₁ : 1 ≤ R := by linarith
      have h₁ : M / ε ≤ R ^ 2 := by nlinarith
      simpa only [div_mul_cancel₀ _ hε.ne', mul_comm ε] using mul_le_mul_of_nonneg_right h₁ hε.le
    let v (s y : ℝ) := z s y - ε * (1 + y ^ 2 + 2 * s)
    have hvC : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc 0 T ×ˢ Icc (-R) R) :=
      (hc.mono (prod_mono_right (subset_univ _))).sub (by fun_prop)
    have hp (s y : ℝ) : HasDerivAt (fun y : ℝ => ε * (1 + y ^ 2 + 2 * s)) (ε * (2 * y)) y := by
      convert ((((hasDerivAt_id y).pow 2).const_add 1).add_const (2 * s)).const_mul ε using 1; simp
    have hsp (s : ℝ) (h : s ∈ Icc 0 T) (y : ℝ) :
        deriv (v s) y = deriv (z s) y - ε * (2 * y) :=
      (((hs s h).1 y).hasDerivAt.sub (hp s y)).deriv
    have hvS (s : ℝ) (h : s ∈ Icc 0 T) : Differentiable ℝ (v s) :=
      fun y => (((hs s h).1 y).hasDerivAt.sub (hp s y)).differentiableAt
    have hvT (s : ℝ) (h : s ∈ Ioc 0 T) (y : ℝ) (_ : y ∈ Ioo (-R) R) :
        ∃ d, HasDerivWithinAt (fun a => v a y) d (Icc 0 T) s ∧
          d < deriv (deriv (v s)) y / 2 := by
      have hdTime : HasDerivAt (fun a : ℝ => ε * (1 + y ^ 2 + 2 * a)) (ε * 2) s := by
        convert (((hasDerivAt_id s).const_mul 2).const_add (1 + y ^ 2)).const_mul ε using 1; simp
      have hSpaceD : HasDerivAt (fun y' : ℝ => ε * (2 * y')) (ε * 2) y := by
        convert ((hasDerivAt_id y).const_mul 2).const_mul ε using 1; simp
      have hdSpace := (((hs s ⟨h.1.le, h.2⟩).2 y).hasDerivAt.sub hSpaceD).deriv
      have hh : deriv (v s) = deriv (z s) - (fun y' => ε * (2 * y')) :=
        funext (hsp s ⟨h.1.le, h.2⟩)
      rw [hh, hdSpace]
      exact ⟨_, (hd s h y).sub hdTime.hasDerivWithinAt, by linarith⟩
    have hz := heatSubsolution_nonpos_on_rectangle v hT hR hvC hvS hvT
      (fun y _ => by dsimp [v]; rw [h₀]; nlinarith [sq_nonneg y])
      (fun s h => by
        have ha := (le_abs_self (z s (-R))).trans (hb s h (-R))
        have hc := (le_abs_self (z s R)).trans (hb s h R)
        constructor <;> dsimp [v] <;> nlinarith [mul_nonneg hε.le h.1]) t ht x hxR
    have he : ε * A = z t x / 2 := by
      dsimp [ε]
      field_simp [hA.ne']
    change z t x - ε * A ≤ 0 at hz
    rw [he] at hz
    linarith
  intro t ht x
  apply le_antisymm (hup u hCont hSpace hTime hBound hInit t ht x)
  have hneg := hup (fun t x => -u t x) hCont.neg
    (fun s hs => by
      change Differentiable ℝ (-u s) ∧ Differentiable ℝ (deriv (-u s))
      rw [deriv.neg']
      exact ⟨(hSpace s hs).1.neg, (hSpace s hs).2.neg⟩)
    (fun s hs y => by
      change HasDerivWithinAt (-(fun s => u s y)) (deriv (deriv (-u s)) y / 2) (Icc 0 T) s
      rw [show deriv (-u s) = -(deriv (u s)) from deriv.neg', deriv.neg, neg_div]
      exact (hTime s hs y).neg)
    (fun s hs y => by simpa only [abs_neg] using hBound s hs y) (fun y => by simp [hInit y]) t ht x
  exact neg_nonpos.mp hneg

end SBM

import SBM.KilledHeatComparison

open MeasureTheory Set

namespace SBM

/-- Bounded nonnegative mild solutions with the same datum agree at every
point of the slab. -/
theorem quadraticAbsorption_eqOn {f : ℝ → ℝ} (hf : Measurable f)
    {u v : ℝ × ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    {a T M R : ℝ} (haT : a ≤ T) (hR : 0 < R) (hM : ∀ y, |f y| ≤ M)
    (hBu : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p ∈ Icc 0 R)
    (hBv : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), v p ∈ Icc 0 R)
    (hU : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u a p.1 p.2)
    (hV : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), v p = quadraticAbsorptionMap f v a p.1 p.2) :
    EqOn u v (Icc a T ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have hc := abs_quadraticAbsorption_sub_le_heatFlow hf hf hu hv haT hR hM hM hBu hBv hU hV
    p.1 hp.1 p.2
  simp only [sub_self, abs_zero, heatFlow_const] at hc
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hc (abs_nonneg _)))

/-- Global pointwise mild solution for nonnegative bounded measurable data,
assembled from the consistent finite-slab solutions. -/
theorem exists_quadraticAbsorption_nonneg_global {f : ℝ → ℝ} (hf : Measurable f)
    {a M : ℝ} (hM : ∀ y, f y ∈ Icc 0 M) :
    ∃ u : ℝ × ℝ → ℝ, Measurable u ∧
      ∀ p ∈ Ici a ×ˢ (univ : Set ℝ),
        u p ∈ Icc 0 M ∧ u p = quadraticAbsorptionMap f u a p.1 p.2 := by
  let I (n : ℕ) := Icc a (a + (n : ℝ)) ×ˢ (univ : Set ℝ)
  have hseq (n : ℕ) := exists_quadraticAbsorption_nonneg_finite hf (a := a) (T := a + (n : ℝ)) hM
  choose V hVm hV using hseq
  have hMabs (x : ℝ) : |f x| ≤ M := by
    rw [abs_of_nonneg (hM x).1]
    exact (hM x).2
  have hle {n m : ℕ} (hnm : n ≤ m) : I n ⊆ I m := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans (add_le_add_left (by exact_mod_cast hnm) a)⟩, hp.2⟩
  have hcompat (n m : ℕ) (hnm : n ≤ m) : EqOn (V n) (V m) (I n) := by
    apply quadraticAbsorption_eqOn hf (hVm n) (hVm m) (le_add_of_nonneg_right (Nat.cast_nonneg n))
      (R := max 1 M) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hMabs
    · intro p hp
      exact ⟨(hV n p hp).1.1, (hV n p hp).1.2.trans (le_max_right _ _)⟩
    · intro p hp
      exact ⟨(hV m p (hle hnm hp)).1.1, (hV m p (hle hnm hp)).1.2.trans (le_max_right _ _)⟩
    · exact fun p hp => (hV n p hp).2
    · exact fun p hp => (hV m p (hle hnm hp)).2
  have hN (p : ℝ × ℝ) : ∃ n : ℕ, p.1 ≤ a + (n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (p.1 - a)
    exact ⟨n, by linarith⟩
  classical
  let n (p : ℝ × ℝ) := Nat.find (hN p)
  let u : ℝ × ℝ → ℝ := fun p => V (n p) p
  have hu : Measurable u := Measurable.find hVm
    (fun _ => measurableSet_le measurable_fst measurable_const) hN
  have hindex (p : ℝ × ℝ) : p.1 ≤ a + (n p : ℝ) := Nat.find_spec (hN p)
  have hmin {p : ℝ × ℝ} {m : ℕ} (hp : p.1 ≤ a + (m : ℝ)) : n p ≤ m :=
    Nat.find_min' (hN p) hp
  refine ⟨u, hu, fun p hp => ?_⟩
  have hpn : p ∈ I (n p) := ⟨⟨hp.1, hindex p⟩, hp.2⟩
  refine ⟨(hV (n p) p hpn).1, (hV (n p) p hpn).2.trans ?_⟩
  apply quadraticAbsorptionMap_congr_source
  intro r hr y
  have hry : r ≤ a + (n p : ℝ) := hr.2.le.trans (hindex p)
  exact (hcompat (n (r, y)) (n p) (hmin hry)
    ⟨⟨hr.1.le, hindex (r, y)⟩, mem_univ _⟩).symm

/-- The global nonnegative mild solution is unique on the forward half-line
among measurable solutions bounded on each finite slab. -/
theorem quadraticAbsorption_global_unique {f : ℝ → ℝ} (hf : Measurable f)
    {u v : ℝ × ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    {a M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (hBu : ∀ T ≥ a, ∃ R, ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p ∈ Icc 0 R)
    (hBv : ∀ T ≥ a, ∃ R, ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), v p ∈ Icc 0 R)
    (hU : ∀ p ∈ Ici a ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u a p.1 p.2)
    (hV : ∀ p ∈ Ici a ×ˢ (univ : Set ℝ), v p = quadraticAbsorptionMap f v a p.1 p.2) :
    EqOn u v (Ici a ×ˢ (univ : Set ℝ)) := by
  intro p hp
  obtain ⟨R, hR⟩ := hBu p.1 hp.1
  obtain ⟨Q, hQ⟩ := hBv p.1 hp.1
  let B := max 1 (max R Q)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply quadraticAbsorption_eqOn hf hu hv hp.1 hB hM
    (fun q hq => ⟨(hR q hq).1, (hR q hq).2.trans ((le_max_left R Q).trans (le_max_right _ _))⟩)
    (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.trans ((le_max_right R Q).trans (le_max_right _ _))⟩)
    (fun q hq => hU q ⟨hq.1.1, hq.2⟩) (fun q hq => hV q ⟨hq.1.1, hq.2⟩)
    ⟨⟨hp.1, le_rfl⟩, hp.2⟩

end SBM

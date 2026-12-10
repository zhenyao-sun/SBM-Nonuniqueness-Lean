import SBM.AbsorptionTestSpatialRegularity
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory Set
open scoped ContDiff

namespace SBM

private def differentiateProductTerms (terms : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  terms.flatMap fun p => [(p.1 + 1, p.2), (p.1, p.2 + 1)]

private def quadraticProductTerms : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | n + 1 => differentiateProductTerms (quadraticProductTerms n)

private theorem quadraticProductTerms_le (n : ℕ) :
    ∀ p ∈ quadraticProductTerms n, p.1 ≤ n ∧ p.2 ≤ n := by
  induction n with
  | zero => simp [quadraticProductTerms]
  | succ n ih =>
    intro p hp
    rw [quadraticProductTerms, differentiateProductTerms, List.mem_flatMap] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨h₁, h₂⟩ := ih q hq
    simp at hp
    rcases hp with rfl | rfl <;> exact
      ⟨by dsimp; omega, by dsimp; omega⟩

private def productTerms (U : ℕ → ℝ → ℝ) (terms : List (ℕ × ℕ)) (x : ℝ) : ℝ :=
  (terms.map fun p => U p.1 x * U p.2 x).sum

private theorem hasDerivAt_productTerms {U : ℕ → ℝ → ℝ} {x : ℝ}
    (terms : List (ℕ × ℕ))
    (hd : ∀ p ∈ terms, HasDerivAt (U p.1) (U (p.1 + 1) x) x ∧
      HasDerivAt (U p.2) (U (p.2 + 1) x) x) :
    HasDerivAt (productTerms U terms) (productTerms U (differentiateProductTerms terms) x) x := by
  induction terms with
  | nil => simpa [productTerms, differentiateProductTerms] using hasDerivAt_const x (0 : ℝ)
  | cons p terms ih =>
    have hp := hd p List.mem_cons_self
    have ht := ih fun q hq => hd q (List.mem_cons_of_mem _ hq)
    simpa only [productTerms, differentiateProductTerms, List.flatMap_cons, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] using
      (hp.1.mul hp.2).add ht

/-- The nth spatial derivative of the corresponding time section. -/
noncomputable def absorptionSpaceDerivN (u : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv n (fun y => u (p.1, y)) p.2

private theorem absorptionSpaceDerivN_succ (u : ℝ × ℝ → ℝ) (n : ℕ) :
    absorptionSpaceDeriv (absorptionSpaceDerivN u n) = absorptionSpaceDerivN u (n + 1) := by
  funext p
  simp only [absorptionSpaceDeriv, absorptionSpaceDerivN, iteratedDeriv_succ]

private noncomputable def absorptionQuadraticSource
    (u : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * productTerms (fun k x => absorptionSpaceDerivN u k (p.1, x))
    (quadraticProductTerms n) p.2

private noncomputable def absorptionQuadraticSourceOn
    (u : ℝ × ℝ → ℝ) (n : ℕ) (a T : ℝ) : ℝ × ℝ → ℝ :=
  (Icc a T ×ˢ (univ : Set ℝ)).piecewise (absorptionQuadraticSource u n) (fun _ => 0)

private theorem absorptionQuadraticSourceOn_eq {u : ℝ × ℝ → ℝ}
    {n : ℕ} {a T r x : ℝ} (hr : r ∈ Icc a T) :
    absorptionQuadraticSourceOn u n a T (r, x) = absorptionQuadraticSource u n (r, x) :=
  piecewise_eq_of_mem _ _ _ ⟨hr, mem_univ _⟩

private theorem absorptionQuadraticSourceOn_regularity {u : ℝ × ℝ → ℝ}
    {n : ℕ} {a T D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k ≤ n, ContinuousOn (absorptionSpaceDerivN u k) (Icc a T ×ˢ (univ : Set ℝ)) ∧
      ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), |absorptionSpaceDerivN u k p| ≤ D) :
    Measurable (absorptionQuadraticSourceOn u n a T) ∧
      ∃ M ≥ (0 : ℝ), ∀ r ∈ Icc a T, ∀ y, |absorptionQuadraticSourceOn u n a T (r, y)| ≤ M := by
  classical
  let S := Icc a T ×ˢ (univ : Set ℝ)
  have hterms (l : List (ℕ × ℕ))
      (hl : ∀ q ∈ l, q.1 ≤ n ∧ q.2 ≤ n) :
      ContinuousOn (fun p : ℝ × ℝ => productTerms (fun k x => absorptionSpaceDerivN u k (p.1, x))
        l p.2) S ∧
      ∀ p ∈ S, |productTerms (fun k x => absorptionSpaceDerivN u k (p.1, x)) l p.2| ≤
        (l.length : ℝ) * D ^ 2 := by
    induction l with
    | nil =>
      simp only [productTerms, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, abs_zero]
      exact ⟨continuousOn_const, fun _ _ => le_rfl⟩
    | cons q l ih =>
      obtain ⟨h₁, h₂⟩ := hl q List.mem_cons_self
      obtain ⟨hc, hb⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
      refine ⟨((h _ h₁).1.mul (h _ h₂).1).add hc, fun p hp => ?_⟩
      simp only [productTerms, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      refine (abs_add_le _ _).trans ?_
      have hhead : |absorptionSpaceDerivN u q.1 p * absorptionSpaceDerivN u q.2 p| ≤ D ^ 2 := by
        rw [abs_mul, pow_two]
        exact mul_le_mul ((h _ h₁).2 p hp) ((h _ h₂).2 p hp) (abs_nonneg _) hD
      have htail := hb p hp
      cases p
      dsimp only [productTerms] at htail ⊢
      nlinarith
  obtain ⟨hc, hb⟩ := hterms (quadraticProductTerms n) (quadraticProductTerms_le n)
  have hg : ContinuousOn (absorptionQuadraticSource u n) S := continuousOn_const.mul hc
  refine ⟨hg.measurable_piecewise continuous_zero.continuousOn
    (measurableSet_Icc.prod MeasurableSet.univ),
    (1 / 2 : ℝ) * ((quadraticProductTerms n).length : ℝ) * D ^ 2, by positivity, ?_⟩
  intro r hr y
  rw [absorptionQuadraticSourceOn_eq hr, absorptionQuadraticSource, abs_mul,
    abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb (r, y) ⟨hr, mem_univ _⟩) (by norm_num)

private theorem hasDerivAt_absorptionQuadraticSourceOn {u : ℝ × ℝ → ℝ}
    {n : ℕ} {a T r : ℝ} (hr : r ∈ Icc a T) (hu : ContDiff ℝ (n + 1 : ℕ) (fun y => u (r, y)))
    (x : ℝ) :
    HasDerivAt (fun y => absorptionQuadraticSourceOn u n a T (r, y))
      (absorptionQuadraticSourceOn u (n + 1) a T (r, x)) x := by
  simp_rw [absorptionQuadraticSourceOn_eq hr, absorptionQuadraticSource]
  rw [show quadraticProductTerms (n + 1) = differentiateProductTerms (quadraticProductTerms n) from rfl]
  apply HasDerivAt.const_mul
  apply hasDerivAt_productTerms
  intro p hp
  obtain ⟨h₁, h₂⟩ := quadraticProductTerms_le n p hp
  have hd (k : ℕ) (hk : k ≤ n) :
      HasDerivAt (iteratedDeriv k (fun y => u (r, y)))
        (iteratedDeriv (k + 1) (fun y => u (r, y)) x) x := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_nat_iff_iteratedDeriv.mp hu).2 k (Nat.lt_succ_of_le hk) x).hasDerivAt
  exact ⟨hd _ h₁, hd _ h₂⟩

/-- Smooth data with bounded spatial derivatives give spatial smoothness
on the whole closed absorption slab. Each spatial derivative is bounded
and jointly continuous, with no loss at the initial time. -/
theorem quadraticAbsorption_smoothSpatial_closed {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hF : ∀ n, ∃ D ≥ (0 : ℝ), ∀ x, |iteratedDeriv n f x| ≤ D)
    {R a T : ℝ} {u : ℝ × ℝ → ℝ} (hu : Measurable u) (hR₀ : 0 ≤ R)
    (hR : ∀ s ∈ Icc a T, ∀ x, |u (s, x)| ≤ R)
    (hmild : ∀ s ∈ Icc a T, ∀ x, u (s, x) = quadraticAbsorptionMap f u a s x) :
    (∀ s ∈ Icc a T, ContDiff ℝ ∞ (fun x => u (s, x))) ∧
      ∀ n, ContinuousOn (absorptionSpaceDerivN u n) (Icc a T ×ˢ (univ : Set ℝ)) ∧
        ∃ D ≥ (0 : ℝ), ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), |absorptionSpaceDerivN u n p| ≤ D := by
  let S := Icc a T ×ˢ (univ : Set ℝ)
  let U := absorptionSpaceDerivN u
  let g (n : ℕ) := absorptionQuadraticSourceOn u n a T
  have hdata (n : ℕ) : Continuous (iteratedDeriv n f) :=
    (contDiff_iff_iteratedDeriv.mp hf).1 n (by simp)
  have hdata' (n : ℕ) (x : ℝ) :
      HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iff_iteratedDeriv.mp hf).2 n (by simp) x).hasDerivAt
  have hbase (s : ℝ) (hs : s ∈ Icc a T) (x : ℝ) :
      U 0 (s, x) = heatFlow f (s - a) x + heatDuhamel (g 0) a s x := by
    have hg0 : heatDuhamel (g 0) a s x = -(1 / 2 : ℝ) * heatDuhamel (fun p => u p ^ 2) a s x := by
      rw [← heatDuhamel_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      have he : (fun y => g 0 (r, y)) = (fun y => -(1 / 2 : ℝ) * u (r, y) ^ 2) := by
        funext y
        rw [show g 0 (r, y) = absorptionQuadraticSource u 0 (r, y) from
          absorptionQuadraticSourceOn_eq ⟨hr.1.le, hr.2.le.trans hs.2⟩]
        simp [absorptionQuadraticSource, quadraticProductTerms, productTerms, absorptionSpaceDerivN, pow_two]
      dsimp only
      rw [he]
    simp only [U, absorptionSpaceDerivN, iteratedDeriv_zero]
    rw [hmild s hs x, hg0, quadraticAbsorptionMap]
    ring
  have hind (n : ℕ) :
      (∃ D ≥ (0 : ℝ), ∀ k ≤ n, ContinuousOn (U k) S ∧ ∀ p ∈ S, |U k p| ≤ D) ∧
      (∀ s ∈ Icc a T, ContDiff ℝ n (fun x => u (s, x))) ∧
      ∀ s ∈ Icc a T, ∀ x, U n (s, x) = heatFlow (iteratedDeriv n f) (s - a) x + heatDuhamel (g n) a s x := by
    induction n with
    | zero =>
      obtain ⟨D, _, hD⟩ := hF 0
      obtain ⟨D₁, _, hD₁⟩ := hF 1
      obtain ⟨D₂, _, hD₂⟩ := hF 2
      have hc := quadraticAbsorption_spatialC2_closed
        (hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) : ContDiff ℝ 2 f)
        (by simpa only [iteratedDeriv_zero] using hD)
        (by simpa only [iteratedDeriv_one] using hD₁)
        (by simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using hD₂)
        hu hR₀ hR hmild
      refine ⟨⟨R, hR₀, fun k hk => ?_⟩, fun s hs => (hc.slices s hs).of_le (by norm_num), ?_⟩
      · have : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        simpa only [U, absorptionSpaceDerivN, iteratedDeriv_zero] using
          And.intro hc.value_continuous (fun (p : ℝ × ℝ) (hp : p ∈ S) => hR p.1 hp.1 p.2)
      · simpa only [iteratedDeriv_zero] using hbase
    | succ n ih =>
      obtain ⟨⟨D, hD, hUn⟩, hCn, hmn⟩ := ih
      obtain ⟨hgm, Mg, hMg, hg⟩ := absorptionQuadraticSourceOn_regularity hD hUn
      obtain ⟨Df, _, hDf⟩ := hF n
      obtain ⟨Ef, hEf, hE⟩ := hF (n + 1)
      obtain ⟨_, hcont, hder⟩ := closed_mild_firstDerivative
        (hdata n) (hdata (n + 1)) (hdata' n) hDf hE hgm hMg hg hmn
      change ContinuousOn (absorptionSpaceDeriv (absorptionSpaceDerivN u n)) S at hcont
      rw [absorptionSpaceDerivN_succ] at hcont
      change ContinuousOn (U (n + 1)) S at hcont
      simp only [U, absorptionSpaceDerivN_succ] at hder
      let Dnew := max D (Ef + 2 * Mg * Real.sqrt 2 * Real.sqrt (T - a))
      have hDn : 0 ≤ Dnew := hD.trans (le_max_left _ _)
      have hUnew (k : ℕ) (hk : k ≤ n + 1) :
          ContinuousOn (U k) S ∧ ∀ p ∈ S, |U k p| ≤ Dnew := by
        rcases eq_or_lt_of_le hk with rfl | hk
        · exact ⟨hcont, fun p hp => ((hder p.1 hp.1 p.2).2.2).trans (le_max_right _ _)⟩
        · obtain ⟨hc, hb⟩ := hUn k (Nat.lt_succ_iff.mp hk)
          exact ⟨hc, fun p hp => (hb p hp).trans (le_max_left _ _)⟩
      have hCnew (s : ℝ) (hs : s ∈ Icc a T) : ContDiff ℝ (n + 1 : ℕ) (fun x => u (s, x)) := by
        apply contDiff_nat_iff_iteratedDeriv.mpr
        refine ⟨fun k hk => (hUnew k hk).1.comp_continuous
          (show Continuous (fun x : ℝ => (s, x)) by fun_prop) (fun _ => ⟨hs, mem_univ _⟩), ?_⟩
        intro k hk
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk
        · exact fun x => (hder s hs x).1.differentiableAt
        · exact (contDiff_nat_iff_iteratedDeriv.mp (hCn s hs)).2 k hk
      obtain ⟨hgm', N, _, hg'⟩ := absorptionQuadraticSourceOn_regularity hDn hUnew
      refine ⟨⟨Dnew, hDn, hUnew⟩, hCnew, fun s hs x => ?_⟩
      change absorptionSpaceDerivN u (n + 1) (s, x) = _
      rw [(hder s hs x).2.1, heatDuhamelSpatialDerivative_eq_of_data hgm hgm'
        (fun r hr => hg r ⟨hr.1.le, hr.2.le.trans hs.2⟩)
        (fun r hr => hg' r ⟨hr.1.le, hr.2.le.trans hs.2⟩)
        (fun r hr => hasDerivAt_absorptionQuadraticSourceOn
          ⟨hr.1.le, hr.2.le.trans hs.2⟩ (hCnew r ⟨hr.1.le, hr.2.le.trans hs.2⟩))]
  refine ⟨fun s hs => ?_, fun n => ?_⟩
  · apply contDiff_of_differentiable_iteratedDeriv
    exact fun n _ => (contDiff_nat_iff_iteratedDeriv.mp ((hind (n + 1)).2.1 s hs)).2 n (by omega)
  · obtain ⟨D, hD, hn⟩ := (hind n).1
    exact ⟨(hn n le_rfl).1, D, hD, (hn n le_rfl).2⟩

/-- Smooth compactly supported data have bounded derivatives of every
order, so the smooth-slab theorem applies to the archived tests. -/
theorem bounded_iteratedDeriv_of_compact_support {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (n : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ x, |iteratedDeriv n f x| ≤ D := by
  have hc (k : ℕ) : HasCompactSupport (iteratedDeriv k f) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hcompact
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  obtain ⟨D, hD⟩ := (hc n).exists_bound_of_continuous ((contDiff_iff_iteratedDeriv.mp hf).1 n (by simp))
  exact ⟨D, (norm_nonneg _).trans (hD 0), fun x => by simpa only [Real.norm_eq_abs] using hD x⟩

end SBM

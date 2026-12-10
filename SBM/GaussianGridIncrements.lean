import SBM.GaussianPartitionSum

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Two adjacent independent Gaussian increments have the combined
Brownian variance and are independent of the past at the first start. -/
theorem gaussianIncrement_law_indep_append
    (F : Filtration ℝ (inferInstance : MeasurableSpace Ω)) {s r t c : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t) (hc : 0 ≤ c)
    (Y : ℝ → Ω → ℝ) (hY : ∀ u, Measurable[F u] (Y u))
    (h₁ : HasLaw (Y r - Y s) (gaussianReal 0 (c * (r - s)).toNNReal) P)
    (hI₁ : Indep ((borel ℝ).comap (Y r - Y s)) (F s) P)
    (h₂ : HasLaw (Y t - Y r) (gaussianReal 0 (c * (t - r)).toNNReal) P)
    (hI₂ : Indep ((borel ℝ).comap (Y t - Y r)) (F r) P) :
    HasLaw (Y t - Y s) (gaussianReal 0 (c * (t - s)).toNNReal) P ∧
      Indep ((borel ℝ).comap (Y t - Y s)) (F s) P := by
  let clock (j : ℕ) := if j = 0 then s else if j = 1 then r else t
  have hclock : Monotone clock := by
    apply monotone_nat_of_le_succ
    intro j
    rcases j with _ | (_ | j)
    · simpa [clock] using hsr
    · simpa [clock] using hrt
    · simp [clock]
  let X (j : ℕ) := Y (clock (j + 1)) - Y (clock j)
  let v (j : ℕ) := c * (clock (j + 1) - clock j)
  have hX (j : ℕ) : Measurable[F (clock (j + 1))] (X j) :=
    (hY _).sub ((hY _).mono (F.mono (hclock j.le_succ)) le_rfl)
  have hl (j : ℕ) (hj : j < 2) : HasLaw (X j) (gaussianReal 0 (v j).toNNReal) P := by
    interval_cases j
    · simpa [X, v, clock] using h₁
    · simpa [X, v, clock] using h₂
  have hi (j : ℕ) (hj : j < 2) : Indep ((borel ℝ).comap (X j)) (F (clock j)) P := by
    interval_cases j
    · simpa [X, clock] using hI₁
    · simpa [X, clock] using hI₂
  have hsum := gaussian_partition_sum_law_indep F clock hclock (r := s)
    (by simp [clock]) X v 2 (fun j _ => hX j)
    (fun j _ => mul_nonneg hc (sub_nonneg.mpr (hclock j.le_succ))) hl hi
  have he : (fun ω => ∑ i ∈ Finset.range 2, X i ω) = Y t - Y s := by
    funext ω
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      X, clock, Nat.reduceEqDiff, if_true, if_false, Pi.sub_apply]
    ring
  have hv : (∑ i ∈ Finset.range 2, v i) = c * (t - s) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      v, clock, Nat.reduceEqDiff, if_true, if_false]
    ring
  simpa only [he, hv] using hsum

/-- Same-interval Gaussian increment identities on the ordered grid
imply the increment law across any number of its intervals. -/
theorem gaussianIncrement_law_indep_of_grid
    (F : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (clock : ℕ → ℝ)
    (Y : ℝ → Ω → ℝ) (hY : ∀ u, Measurable[F u] (Y u))
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (hlocal : ∀ j < n, ∀ {s t : ℝ}, clock j ≤ s → s ≤ t → t ≤ clock (j + 1) →
      HasLaw (Y t - Y s) (gaussianReal 0 (c * (t - s)).toNNReal) P ∧
        Indep ((borel ℝ).comap (Y t - Y s)) (F s) P) :
    ∀ {s t}, clock 0 ≤ s → s ≤ t → t ≤ clock n →
      HasLaw (Y t - Y s) (gaussianReal 0 (c * (t - s)).toNNReal) P ∧
        Indep ((borel ℝ).comap (Y t - Y s)) (F s) P := by
  induction n with
  | zero =>
    intro s t hs hst ht
    have he : t = s := le_antisymm (ht.trans hs) hst
    subst t
    simp only [sub_self, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var]
    change HasLaw (fun _ : Ω => (0 : ℝ)) (Measure.dirac 0) P ∧
      Indep ((borel ℝ).comap (fun _ : Ω => (0 : ℝ))) (F s) P
    constructor
    · exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
    · rw [MeasurableSpace.comap_const]
      exact indep_bot_left _
  | succ n ih =>
    intro s t hs hst ht
    by_cases ht₀ : t ≤ clock n
    · exact ih (fun j hj => hlocal j (hj.trans n.lt_succ_self)) hs hst ht₀
    · by_cases hs₀ : clock n ≤ s
      · exact hlocal n n.lt_succ_self hs₀ hst ht
      · have hsr := (lt_of_not_ge hs₀).le
        have hrt := (lt_of_not_ge ht₀).le
        have h₁ := ih (fun j hj => hlocal j (hj.trans n.lt_succ_self)) hs hsr le_rfl
        have h₂ := hlocal n n.lt_succ_self le_rfl hrt ht
        exact gaussianIncrement_law_indep_append F hsr hrt hc Y hY h₁.1 h₁.2 h₂.1 h₂.2

end SBM

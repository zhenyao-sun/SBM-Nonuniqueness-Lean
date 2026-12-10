import SBM.SelectionLatticeHeatSemigroup

open ProbabilityTheory
open scoped NNReal

namespace SBM.SelectionLatticeHeatSemigroup

open private jointWeight jointWeight_nonneg jointWeight_summable displacement
  from SBM.SelectionLatticeHeatSemigroup

private theorem hasSum_product_of_nonneg {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf₀ : ∀ n, 0 ≤ f n) (hg₀ : ∀ n, 0 ≤ g n) :
    HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (a * b) := by
  have hs := hf.summable.mul_of_nonneg hg.summable hf₀ hg₀
  have he := hf.summable.tsum_mul_tsum hg.summable hs
  rw [hf.tsum_eq, hg.tsum_eq] at he
  exact he ▸ hs.hasSum

private theorem poisson_successor_mass (a : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * poissonPMFReal a (n + 1) = (a : ℝ) * poissonPMFReal a n := by
  simp only [poissonPMFReal, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [Nat.factorial_ne_zero, show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]

private theorem poisson_first_moment (a : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ) * poissonPMFReal a n) a := by
  have h := (poissonPMFRealSum a).mul_left (a : ℝ)
  have he (n : ℕ) :
      ((n + 1 : ℕ) : ℝ) * poissonPMFReal a (n + 1) = (a : ℝ) * poissonPMFReal a n :=
    poisson_successor_mass a n
  have hTail : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonPMFReal a (n + 1)) a := by
    simpa only [he, mul_one] using h
  apply (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) * poissonPMFReal a n) 1).mp
  simpa using hTail

private theorem poisson_second_moment (a : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * poissonPMFReal a n) ((a : ℝ) ^ 2 + a) := by
  have h := ((poisson_first_moment a).add (poissonPMFRealSum a)).mul_left (a : ℝ)
  have he (n : ℕ) :
      ((n + 1 : ℕ) : ℝ) ^ 2 * poissonPMFReal a (n + 1) =
        (a : ℝ) * ((n : ℝ) * poissonPMFReal a n + poissonPMFReal a n) := by
    rw [pow_two, mul_assoc, poisson_successor_mass, Nat.cast_succ]
    ring
  have hTail : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * poissonPMFReal a (n + 1))
      ((a : ℝ) ^ 2 + a) := by
    rw [show (a : ℝ) ^ 2 + a = a * (a + 1) by ring]
    simpa only [he, Pi.add_apply] using h
  apply (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) ^ 2 * poissonPMFReal a n) 1).mp
  simpa using hTail

set_option maxHeartbeats 650000 in
/-- The continuous-time nearest-neighbor row has exact physical
second moment equal to its time lag. -/
theorem poissonRow_physical_secondMoment {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    HasSum (fun j : ℤ => (h * j) ^ 2 * poissonRow h t j) t := by
  classical
  let a := oneDirectionMean h t
  let w := jointWeight a
  let F (q : ℕ × ℕ) (j : ℤ) := if j = displacement q then (h * (j : ℝ)) ^ 2 * w q else 0
  have hf₀ (q : ℕ × ℕ) (j : ℤ) : 0 ≤ F q j := by
    by_cases h' : j = displacement q
    · simp only [F, if_pos h']
      exact mul_nonneg (sq_nonneg _) (jointWeight_nonneg a q)
    · simp [F, h']
  have hsumq (q : ℕ × ℕ) :
      HasSum (F q) ((h * (displacement q : ℝ)) ^ 2 * w q) := by
    have he : F q = fun j => if j = displacement q then (h * (displacement q : ℝ)) ^ 2 * w q else 0 := by
      funext j
      by_cases hq : j = displacement q <;> simp [F, hq]
    rw [he]
    exact hasSum_ite_eq _ _ _
  let p (n : ℕ) := poissonPMFReal a n
  let U (q : ℕ × ℕ) := ((q.1 : ℝ) ^ 2 * p q.1) * p q.2
  let V (q : ℕ × ℕ) := p q.1 * ((q.2 : ℝ) ^ 2 * p q.2)
  let C (q : ℕ × ℕ) := ((q.1 : ℝ) * p q.1) * ((q.2 : ℝ) * p q.2)
  have hp := poissonPMFRealSum a
  have h1 := poisson_first_moment a
  have h2 := poisson_second_moment a
  have hU : HasSum U ((a : ℝ) ^ 2 + a) := by
    simpa only [U, mul_one] using hasSum_product_of_nonneg h2 hp
      (fun _ => mul_nonneg (sq_nonneg _) poissonPMFReal_nonneg) (fun _ => poissonPMFReal_nonneg)
  have hV : HasSum V ((a : ℝ) ^ 2 + a) := by
    simpa only [V, one_mul] using hasSum_product_of_nonneg hp h2
      (fun _ => poissonPMFReal_nonneg) (fun _ => mul_nonneg (sq_nonneg _) poissonPMFReal_nonneg)
  have hC : HasSum C ((a : ℝ) ^ 2) := by
    simpa only [C, pow_two] using hasSum_product_of_nonneg h1 h1
      (fun _ => mul_nonneg (Nat.cast_nonneg _) poissonPMFReal_nonneg)
      (fun _ => mul_nonneg (Nat.cast_nonneg _) poissonPMFReal_nonneg)
  have hMix := ((hU.add hV).sub (hC.mul_left 2)).mul_left (h ^ 2)
  have hQ : HasSum (fun q : ℕ × ℕ => (h * (displacement q : ℝ)) ^ 2 * w q) t := by
    have hResult : h ^ 2 * (((a : ℝ) ^ 2 + a) + ((a : ℝ) ^ 2 + a) - 2 * (a : ℝ) ^ 2) = t := by
      have ha : (a : ℝ) = t / (2 * h ^ 2) := Real.coe_toNNReal _ (div_nonneg ht (by positivity))
      rw [show (((a : ℝ) ^ 2 + a) + ((a : ℝ) ^ 2 + a) - 2 * (a : ℝ) ^ 2) = 2 * a by ring, ha]
      field_simp [hh.ne']
    rw [← hResult]
    convert hMix using 1
    funext q
    simp only [displacement, Int.cast_sub, Int.cast_natCast, w, jointWeight, U, V, C, p]
    ring
  have hSum : Summable (Function.uncurry F) :=
    (summable_prod_of_nonneg (fun z => hf₀ z.1 z.2)).2
      ⟨fun q => (hsumq q).summable, by
        simpa only [show ∀ q, (∑' j, F q j) = _ from fun q => (hsumq q).tsum_eq] using hQ.summable⟩
  have hSwap : Summable (fun z : ℤ × (ℕ × ℕ) => F z.2 z.1) :=
    ((Equiv.prodComm ℤ (ℕ × ℕ)).summable_iff).mpr hSum
  have hColumn (j : ℤ) : (∑' q, F q j) = (h * (j : ℝ)) ^ 2 * poissonRow h t j := by
    rw [poissonRow, ← tsum_mul_left]
    congr 1
    funext q
    by_cases h' : j = displacement q <;> simp [F, w, a, h']
  have hSeries : Summable (fun j : ℤ => (h * (j : ℝ)) ^ 2 * poissonRow h t j) := by
    simp_rw [← hColumn]
    exact ((summable_prod_of_nonneg (fun z : ℤ × (ℕ × ℕ) => hf₀ z.2 z.1)).1 hSwap).2
  have hEq : (∑' j : ℤ, (h * (j : ℝ)) ^ 2 * poissonRow h t j) = t := by
    simp_rw [← hColumn]
    rw [hSum.tsum_comm]
    simpa only [show ∀ q, (∑' j, F q j) = _ from fun q => (hsumq q).tsum_eq] using hQ.tsum_eq
  simpa only [hEq] using hSeries.hasSum

end SBM.SelectionLatticeHeatSemigroup

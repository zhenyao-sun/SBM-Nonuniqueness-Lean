import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SBM.SelectionPacking

/-- The (n)-th dyadic radius, starting at one. -/
noncomputable def dyadicRadius (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

private theorem dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem dyadicRadius_zero : dyadicRadius 0 = 1 := by simp [dyadicRadius]

private theorem dyadicRadius_succ_le (n : ℕ) : dyadicRadius (n + 1) ≤ dyadicRadius n := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  push_cast
  linarith

private theorem dyadicRadius_le_one (n : ℕ) : dyadicRadius n ≤ 1 := by
  rw [← dyadicRadius_zero]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  simp

variable {P : Type*}

/-- Weighted number of pairs with distance at most the given radius.
The index set can list ordered earlier-later pairs directly. -/
noncomputable def closeWeight (pairs : Finset P) (d w : P → ℝ) (r : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ pairs.filter (fun p => d p ≤ r), w p

private noncomputable def closeEnergy (pairs : Finset P) (d w : P → ℝ)
    (β r : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ pairs.filter (fun p => d p ≤ r), w p * d p ^ (-β)

private theorem shell_le (pairs : Finset P) (d w : P → ℝ) {β a b : ℝ}
    (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hw : ∀ p ∈ pairs, 0 ≤ w p) :
    closeEnergy pairs d w β b ≤
      closeEnergy pairs d w β a + a ^ (-β) * closeWeight pairs d w b := by
  classical
  simp only [closeEnergy, closeWeight, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases hpa : d p ≤ a
  · simp [hpa, hpa.trans hab, mul_nonneg (Real.rpow_nonneg ha.le _) (hw p hp)]
  · by_cases hpb : d p ≤ b
    · have hpow := Real.rpow_le_rpow_of_exponent_nonpos ha (lt_of_not_ge hpa).le (neg_nonpos.mpr hβ)
      simpa [hpa, hpb, mul_comm] using mul_le_mul_of_nonneg_left hpow (hw p hp)
    · simp [hpa, hpb]

private theorem energy_le_weight_add_close (pairs : Finset P) (d w : P → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hw : ∀ p ∈ pairs, 0 ≤ w p) :
    (∑ p ∈ pairs, w p * d p ^ (-β)) ≤ (∑ p ∈ pairs, w p) + closeEnergy pairs d w β 1 := by
  classical
  simp only [closeEnergy, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases hd : d p ≤ 1
  · simpa [hd] using add_le_add_right (hw p hp) (w p * d p ^ (-β))
  · have hpow := Real.rpow_le_rpow_of_exponent_nonpos
      (zero_lt_one : (0 : ℝ) < 1) (lt_of_not_ge hd).le (neg_nonpos.mpr hβ)
    simpa [hd] using mul_le_mul_of_nonneg_left hpow (hw p hp)

/-- Pointwise majorization by finitely many cumulative counts. A deterministic
lower bound on the distances allows the same finite sum for every outcome
before averaging. -/
theorem inversePowerEnergy_le_dyadic (pairs : Finset P) (d w : P → ℝ) (N : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (hw : ∀ p ∈ pairs, 0 ≤ w p)
    (hcut : ∀ p ∈ pairs, dyadicRadius N < d p) :
    (∑ p ∈ pairs, w p * d p ^ (-β)) ≤
      (∑ p ∈ pairs, w p) +
        ∑ k ∈ Finset.range N, (dyadicRadius (k + 1)) ^ (-β) *
          closeWeight pairs d w (dyadicRadius k) := by
  classical
  have htelescope (n : ℕ) :
      closeEnergy pairs d w β 1 ≤ closeEnergy pairs d w β (dyadicRadius n) +
        ∑ k ∈ Finset.range n, (dyadicRadius (k + 1)) ^ (-β) *
          closeWeight pairs d w (dyadicRadius k) := by
    induction n with
    | zero => simp [dyadicRadius_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := shell_le pairs d w hβ (dyadicRadius_pos (n + 1)) (dyadicRadius_succ_le n) hw
      linarith
  have hzero : closeEnergy pairs d w β (dyadicRadius N) = 0 := by
    rw [closeEnergy, Finset.filter_eq_empty_iff.mpr]
    · simp
    · exact fun p hp => (hcut p hp).not_ge
  have ht := htelescope N
  rw [hzero, zero_add] at ht
  exact (energy_le_weight_add_close pairs d w hβ hw).trans (add_le_add_left ht _)

/-- Finite dyadic summation for a cumulative bound of order `r ^ α`.
The bound is uniform in the cutoff and the number of pairs. -/
theorem dyadic_sum_le {F : ℝ → ℝ} {C α β : ℝ} (hC : 0 ≤ C) (hβα : β < α)
    (hF : ∀ r : ℝ, 0 < r → r ≤ 1 → F r ≤ C * r ^ α) (N : ℕ) :
    (∑ k ∈ Finset.range N, (dyadicRadius (k + 1)) ^ (-β) * F (dyadicRadius k)) ≤
      C * (2 : ℝ) ^ β / (1 - (2 : ℝ) ^ (β - α)) := by
  let q : ℝ := (2 : ℝ) ^ (β - α)
  let A : ℝ := C * (2 : ℝ) ^ β
  have hq₀ : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 := by
    dsimp [q]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (sub_neg.mpr hβα)
  have hden : 0 < 1 - q := sub_pos.mpr hq₁
  have hA : 0 ≤ A := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hterm (k : ℕ) :
      (dyadicRadius (k + 1)) ^ (-β) * F (dyadicRadius k) ≤ A * q ^ k := by
    calc
      _ ≤ (dyadicRadius (k + 1)) ^ (-β) * (C * (dyadicRadius k) ^ α) :=
        mul_le_mul_of_nonneg_left
          (hF _ (dyadicRadius_pos k) (dyadicRadius_le_one k))
          (Real.rpow_nonneg (dyadicRadius_pos (k + 1)).le _)
      _ = A * q ^ k := by
        dsimp [dyadicRadius, A, q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        calc
          _ = C * ((2 : ℝ) ^ (-((k : ℝ) + 1) * -β) * (2 : ℝ) ^ (-(k : ℝ) * α)) := by ring
          _ = C * (2 : ℝ) ^ (-((k : ℝ) + 1) * -β + -(k : ℝ) * α) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          _ = C * (2 : ℝ) ^ (β + (β - α) * (k : ℝ)) := by congr 2; ring
          _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
  have hgeom (n : ℕ) : (∑ k ∈ Finset.range n, A * q ^ k) =
      A / (1 - q) * (1 - q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hcancel : A / (1 - q) * (1 - q) = A := div_mul_cancel₀ _ hden.ne'
      calc
        _ = A / (1 - q) * (1 - q ^ n) + (A / (1 - q) * (1 - q)) * q ^ n := by
          rw [hcancel]
        _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ Finset.range N, A * q ^ k := Finset.sum_le_sum fun k _ => hterm k
    _ = A / (1 - q) * (1 - q ^ N) := hgeom N
    _ ≤ A / (1 - q) := by
      calc
        _ ≤ A / (1 - q) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hq₀.le N]) (div_nonneg hA hden.le)
        _ = _ := mul_one _
    _ = _ := rfl

/-- Positive distances and a cumulative pair bound imply a uniform inverse-power
energy estimate for `0 < β < α`. The total weight controls the pairs farther
than one. -/
theorem inversePowerEnergy_le (pairs : Finset P) (d w : P → ℝ) {C α β M : ℝ}
    (hC : 0 ≤ C) (hβ : 0 < β) (hβα : β < α) (hd : ∀ p ∈ pairs, 0 < d p)
    (hw : ∀ p ∈ pairs, 0 ≤ w p) (hM : (∑ p ∈ pairs, w p) ≤ M)
    (hclose : ∀ r : ℝ, 0 < r → r ≤ 1 → closeWeight pairs d w r ≤ C * r ^ α) :
    (∑ p ∈ pairs, w p * d p ^ (-β)) ≤ M + C * (2 : ℝ) ^ β / (1 - (2 : ℝ) ^ (β - α)) := by
  classical
  by_cases hnonempty : pairs.Nonempty
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image pairs d hnonempty
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (hd p hp) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hcut (p' : P) (hp' : p' ∈ pairs) : dyadicRadius N < d p' := by
      rw [dyadicRadius, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow]
      exact hN.trans_le (hmin p' hp')
    exact (inversePowerEnergy_le_dyadic pairs d w N hβ.le hw hcut).trans
      (add_le_add hM (dyadic_sum_le hC hβα hclose N))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty, Finset.sum_empty]
    exact add_nonneg (by simpa [Finset.not_nonempty_iff_eq_empty.mp hnonempty] using hM)
      (div_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)) (sub_nonneg.mpr (by
        rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_nonpos.mpr hβα.le))))

end SBM.SelectionPacking

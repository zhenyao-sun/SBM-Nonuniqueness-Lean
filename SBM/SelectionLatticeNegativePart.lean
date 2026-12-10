import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Floor

namespace SBM.SelectionLatticeNegativePart

open MeasureTheory Set Filter
open scoped Topology

/-- The bounded nonnegative subsolution of the homogeneous nearest-neighbor
Volterra inequality vanishes on the whole integer lattice. -/
theorem eq_zero_of_neighbor_integral {T a C : ℝ} (ha : 0 ≤ a)
    (g : ℤ → ℝ → ℝ)
    (hg : ∀ i t, t ∈ Icc 0 T → 0 ≤ g i t ∧ g i t ≤ C)
    (hi : ∀ i, IntegrableOn (g i) (Ioc 0 T))
    (hstep : ∀ i t, t ∈ Icc 0 T →
      g i t ≤ a * ∫ s in Ioc 0 t, g (i - 1) s + g (i + 1) s) :
    ∀ i t, t ∈ Icc 0 T → g i t = 0 := by
  have hiter (n : ℕ) (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      g i t ≤ (C * (2 * a) ^ n / (n.factorial : ℝ)) * t ^ n := by
    induction n generalizing i t with
    | zero => simpa using (hg i t ht).2
    | succ n ih =>
      let k := C * (2 * a) ^ n / (n.factorial : ℝ)
      have hp : IntegrableOn (fun s : ℝ => (2 * k) * s ^ n) (Ioc 0 t) :=
        (((continuous_const.mul (continuous_id.pow n)).continuousOn).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hloc (j : ℤ) := (hi j).mono_set (Ioc_subset_Ioc_right ht.2)
      have hbound : (∫ s in Ioc 0 t, g (i - 1) s + g (i + 1) s) ≤
          ∫ s in Ioc 0 t, (2 * k) * s ^ n := by
        apply integral_mono_ae ((hloc (i - 1)).add (hloc (i + 1))) hp
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        change g (i - 1) s + g (i + 1) s ≤ _
        calc
          _ ≤ k * s ^ n + k * s ^ n := add_le_add (ih _ _ hs') (ih _ _ hs')
          _ = _ := by ring
      have hint : (∫ s in Ioc 0 t, (2 * k) * s ^ n) =
          (2 * k) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
        rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const_mul,
          integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      calc
        _ ≤ a * ∫ s in Ioc 0 t, g (i - 1) s + g (i + 1) s := hstep i t ht
        _ ≤ a * ∫ s in Ioc 0 t, (2 * k) * s ^ n := mul_le_mul_of_nonneg_left hbound ha
        _ = _ := by
          rw [hint, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (2 * a), pow_succ t]
          dsimp only [k]
          have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  intro i t ht
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * a * t)).const_mul C
  have hle : g i t ≤ C * 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    exact Eventually.of_forall fun n => by
      simpa only [mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hiter n i t ht
  exact le_antisymm (by simpa only [mul_zero] using hle) (hg i t ht).1

/-- A uniform additive smoothing error can be sent to zero before applying
nearest-neighbor Gronwall. -/
theorem neighbor_integral_of_smoothing {T a K : ℝ} (g : ℤ → ℝ → ℝ)
    (h : ∀ ε > 0, ∀ i t, t ∈ Icc 0 T →
      g i t ≤ a * (∫ s in Ioc 0 t, g (i - 1) s + g (i + 1) s) + K * ε) :
    ∀ i t, t ∈ Icc 0 T →
      g i t ≤ a * ∫ s in Ioc 0 t, g (i - 1) s + g (i + 1) s := by
  intro i t ht
  let B := a * ∫ s in Ioc 0 t, g (i - 1) s + g (i + 1) s
  have hlim : Tendsto (fun ε : ℝ => B + K * ε) (𝓝[>] 0) (𝓝 (B + K * 0)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, g i t ≤ B + K * ε :=
    mem_of_superset self_mem_nhdsWithin fun ε hε => h ε hε i t ht
  simpa only [mul_zero, add_zero] using
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim he

end SBM.SelectionLatticeNegativePart

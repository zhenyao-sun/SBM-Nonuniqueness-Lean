import SBM.InfinitePointSourceProfileODE
import SBM.PointSourceInitialMass

open MeasureTheory Filter Set
open scoped Topology

namespace SBM

private theorem heatFlow_reflect (f : ℝ → ℝ) (t x : ℝ) :
    heatFlow (fun y => f (-y)) t x = heatFlow f t (-x) := by
  by_cases ht : 0 < t
  · simp only [heatFlow, if_pos ht]
    let g (y : ℝ) := heatKernel t (-x - y) * f y
    change (∫ y, heatKernel t (x - y) * f (-y)) = ∫ y, g y
    rw [← integral_neg_eq_self g]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only [g]
      rw [show -x - -y = -(x - y) by ring, heatKernel_neg]
  · simp [heatFlow, ht]

private theorem IsRegularizedPointSource.reflect_zero {q ε : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε 0 u) :
    IsRegularizedPointSource q ε 0 (fun p => u (p.1, -p.2)) := by
  refine ⟨hu.1.comp (measurable_fst.prodMk measurable_snd.neg), fun s hs x => ?_⟩
  obtain ⟨hn, hb, he⟩ := hu.2 s hs (-x)
  refine ⟨hn, by simpa only [sub_zero, heatKernel_neg] using hb, ?_⟩
  change u (s, -x) = _
  rw [he, quadraticAbsorptionMap, quadraticAbsorptionMap]
  have hinit : (fun z => q * heatKernel ε (z - 0)) =
      (fun z => q * heatKernel ε (-z - 0)) := by
    funext z
    rw [sub_zero, sub_zero, heatKernel_neg]
  have hF := heatFlow_reflect (fun z => q * heatKernel ε (z - 0)) (s - 0) x
  rw [← hinit] at hF
  rw [hF]
  have hD : heatDuhamel (fun p => u (p.1, -p.2) ^ 2) 0 s x =
      heatDuhamel (fun p => u p ^ 2) 0 s (-x) := by
    unfold heatDuhamel
    exact setIntegral_congr_fun measurableSet_Ioo fun v _ =>
      heatFlow_reflect (fun y => u (v, y) ^ 2) (s - v) x
  rw [hD]

/-- The finite-strength solution at the origin is even in space. Reflection
preserves Gaussian regularization, so both limits are the same. -/
theorem IsPointSourceLimit.even_zero {q : ℝ} (hq : 0 ≤ q) {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q 0 u) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    u (s, -x) = u (s, x) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU using fun n => exists_isRegularizedPointSource hq (hε n) 0
  exact tendsto_nhds_unique (hu.tendsto_of_sequence hε hε₀ hU hs (-x))
    (hu.tendsto_of_sequence hε hε₀ (fun n => (hU n).reflect_zero) hs x)

/-- Uniform identification with the finite-strength limits forces evenness
and a nonzero value of the time-one infinite-strength profile. -/
theorem pointSourceProfile_even_and_exists_pos {F : ℝ → ℝ}
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
      ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, F x - u (1, x) ∈ Icc 0 e) :
    (∀ x, F (-x) = F x) ∧ ∃ x, 0 < F x := by
  have hupper {q : ℝ} (hq : 0 ≤ q) {u : ℝ × ℝ → ℝ}
      (hu : IsPointSourceLimit q 0 u) (x : ℝ) : u (1, x) ≤ F x := by
    obtain ⟨N, hN⟩ := hconv 1 zero_lt_one
    let Q := max q (N : ℝ)
    have hQ : 0 ≤ Q := hq.trans (le_max_left _ _)
    obtain ⟨v, hv⟩ := exists_isPointSourceLimit hQ 0
    exact (hu.le_of_strength_le hv hq (le_max_left _ _) zero_lt_one x).trans
      (sub_nonneg.mp (hN (le_max_right _ _) hv x).1)
  refine ⟨fun x => ?_, ?_⟩
  · apply eq_of_abs_sub_le_all
    intro e he
    obtain ⟨N, hN⟩ := hconv e he
    obtain ⟨u, hu⟩ := exists_isPointSourceLimit (Nat.cast_nonneg N) 0
    have h₁ := hN le_rfl hu (-x)
    have h₂ := hN le_rfl hu x
    rw [hu.even_zero (Nat.cast_nonneg N) zero_lt_one x] at h₁
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  · obtain ⟨u, hu⟩ := exists_isPointSourceLimit (q := 1) zero_le_one 0
    have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨s, hs, hm⟩ := (hp.and
      ((hu.tendsto_initial_mass zero_le_one).eventually
        (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)))).exists
    have hs₀ : 0 < s := hs
    obtain ⟨y, hy⟩ : ∃ y, 0 < u (s, y) := by
      by_contra! h
      exact hm.not_ge (integral_nonpos h)
    let a := Real.sqrt s
    have ha : 0 < a := Real.sqrt_pos.mpr hs₀
    obtain ⟨v, hv⟩ := exists_isPointSourceLimit (q := 1 * a) (by positivity) 0
    have he := hu.parabolic_scale hv zero_le_one ha zero_lt_one (y / a)
    rw [mul_one, mul_div_cancel₀ _ ha.ne', show a ^ 2 = s from Real.sq_sqrt hs₀.le] at he
    exact ⟨y / a, ((mul_pos hs₀ hy).trans_eq he).trans_le (hupper (by positivity) hv _)⟩

end SBM

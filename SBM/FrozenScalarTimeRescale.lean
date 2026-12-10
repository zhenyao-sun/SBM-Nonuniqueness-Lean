import SBM.FrozenShiftedScalarTest

open MeasureTheory Set Filter

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Positive time scaling commutes with the frozen slab clock. -/
theorem frozenSlabTime_mul {a m t : ℝ} (hm : 0 < m) :
    frozenSlabTime a m (m * t) = a + m * min 1 (max 0 t) := by
  unfold frozenSlabTime
  rw [mul_min_of_nonneg _ _ hm.le, mul_max_of_nonneg _ _ hm.le, mul_one, mul_zero]

/-- The physical time integral equals its rescaled unit-clock integral. -/
theorem integral_Ioc_time_dilation {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (f : ℝ → ℝ) :
    (∫ q in Ioc 0 (m * t), f q) = ∫ q in Ioc 0 t, m * f (m * q) := by
  rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le (mul_nonneg hm.le ht),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f hm.ne',
    mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

/-- On the unit-time clock, a physical martingale and its compensated
square are still martingales. The exact integrated drift and bracket
each acquire the time factor m under this change. -/
theorem frozen_scalar_rescale_time
    {F : Filtration ℝ mΩ} {m : ℝ} (hm : 0 < m)
    {M A X b v : ℝ → Ω → ℝ}
    (hM : Martingale M F P) (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hPath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 m,
      X t ω = X 0 ω + M t ω + (∫ s in Ioc 0 t, b s ω) ∧ A t ω = ∫ s in Ioc 0 t, v s ω) :
    let σ := fun t : ℝ => m * t
    let hσ : Monotone σ := fun _ _ h => mul_le_mul_of_nonneg_left h hm.le
    let F' := reindexFiltration F σ hσ
    Martingale (fun t => M (σ t)) F' P ∧
      Martingale (fun t ω => M (σ t) ω ^ 2 - A (σ t) ω) F' P ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) 1,
        X (σ t) ω = X 0 ω + M (σ t) ω + (∫ s in Ioc 0 t, m * b (σ s) ω) ∧
        A (σ t) ω = ∫ s in Ioc 0 t, m * v (σ s) ω := by
  intro σ hσ F'
  refine ⟨martingale_reindex hM hσ, martingale_reindex hA hσ, ?_⟩
  filter_upwards [hPath] with ω hω
  intro t ht
  have hMt : σ t ∈ Icc 0 m := ⟨mul_nonneg hm.le ht.1, mul_le_of_le_one_right hm.le ht.2⟩
  obtain ⟨he, hv⟩ := hω (σ t) hMt
  exact ⟨he.trans (congrArg (_ + ·) (integral_Ioc_time_dilation hm ht.1 (fun s => b s ω))),
    hv.trans (integral_Ioc_time_dilation hm ht.1 (fun s => v s ω))⟩

end SBM

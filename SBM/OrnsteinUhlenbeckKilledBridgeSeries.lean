import SBM.OrnsteinUhlenbeckBridgeIntegration
import SBM.OrnsteinUhlenbeckKillingSeries

open MeasureTheory Set
open scoped Nat

namespace SBM

/-- Ordered time integrals of potential products under successive Gaussian
bridge marginals. A zero-order term has no interior bridge times. -/
noncomputable def ouBridgeInsertionTerm (A : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun _ _ _ => 1
  | n + 1 => fun t x y =>
      ∫ r in Ioo 0 t, ∫ z, A z * ouBridgeInsertionTerm A n r z y
        ∂ouBridgeMarginal (t - r) r x y

/-- Dividing the unnormalized insertion term by the free transition
amounts to conditioning each interior point on its two bridge endpoints. -/
theorem ouKernelTerm_eq_free_mul_ouBridgeInsertionTerm (A : ℝ → ℝ)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKernelTerm A n t x y =
      freeOUReferenceKernel t x y * ouBridgeInsertionTerm A n t x y := by
  induction n generalizing t x y with
  | zero => simp [ouKernelTerm, ouBridgeInsertionTerm]
  | succ n ih =>
    rw [ouKernelTerm, ouKernelInsertion, ouBridgeInsertionTerm, ← integral_const_mul]
    apply integral_congr_ae
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => ?_)
    have htr : 0 < t - r := sub_pos.mpr hr.2
    dsimp only
    rw [integral_ouBridgeMarginal htr hr.1 x y, sub_add_cancel,
      mul_div_cancel₀ _ (freeOUReferenceKernel_pos ht x y).ne']
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only; rw [ih hr.1 z y]; ring

/-- The bounded-killing series is the free Gaussian density times a series
of normalized finite-time bridge expectations. -/
theorem ouKilledReferenceKernel_eq_bridgeSeries (F : ℝ → ℝ) (B : ℝ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKilledReferenceKernel F B t x y = freeOUReferenceKernel t x y *
      (Real.exp (-(B * t)) * ∑' n, ouBridgeInsertionTerm (fun z => B - F z) n t x y) := by
  simp only [ouKilledReferenceKernel, ouKernelTerm_eq_free_mul_ouBridgeInsertionTerm _ _ ht,
    tsum_mul_left]
  ring

/-- The normalized terms obey the same exponential-series majorant as the
unnormalized terms. -/
theorem ouBridgeInsertionTerm_bounds {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouBridgeInsertionTerm A n t x y ∈ Icc 0 ((B * t) ^ n / n !) := by
  have hk := freeOUReferenceKernel_pos ht x y
  obtain ⟨hn, hb⟩ := ouKernelTerm_bounds hA hB hAB n ht x y
  rw [ouKernelTerm_eq_free_mul_ouBridgeInsertionTerm A n ht] at hn hb
  exact ⟨nonneg_of_mul_nonneg_right hn hk, (mul_le_mul_iff_right₀ hk).mp (by
    simpa only [mul_comm (freeOUReferenceKernel t x y)] using hb)⟩

end SBM

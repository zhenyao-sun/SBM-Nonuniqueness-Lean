import SBM.StoppedInteriorRate
import SBM.StoppedInteriorSourceBudget

open Filter MeasureTheory Set

namespace SBM

/-- The absolute-time stopped source and generator estimates give the
power-law interior error, after cancellation of a bounded start mass. -/
theorem interior_response_power_le
    {a t m b q c B C L M₀ terminal source generator : ℝ}
    (hm : 0 < m) (hat : a ≤ t) (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hbq : 0 < b - q) (hM : 0 ≤ M₀)
    {G : ℝ → ℝ} (hG : IntegrableOn G (Ioc a t))
    (hGb : ∀ᵐ r ∂volume.restrict (Ioc a t), G r ≤
      (C * L / c) * (m + (r - a)) ^ (b - q - 1))
    (hS : source ≤ M₀ * ((B * 2 ^ q / (c * (1 - (1 / 2 : ℝ) ^ (b - q)))) *
      (m + (t - a)) ^ (b - q)))
    (hgen : generator ≤ M₀ * (∫ r in Ioc a t, G r))
    (hweak : terminal ≤ source + generator) :
    terminal ≤ M₀ * (B * 2 ^ q / (c * (1 - (1 / 2 : ℝ) ^ (b - q))) +
      C * L / (c * (b - q))) * (m + (t - a)) ^ (b - q) := by
  have hgen' := hgen.trans (mul_le_mul_of_nonneg_left
    (integral_interior_generator_le hm hat hc hC hL hbq hG hGb) hM)
  exact (hweak.trans (add_le_add hS hgen')).trans_eq (by ring)

end SBM

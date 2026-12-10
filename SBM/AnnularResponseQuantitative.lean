import SBM.SelectionAnnularMass
import SBM.FrozenWalshCombination

open Filter MeasureTheory Set

namespace SBM

/-- The two exponential errors at the moving annulus have a
common exponent, with a coefficient independent of the scale. -/
theorem annular_gaussian_errors_le {α h θ B : ℝ} (hα : 0 < α) (hh : 0 < h) (hB : 0 ≤ B) :
    let r := h ^ θ
    let c := min (α / 2) (1 / 64)
    Real.sqrt (B * Real.exp (-α * r ^ 2 / h)) + Real.sqrt 2 * Real.exp (-(r ^ 2) / (64 * h)) ≤
      (Real.sqrt B + Real.sqrt 2) * Real.exp (-c * h ^ (2 * θ - 1)) := by
  intro r c
  have hpow : r ^ 2 / h = h ^ (2 * θ - 1) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hh.le, Real.rpow_sub hh, Real.rpow_one]
    congr 2
    ring
  have hexp (v : ℝ) : Real.sqrt (Real.exp v) = Real.exp (v / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  rw [Real.sqrt_mul hB, hexp, show -α * r ^ 2 / h / 2 = -(α / 2) * (r ^ 2 / h) by ring,
    show -(r ^ 2) / (64 * h) = -(1 / 64) * (r ^ 2 / h) by ring, hpow, add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg hh.le _))) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Real.rpow_nonneg hh.le _))) (Real.sqrt_nonneg _)

/-- On the original time coordinate, the integrated Gaussian annular
errors give the exact archived power-law annular exponent. -/
theorem annular_response_power_le {a t m θ β κ c L A R source : ℝ}
    (hm : 0 < m) (hat : a ≤ t) (hh : m + (t - a) ≤ 1) (hκ : κ < 1)
    (hc : 0 < c) (hL : 0 ≤ L) (hA : 0 ≤ A)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Ioc a t))
    (hFb : ∀ v ∈ Ioc a t, F v ≤ A * Real.exp (-c * (m + (t - a)) ^ (2 * θ - 1)) *
      (m + (v - a)) ^ (-(1 + κ) / 2))
    (hS : source ≤ L * (m + (t - a)) ^ (θ * β) +
      L * Real.exp (-c * (m + (t - a)) ^ (2 * θ - 1)))
    (hBack : R ≤ source + ∫ v in Ioc a t, F v)
    (n : ℕ) (hn : θ * β ≤ (1 - 2 * θ) * n) :
    R ≤ (L + (L + A / ((1 - κ) / 2)) * ((n.factorial : ℝ) / c ^ n)) *
      (m + (t - a)) ^ (θ * β) := by
  let G (v : ℝ) := max 0 (F (a + v))
  have hG₀ (v : ℝ) : 0 ≤ G v := le_max_left _ _
  have hGb (v : ℝ) (hv : v ∈ Ioc 0 (t - a)) :
      G v ≤ A * Real.exp (-c * (m + (t - a)) ^ (2 * θ - 1)) *
        (m + v) ^ (-(1 + κ) / 2) := by
    have he := hFb (a + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [add_sub_cancel_left] at he
    exact max_le (by have hv₀ : 0 ≤ v := hv.1.le; positivity) he
  have hF' : IntegrableOn (fun v => F (a + v)) (Ioc 0 (t - a)) := by
    have hPre : (fun r : ℝ => a + r) ⁻¹' Ioc a t = Ioc 0 (t - a) := by
      ext r
      simp only [mem_preimage, mem_Ioc]
      constructor <;> exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
    have hEmb : MeasurableEmbedding (fun r : ℝ => a + r) :=
      (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
    have hPres := (measurePreserving_add_left volume a).restrict_preimage_emb hEmb (Ioc a t)
    rw [hPre] at hPres
    exact hPres.integrable_comp_of_integrable hF
  have hG : IntegrableOn G (Ioc 0 (t - a)) := (integrable_const 0).sup hF'
  have hBack' : R ≤ source + ∫ v in Ioc 0 (t - a), G v := by
    apply hBack.trans
    apply add_le_add_left
    have he := frozen_shift_test_primitive (a := a) (sub_nonneg.mpr hat) F
    rw [show a + (t - a) = t by ring, intervalIntegral.integral_of_le hat] at he
    rw [← he]
    exact integral_mono hF' hG fun v => le_max_right _ _
  exact SelectionAnnularMass.annulus_of_stopped_backward hm (sub_nonneg.mpr hat) hh hκ hc hL hA
    (fun v _ => hG₀ v) hGb hS hBack' n hn

end SBM

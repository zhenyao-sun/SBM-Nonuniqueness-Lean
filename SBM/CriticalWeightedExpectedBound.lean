import SBM.CriticalWeightedEvolutionBound

open MeasureTheory Set Filter Function

namespace SBM

/-- Integrate the expected drift inequality of the weighted critical
test. The input expectation bound is the conserved gap mass bound. -/
theorem critical_weighted_expected_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T q ε z : ℝ} (hT : 0 ≤ T) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hz : 0 ≤ z)
    (X Y b : ℝ → Ω → ℝ)
    (hb : Measurable (uncurry b))
    (hYExp : ∀ r ∈ Icc 0 T, Integrable (Y r) P ∧ (∫ ω, Y r ω ∂P) ≤ z)
    (hH : ∀ r ∈ Icc 0 T, Integrable (fun ω => Real.exp (-X r ω) * Y r ω) P ∧
      0 ≤ (∫ ω, Real.exp (-X r ω) * Y r ω ∂P) ∧
      (∫ ω, Real.exp (-X r ω) * Y r ω ∂P) ≤ z)
    (hbI : ∀ r ∈ Ioo 0 T, Integrable (b r) P)
    (hbBounds : ∀ r ∈ Ioo 0 T, ∀ᵐ ω ∂P,
      -(q / 2 / (1 + q * (T - r) / 2)) * (Real.exp (-X r ω) * Y r ω) - ε * Y r ω ≤ b r ω ∧
        b r ω ≤ 0)
    (hbEq : ∀ r ∈ Icc 0 T,
      (∫ ω, Real.exp (-X r ω) * Y r ω ∂P) = (∫ ω, Real.exp (-X 0 ω) * Y 0 ω ∂P) +
        ∫ s in Ioo 0 r, ∫ ω, b s ω ∂P) :
    (∫ ω, Real.exp (-X 0 ω) * Y 0 ω ∂P) / (1 + q * T / 2) - (ε * z) * T ≤
      ∫ ω, Real.exp (-X T ω) * Y T ω ∂P := by
  let H (r : ℝ) := ∫ ω, Real.exp (-X r ω) * Y r ω ∂P
  let g (r : ℝ) := ∫ ω, b r ω ∂P
  have hgm : Measurable g := hb.stronglyMeasurable.integral_prod_right'.measurable
  have hM : 0 ≤ (q / 2 + ε) * z := by positivity
  have hR (r : ℝ) (hr : r ∈ Ioo 0 T) :
      -(q / 2 / (1 + q * (T - r) / 2)) * H r - ε * z ≤ g r ∧ g r ≤ 0 := by
    have hr' := Ioo_subset_Icc_self hr
    have hLo := integral_mono_ae
      ((((hH r hr').1.const_mul _).sub ((hYExp r hr').1.const_mul ε))) (hbI r hr)
      ((hbBounds r hr).mono fun _ h => h.1)
    change (∫ ω, -(q / 2 / (1 + q * (T - r) / 2)) * (Real.exp (-X r ω) * Y r ω) -
      ε * Y r ω ∂P) ≤ g r at hLo
    rw [integral_sub ((hH r hr').1.const_mul _) ((hYExp r hr').1.const_mul _),
      integral_const_mul, integral_const_mul] at hLo
    refine ⟨?_, integral_nonpos_of_ae ((hbBounds r hr).mono fun _ h => h.2)⟩
    linarith only [hLo, mul_le_mul_of_nonneg_left (hYExp r hr').2 hε]
  have hgb (r : ℝ) (hr : r ∈ Ioo 0 T) : |g r| ≤ (q / 2 + ε) * z := by
    have hRr := hR r hr
    have hden : 1 ≤ 1 + q * (T - r) / 2 := by
      have := mul_nonneg hq (sub_nonneg.mpr hr.2.le)
      linarith
    have hRate : q / 2 / (1 + q * (T - r) / 2) ≤ q / 2 :=
      div_le_self (by positivity) hden
    have hRate₀ : 0 ≤ q / 2 / (1 + q * (T - r) / 2) :=
      div_nonneg (by positivity) (zero_le_one.trans hden)
    have hh := (hH r (Ioo_subset_Icc_self hr)).2
    have hH := mul_le_mul hRate hh.2 hh.1 (show 0 ≤ q / 2 by positivity)
    rw [abs_of_nonpos hRr.2]
    linarith only [hH, hRr.1]
  have hRate : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) T),
      -(q / 2 / (1 + q * (T - r) / 2)) * (H 0 + ∫ s in Ioo 0 r, g s) - ε * z ≤ g r := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) T) measurableSet_Ioo] with r hr
    rw [← hbEq r (Ioo_subset_Icc_self hr)]
    exact (hR r hr).1
  have h := critical_weighted_evolution_lower hT hq (mul_nonneg hε hz) hM hgm hgb hRate
  rw [← hbEq T ⟨hT, le_rfl⟩] at h
  exact h

end SBM

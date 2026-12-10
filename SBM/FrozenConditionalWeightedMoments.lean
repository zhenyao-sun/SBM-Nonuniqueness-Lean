import SBM.WeightedCriticalRateMoments
import SBM.FrozenInitialConditioning

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1400000 in
/-- Conditional mass moments justify right differentiation in the
bounded initial normalization of the backward gap test. -/
theorem weighted_exponential_identity_of_initial_event
    {T A B R : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {S : Set Ω} (hS : P S ≠ 0)
    (w : Ω → ℝ) (hw : Measurable w) (hw₀ : ∀ ω, 0 ≤ w ω) (hwB : ∀ ω, w ω ≤ R)
    (X Y D C V L : ℝ → Ω → ℝ)
    (hXm : Measurable (uncurry X)) (hYm : Measurable (uncurry Y))
    (hDm : Measurable (uncurry D)) (hCm : Measurable (uncurry C)) (hVm : Measurable (uncurry V))
    (hX₀ : ∀ r ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ X r ω)
    (hY₀ : ∀ r ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ Y r ω)
    (hL : MemLp (uncurry L) 2 ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (hLi : ∀ r ∈ Icc 0 T, Integrable (L r) P)
    (hYB : ∀ r ∈ Icc 0 T, ∀ᵐ ω ∂P, |Y r ω| ≤ B * L r ω)
    (hMY : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) T)).prod P, |Y z.1 z.2| ≤ B * L z.1 z.2)
    (hRates : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) T)).prod P,
      |D z.1 z.2| ≤ A * L z.1 z.2 ∧ |C z.1 z.2| ≤ A * L z.1 z.2 ∧ |V z.1 z.2| ≤ A * L z.1 z.2)
    (hLaplace : ∀ θ ≥ 0,
      (∫ ω, Real.exp (-(X T ω + (θ * w ω) * Y T ω)) ∂P[|S]) =
        (∫ ω, Real.exp (-(X 0 ω + (θ * w ω) * Y 0 ω)) ∂P[|S]) +
        ∫ r in Ioc 0 T, ∫ ω, Real.exp (-(X r ω + (θ * w ω) * Y r ω)) *
          (D r ω + (θ * w ω) * C r ω + (θ * w ω) ^ 2 * V r ω) ∂P[|S]) :
    (∫ ω, Real.exp (-X T ω) * (w ω * Y T ω) ∂P[|S]) =
      (∫ ω, Real.exp (-X 0 ω) * (w ω * Y 0 ω) ∂P[|S]) +
        ∫ r in Ioc 0 T, ∫ ω, Real.exp (-X r ω) * (w ω * (Y r ω * D r ω - C r ω)) ∂P[|S] := by
  let Q := P[|S]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hS
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  let K := max 1 R
  let Y' (r : ℝ) (ω : Ω) := w ω * Y r ω
  let C' (r : ℝ) (ω : Ω) := w ω * C r ω
  let V' (r : ℝ) (ω : Ω) := w ω ^ 2 * V r ω
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hwK (ω : Ω) := (hwB ω).trans (le_max_right (1 : ℝ) R)
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hAC : ν.prod Q ≪ ν.prod P := Measure.AbsolutelyContinuous.prod (Measure.AbsolutelyContinuous.rfl) hQ
  have hSwapP : MeasurePreserving Prod.swap (P.prod ν) (ν.prod P) := Measure.measurePreserving_swap
  have hSwapQ : MeasurePreserving Prod.swap (ν.prod Q) (Q.prod ν) := Measure.measurePreserving_swap
  have hLq : MemLp (uncurry L) 2 (ν.prod Q) :=
    (memLp_cond_initial_event_prod ν hS (hL.comp_measurePreserving hSwapP)).comp_measurePreserving hSwapQ
  have hYb' (r : ℝ) (hr : r ∈ Icc 0 T) : ∀ᵐ ω ∂Q, |Y' r ω| ≤ (K * B) * L r ω := by
    filter_upwards [hQ.ae_le (hYB r hr)] with ω hy
    rw [show Y' r ω = w ω * Y r ω from rfl, abs_mul, abs_of_nonneg (hw₀ ω), mul_assoc]
    exact mul_le_mul (hwK ω) hy (abs_nonneg _) hK₀
  have hMY' : ∀ᵐ z ∂ν.prod Q, |Y' z.1 z.2| ≤ (K * B) * L z.1 z.2 := by
    filter_upwards [hAC.ae_le hMY] with z hy
    rw [show Y' z.1 z.2 = w z.2 * Y z.1 z.2 from rfl, abs_mul, abs_of_nonneg (hw₀ z.2), mul_assoc]
    exact mul_le_mul (hwK z.2) hy (abs_nonneg _) hK₀
  have hRates' : ∀ᵐ z ∂ν.prod Q,
      |D z.1 z.2| ≤ (K ^ 2 * A) * L z.1 z.2 ∧
        |C' z.1 z.2| ≤ (K ^ 2 * A) * L z.1 z.2 ∧ |V' z.1 z.2| ≤ (K ^ 2 * A) * L z.1 z.2 := by
    filter_upwards [hAC.ae_le hRates] with z hz
    have hAL : 0 ≤ A * L z.1 z.2 := (abs_nonneg _).trans hz.1
    have hK₂ : K ≤ K ^ 2 := by nlinarith [mul_nonneg hK₀ (sub_nonneg.mpr hK)]
    simp only [C', V', mul_assoc, abs_mul, abs_of_nonneg (hw₀ z.2), abs_of_nonneg (sq_nonneg (w z.2))]
    exact ⟨hz.1.trans (le_mul_of_one_le_left hAL (hK.trans hK₂)),
      mul_le_mul ((hwK z.2).trans hK₂) hz.2.1 (abs_nonneg _) (sq_nonneg _),
      mul_le_mul (pow_le_pow_left₀ (hw₀ z.2) (hwK z.2) 2) hz.2.2 (abs_nonneg _) (sq_nonneg _)⟩
  have hLap (θ : ℝ) (hθ : 0 ≤ θ) :
      (∫ ω, Real.exp (-(X T ω + θ * Y' T ω)) ∂Q) =
        (∫ ω, Real.exp (-(X 0 ω + θ * Y' 0 ω)) ∂Q) +
        ∫ r in Ioc 0 T, ∫ ω, Real.exp (-(X r ω + θ * Y' r ω)) *
          (D r ω + θ * C' r ω + θ ^ 2 * V' r ω) ∂Q := by
    simpa only [Y', C', V', ← mul_assoc, ← mul_pow] using hLaplace θ hθ
  have h := weighted_exponential_identity_of_mass_moments (P := Q) hT
    (mul_nonneg (sq_nonneg _) hA) (mul_nonneg hK₀ hB) X Y' D C' V' L hXm
    ((hw.comp measurable_snd).mul hYm) hDm ((hw.comp measurable_snd).mul hCm)
    (((hw.pow_const 2).comp measurable_snd).mul hVm)
    (fun t ht => hQ.ae_le (hX₀ t ht)) (fun t ht =>
      hQ.ae_le ((hY₀ t ht).mono fun ω h => mul_nonneg (hw₀ ω) h))
    hLq (fun t ht => integrable_cond_initial_event hS (hLi t ht)) hYb' hMY' hRates' hLap
  simpa only [Y', C', mul_assoc, ← mul_sub] using h

end SBM

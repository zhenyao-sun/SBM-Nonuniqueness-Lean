import SBM.PredictableDuhamel
import SBM.HeatKernelEstimates
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A uniform pointwise second moment of a predictable source gives
an L² Duhamel bound. The heat row has mass equal to the elapsed time. -/
theorem driftConvolution_secondMoment_bound {d : Field Ω}
    (hd : Measurable (fun p : Ω × SpaceTime => d p.1 p.2.1 p.2.2))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) {B : ℝ}
    (hD : ∀ p : SpaceTime, p.1 ∈ Ioo 0 t →
      Integrable (fun ω => d ω p.1 p.2 ^ 2) P ∧ (∫ ω, d ω p.1 p.2 ^ 2 ∂P) ≤ B) :
    (∀ᵐ ω ∂P, Integrable (fun p => convolutionKernel t x p * d ω p.1 p.2) intensity) ∧
      Integrable (fun ω => driftConvolution d ω t x ^ 2) P ∧
      (∫ ω, driftConvolution d ω t x ^ 2 ∂P) ≤ t ^ 2 * B := by
  let k := convolutionKernel t x
  let J (p : Ω × SpaceTime) := k p.2 * d p.1 p.2.1 p.2.2 ^ 2
  have hk : Measurable k := measurable_convolutionKernel t x
  have hk₀ (p : SpaceTime) : 0 ≤ k p := by
    by_cases h : 0 < p.1 ∧ p.1 < t
    · simp only [k, convolutionKernel, if_pos h]
      exact heatKernel_nonneg _ _
    · simp [k, convolutionKernel, h]
  have hki : Integrable k intensity := integrable_convolutionKernel t x
  have hJm : Measurable J := (hk.comp measurable_snd).mul (hd.pow_const 2)
  have hJ₀ (p : Ω × SpaceTime) : 0 ≤ J p := mul_nonneg (hk₀ p.2) (sq_nonneg _)
  have hE (p : SpaceTime) : Integrable (fun ω => J (ω, p)) P ∧
      (∫ ω, J (ω, p) ∂P) ≤ B * k p := by
    by_cases hp : p.1 ∈ Ioo 0 t
    · have hi : Integrable (fun ω => J (ω, p)) P := (hD p hp).1.const_mul (k p)
      refine ⟨hi, ?_⟩
      change (∫ ω, k p * d ω p.1 p.2 ^ 2 ∂P) ≤ _
      rw [integral_const_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hD p hp).2 (hk₀ p)
    · have hkz : k p = 0 := by simp [k, convolutionKernel, show ¬(0 < p.1 ∧ p.1 < t) from hp]
      simp only [J, hkz, zero_mul, mul_zero, integral_zero, le_rfl, and_true]
      exact integrable_zero _ _ _
  have hEI : Integrable (fun p : SpaceTime => ∫ ω, J (ω, p) ∂P) intensity := by
    refine (hki.const_mul B).mono'
      hJm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (integral_nonneg fun ω => hJ₀ (ω, p))]
      exact (hE p).2
  have hJi : Integrable J (P.prod intensity) :=
    (integrable_prod_iff' hJm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun p => (hE p).1, by
        have hn (p : Ω × SpaceTime) : ‖J p‖ = J p := Real.norm_of_nonneg (hJ₀ p)
        simpa only [hn] using hEI⟩
  have hJint : (∫ ω, ∫ p, J (ω, p) ∂intensity ∂P) ≤ B * t := by
    rw [integral_integral_swap (f := fun ω p => J (ω, p)) hJi]
    refine (integral_mono hEI (hki.const_mul B) fun p => (hE p).2).trans_eq ?_
    rw [integral_const_mul, integral_convolutionKernel ht x]
  have hPoint : ∀ᵐ ω ∂P,
      Integrable (fun p => k p * d ω p.1 p.2) intensity ∧
      driftConvolution d ω t x ^ 2 ≤ t * (∫ p, J (ω, p) ∂intensity) := by
    filter_upwards [hJi.prod_right_ae] with ω hω
    let a (p : SpaceTime) := Real.sqrt (k p)
    let b (p : SpaceTime) := a p * |d ω p.1 p.2|
    have ham : Measurable a := hk.sqrt
    have hbm : Measurable b :=
      ham.mul ((hd.comp (measurable_const.prodMk measurable_id)).abs)
    have haSq (p : SpaceTime) : a p ^ 2 = k p := Real.sq_sqrt (hk₀ p)
    have hbSq (p : SpaceTime) : b p ^ 2 = J (ω, p) := by
      rw [show b p ^ 2 = a p ^ 2 * |d ω p.1 p.2| ^ 2 by simp [b, mul_pow],
        haSq, sq_abs]
    have hia : Integrable (fun p => a p ^ 2) intensity := by simpa only [haSq] using hki
    have hib : Integrable (fun p => b p ^ 2) intensity := by simpa only [hbSq] using hω
    have haLp : MemLp a (ENNReal.ofReal 2) intensity := by
      simpa using (memLp_two_iff_integrable_sq ham.aestronglyMeasurable).2 hia
    have hbLp : MemLp b (ENNReal.ofReal 2) intensity := by
      simpa using (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).2 hib
    have hA₀ (p : SpaceTime) : 0 ≤ a p := Real.sqrt_nonneg _
    have hB₀ (p : SpaceTime) : 0 ≤ b p := mul_nonneg (hA₀ p) (abs_nonneg _)
    have hProd (p : SpaceTime) : a p * b p = |k p * d ω p.1 p.2| := by
      unfold b
      rw [← mul_assoc, ← pow_two, haSq, abs_mul, abs_of_nonneg (hk₀ p)]
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ hA₀) (ae_of_all _ hB₀) haLp hbLp
    have hKmass : (∫ p, k p ∂intensity) = t := integral_convolutionKernel ht x
    have hCS' : (∫ p, |k p * d ω p.1 p.2| ∂intensity) ≤
        Real.sqrt t * Real.sqrt (∫ p, J (ω, p) ∂intensity) := by
      simpa only [hProd, Real.rpow_two, Real.sqrt_eq_rpow, haSq, hbSq, hKmass]
        using hCS
    have ha₂ : MemLp a 2 intensity := by simpa using haLp
    have hb₂ : MemLp b 2 intensity := by simpa using hbLp
    have hiabs : Integrable (fun p => |k p * d ω p.1 p.2|) intensity := by
      have hp : Integrable (fun p => a p * b p) intensity := ha₂.integrable_mul hb₂
      simpa only [hProd] using hp
    have hm : Measurable (fun p : SpaceTime => k p * d ω p.1 p.2) :=
      hk.mul (hd.comp (measurable_const.prodMk measurable_id))
    refine ⟨hiabs.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by rw [Real.norm_eq_abs]), ?_⟩
    have hAbs := (abs_integral_le_integral_abs (f := fun p => k p * d ω p.1 p.2)).trans hCS'
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt ht,
      Real.sq_sqrt (integral_nonneg fun p => hJ₀ (ω, p))] at hSq
    exact hSq
  have hMeas : Measurable (fun ω => driftConvolution d ω t x) :=
    ((hk.comp measurable_snd).mul hd).stronglyMeasurable.integral_prod_right'.measurable
  have hDom : Integrable (fun ω => t * ∫ p, J (ω, p) ∂intensity) P :=
    hJi.integral_prod_left.const_mul t
  have hI : Integrable (fun ω => driftConvolution d ω t x ^ 2) P :=
    hDom.mono' (hMeas.pow_const 2).aestronglyMeasurable
      (hPoint.mono fun ω hω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω.2)
  refine ⟨hPoint.mono fun _ h => h.1, hI, (integral_mono_ae hI hDom (hPoint.mono fun _ h => h.2)).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hJint ht).trans_eq (by ring)

end SBM

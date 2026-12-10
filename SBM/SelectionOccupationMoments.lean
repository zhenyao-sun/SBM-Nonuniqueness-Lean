import SBM.Coefficient
import SBM.SelectionSourceTruncation
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped ENNReal

namespace SBM.SelectionOccupationMoments

open SBM.SelectionSourceTruncation

/-- The quantitative Paley–Zygmund step used at a single occupation
point, with a lower first moment and an upper second moment. -/
theorem occupationProbability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ ω, 0 ≤ X ω) (hX₂ : MemLp X 2 μ)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hmean : c ≤ ∫ ω, X ω ∂μ)
    (hsq : (∫ ω, X ω ^ 2 ∂μ) ≤ K) :
    (c / 2) ^ 2 / K ≤ μ.real {ω | c / 2 ≤ X ω} := by
  let A := {ω | c / 2 ≤ X ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hX
  have hXi := hX₂.integrable one_le_two
  have hsmall : (∫ ω in Aᶜ, X ω ∂μ) ≤ c / 2 := by
    have hb : (∫ ω in Aᶜ, X ω ∂μ) ≤ ∫ _ω in Aᶜ, c / 2 ∂μ :=
      setIntegral_mono_on hXi.integrableOn (integrable_const _).integrableOn hA.compl
        (fun _ hω => le_of_lt (lt_of_not_ge hω))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hb
    have hμ : μ.real Aᶜ ≤ 1 := by
      simpa using (measureReal_mono (μ := μ) (subset_univ Aᶜ))
    exact hb.trans (mul_le_of_le_one_right (by positivity) hμ)
  have hsplit := integral_add_compl hA hXi
  have hbig : c / 2 ≤ ∫ ω in A, X ω ∂μ := by linarith
  have hCS := integral_event_le_sqrt_moment hX₂ (ae_of_all _ hX₀) hA
  have hroot : c / 2 ≤ Real.sqrt K * Real.sqrt (μ.real A) :=
    hbig.trans (hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)))
  apply (div_le_iff₀ hK).2
  calc
    _ ≤ (Real.sqrt K * Real.sqrt (μ.real A)) ^ 2 := pow_le_pow_left₀ (by positivity) hroot 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt measureReal_nonneg, mul_comm]

/-- On the positive occupation window the regularized coefficient has
a uniform pointwise lower bound at the archived small-regularization scale. -/
theorem coefficient_on_occupation {c ξ z : ℝ} (hc : 0 < c)
    (hξ : 0 ≤ ξ) (hsmall : ξ ≤ c / 8) (hz : c / 2 ≤ z) :
    Real.sqrt (c / 2) / 2 ≤ SBM.regularizedCoeff ξ z := by
  have hz₀ : 0 ≤ z := (by positivity : 0 ≤ c / 2).trans hz
  have hroot : Real.sqrt (c / 8) = Real.sqrt (c / 2) / 2 := by
    rw [show c / 8 = (c / 2) / 4 by ring, Real.sqrt_div (by positivity : 0 ≤ c / 2)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have ha := Real.sqrt_le_sqrt hz
  have hb := Real.sqrt_le_sqrt hsmall
  rw [hroot] at hb
  linarith [(SBM.sqrt_sub_regularizedCoeff_bounds hξ hz₀).2]

/-- Cauchy–Schwarz under the finite occupation measure. -/
theorem occupation_integral_sq {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] {f : E → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hf : MemLp f 2 ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ν.real univ * ∫ x, f x ^ 2 ∂ν := by
  have h := integral_event_le_sqrt_moment hf (ae_of_all _ hf₀) MeasurableSet.univ
  rw [setIntegral_univ] at h
  calc
    _ ≤ (Real.sqrt (∫ x, f x ^ 2 ∂ν) * Real.sqrt (ν.real univ)) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg hf₀) h 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt measureReal_nonneg, mul_comm]

/-- Transfer the field moment estimates to the integrated regularized
source. The measure of the lower occupation window enters explicitly.
The product integrability of the field is sufficient for Tonelli and
for the square integrability of the integrated coefficient. -/
theorem occupation_moments {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure E} [IsFiniteMeasure ν]
    {X : Ω × E → ℝ} (hX : Measurable X) (hX₀ : ∀ p, 0 ≤ X p)
    (hXi : Integrable X (μ.prod ν)) {W : Set E} (hW : MeasurableSet W)
    {c K A ξ : ℝ} (hc : 0 < c) (hK : 0 < K) (hξ : 0 ≤ ξ) (hsmall : ξ ≤ c / 8)
    (hmean : ∀ z ∈ W, c ≤ ∫ ω, X (ω, z) ∂μ)
    (h2 : ∀ z ∈ W, MemLp (fun ω => X (ω, z)) 2 μ)
    (hsq : ∀ z ∈ W, (∫ ω, X (ω, z) ^ 2 ∂μ) ≤ K)
    (hA : (∫ z, (∫ ω, X (ω, z) ∂μ) ∂ν) ≤ A) :
    let J := fun ω => ∫ z, SBM.regularizedCoeff ξ (X (ω, z)) ∂ν
    MemLp J 2 μ ∧
      (Real.sqrt (c / 2) / 2 * ((c / 2) ^ 2 / K)) * ν.real W ≤ (∫ ω, J ω ∂μ) ∧
      (∫ ω, J ω ^ 2 ∂μ) ≤ ν.real univ * A := by
  let f := fun p : Ω × E => SBM.regularizedCoeff ξ (X p)
  let J := fun ω => ∫ z, f (ω, z) ∂ν
  have hf : Measurable f := by
    unfold f SBM.regularizedCoeff
    fun_prop
  have hf₀ : ∀ p, 0 ≤ f p := fun _ => SBM.regularizedCoeff_nonneg _ _
  have hdom (p : Ω × E) : f p ^ 2 ≤ X p := SBM.regularizedCoeff_sq_le hξ (hX₀ p)
  have hf2 : Integrable (fun p => f p ^ 2) (μ.prod ν) :=
    hXi.mono' (hf.pow_const _).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom p)
  have hfLp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2
  have hfi := hfLp.integrable one_le_two
  have hJi : Integrable J μ := hfi.integral_prod_left
  have hslice := hf2.prod_right_ae
  have hJbound : ∀ᵐ ω ∂μ, J ω ^ 2 ≤ ν.real univ * (∫ z, f (ω, z) ^ 2 ∂ν) := by
    filter_upwards [hslice] with ω hω
    have hmeas : Measurable (fun z => f (ω, z)) := hf.comp (measurable_const.prodMk measurable_id)
    exact occupation_integral_sq (fun z => hf₀ (ω, z))
      ((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hω)
  have hJ2 : Integrable (fun ω => J ω ^ 2) μ :=
    (hf2.integral_prod_left.const_mul (ν.real univ)).mono'
      (hJi.aestronglyMeasurable.pow 2) (hJbound.mono fun _ h => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h)
  refine ⟨(memLp_two_iff_integrable_sq hJi.aestronglyMeasurable).2 hJ2, ?_, ?_⟩
  · let L := Real.sqrt (c / 2) / 2
    let p := (c / 2) ^ 2 / K
    have hL : 0 ≤ L := by positivity
    have hpoint (z : E) (hz : z ∈ W) : L * p ≤ ∫ ω, f (ω, z) ∂μ := by
      let Y := fun ω => X (ω, z)
      have hY : Measurable Y := hX.comp (measurable_id.prodMk measurable_const)
      have hA : MeasurableSet {ω | c / 2 ≤ Y ω} := measurableSet_le measurable_const hY
      have hprob := occupationProbability hY (fun ω => hX₀ (ω, z))
        (h2 z hz) hc hK (hmean z hz) (hsq z hz)
      have hfi' : Integrable (fun ω => f (ω, z)) μ := by
        have hsq' : Integrable (fun ω => f (ω, z) ^ 2) μ :=
          ((h2 z hz).integrable one_le_two).mono'
            ((hf.comp (measurable_id.prodMk measurable_const)).pow_const _).aestronglyMeasurable
            (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom (ω, z))
        exact ((memLp_two_iff_integrable_sq
          (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2
          hsq').integrable one_le_two
      calc
        _ ≤ L * μ.real {ω | c / 2 ≤ Y ω} := mul_le_mul_of_nonneg_left hprob hL
        _ = ∫ _ω in {ω | c / 2 ≤ Y ω}, L ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in {ω | c / 2 ≤ Y ω}, f (ω, z) ∂μ :=
          setIntegral_mono_on (integrable_const _).integrableOn hfi'.integrableOn hA
            (fun _ hω => coefficient_on_occupation hc hξ hsmall hω)
        _ ≤ _ := integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun ω => hf₀ (ω, z)) hfi'
    change L * p * ν.real W ≤ ∫ ω, J ω ∂μ
    rw [integral_integral_swap hfi, mul_comm (L * p), ← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_mono_on (integrable_const _).integrableOn
      hfi.integral_prod_right.integrableOn hW hpoint).trans
      (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun z => integral_nonneg fun ω => hf₀ (ω, z)) hfi.integral_prod_right)
  · calc
      _ ≤ ∫ ω, ν.real univ * (∫ z, f (ω, z) ^ 2 ∂ν) ∂μ :=
        integral_mono_ae hJ2 (hf2.integral_prod_left.const_mul (ν.real univ)) hJbound
      _ = ν.real univ * (∫ p, f p ^ 2 ∂μ.prod ν) := by rw [integral_const_mul, integral_integral hf2]
      _ ≤ ν.real univ * (∫ p, X p ∂μ.prod ν) :=
        mul_le_mul_of_nonneg_left (integral_mono hf2 hXi hdom) measureReal_nonneg
      _ ≤ _ := by
        rw [integral_prod_symm _ hXi]
        exact mul_le_mul_of_nonneg_left hA measureReal_nonneg

end SBM.SelectionOccupationMoments

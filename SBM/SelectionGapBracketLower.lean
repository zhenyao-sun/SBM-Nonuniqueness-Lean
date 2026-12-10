import SBM.Coefficient
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

/-- The tested ordered gap is bounded by its noise bracket times the
local mass of the lower field, the total gap, and the regularization
error. This is the spatial estimate in the entropy argument. -/
theorem tested_gap_sq_le_bracket_on_interval
    {u v φ : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) (hφ : Measurable φ)
    (hui : Integrable u) (hvi : Integrable v) (hv₀ : ∀ x, 0 ≤ v x) (hvu : ∀ x, v x ≤ u x)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    {l r : ℝ} (hlr : l ≤ r) (hφsupp : ∀ x ∉ Icc l r, φ x = 0) {η : ℝ} (hη : 0 ≤ η) :
    (∫ x, φ x * (u x - v x)) ^ 2 ≤
      (∫ x, φ x ^ 2 * (regularizedCoeff η (u x) - regularizedCoeff η (v x)) ^ 2) *
        (4 * (∫ x in Icc l r, v x) + 2 * (∫ x, u x - v x) + 4 * η * (r - l)) := by
  let J := Icc l r
  let ν := (volume : Measure ℝ).restrict J
  let g (x : ℝ) := regularizedCoeff η (u x) - regularizedCoeff η (v x)
  let a (x : ℝ) := φ x * g x
  let b (x : ℝ) := Real.sqrt (u x + η) + Real.sqrt (v x + η)
  have hu₀ (x : ℝ) : 0 ≤ u x := (hv₀ x).trans (hvu x)
  have hGap (x : ℝ) : 0 ≤ g x := by
    simp only [g, regularizedCoeff, max_eq_left (hv₀ x), max_eq_left (hu₀ x)]
    exact sub_nonneg.mpr (sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add_right (hvu x) η)) _)
  have hab (x : ℝ) : a x * b x = φ x * (u x - v x) := by
    simp only [a, b, g, regularizedCoeff, max_eq_left (hv₀ x), max_eq_left (hu₀ x)]
    have hx := Real.sq_sqrt (add_nonneg (hu₀ x) hη)
    have hy := Real.sq_sqrt (add_nonneg (hv₀ x) hη)
    rw [mul_assoc]
    congr 1
    nlinarith
  have ha₀ (x : ℝ) : 0 ≤ a x := mul_nonneg (hφ₀ x) (hGap x)
  have hb₀ (x : ℝ) : 0 ≤ b x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have ham : Measurable a := hφ.mul ((hσ.comp hu).sub (hσ.comp hv))
  have hbm : Measurable b := ((hu.add_const η).sqrt).add ((hv.add_const η).sqrt)
  have haSq (x : ℝ) : a x ^ 2 ≤ u x - v x := by
    rw [show a x ^ 2 = φ x ^ 2 * g x ^ 2 by simp [a, mul_pow]]
    refine (mul_le_mul_of_nonneg_right
      (show φ x ^ 2 ≤ 1 from by nlinarith [mul_nonneg (hφ₀ x) (sub_nonneg.mpr (hφ₁ x))])
      (sq_nonneg _)).trans ?_
    simpa only [g, one_mul, abs_of_nonneg (sub_nonneg.mpr (hvu x))] using
      regularizedCoeff_sq_sub_le hη (hu₀ x) (hv₀ x)
  have hbSq (x : ℝ) : b x ^ 2 ≤ 4 * v x + 2 * (u x - v x) + 4 * η := by
    dsimp [b]
    nlinarith [Real.sq_sqrt (add_nonneg (hu₀ x) hη), Real.sq_sqrt (add_nonneg (hv₀ x) hη),
      sq_nonneg (Real.sqrt (u x + η) - Real.sqrt (v x + η))]
  letI : IsFiniteMeasure ν := ⟨by simp [ν, J, Real.volume_Icc]⟩
  have hgI : Integrable (fun x => u x - v x) volume := hui.sub hvi
  have haI : Integrable (fun x => a x ^ 2) volume :=
    hgI.mono' (ham.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact haSq x)
  have hBI : Integrable (fun x => 4 * v x + 2 * (u x - v x) + 4 * η) ν :=
    (((hvi.integrableOn.const_mul 4).add (hgI.integrableOn.const_mul 2))).add (integrable_const _)
  have hbI : Integrable (fun x => b x ^ 2) ν :=
    hBI.mono' (hbm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbSq x)
  have haLp : MemLp a 2 ν := (memLp_two_iff_integrable_sq ham.aestronglyMeasurable).2 haI.integrableOn
  have hbLp : MemLp b 2 ν := (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).2 hbI
  have haLp' : MemLp a (ENNReal.ofReal 2) ν := by simpa using haLp
  have hbLp' : MemLp b (ENNReal.ofReal 2) ν := by simpa using hbLp
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (ae_of_all _ ha₀) (ae_of_all _ hb₀) haLp' hbLp'
  have hCS' : (∫ x, a x * b x ∂ν) ≤
      Real.sqrt (∫ x, a x ^ 2 ∂ν) * Real.sqrt (∫ x, b x ^ 2 ∂ν) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hCS
  have hNonneg : 0 ≤ (∫ x, a x * b x ∂ν) := integral_nonneg (fun x => mul_nonneg (ha₀ x) (hb₀ x))
  have hSq := pow_le_pow_left₀ hNonneg hCS' 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hSq
  have hMassBound : (∫ x, b x ^ 2 ∂ν) ≤
      4 * (∫ x in J, v x) + 2 * (∫ x, u x - v x) + 4 * η * (r - l) := by
    refine (integral_mono hbI hBI hbSq).trans ?_
    have hL : (∫ x, u x - v x ∂ν) ≤ ∫ x, u x - v x :=
      setIntegral_le_integral hgI (ae_of_all _ fun x => sub_nonneg.mpr (hvu x))
    have h1 : Integrable (fun x => 4 * v x) ν := hvi.integrableOn.const_mul 4
    have h2 : Integrable (fun x => 2 * (u x - v x)) ν := hgI.integrableOn.const_mul 2
    have h12 : Integrable (fun x => 4 * v x + 2 * (u x - v x)) ν := h1.add h2
    rw [integral_add h12 (integrable_const _), integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
    have hlen : ν.real univ = r - l := by
      simp [ν, J, Measure.real, Real.volume_Icc, sub_nonneg.mpr hlr]
    rw [hlen]
    linarith
  have hAFull : (∫ x, a x ^ 2 ∂ν) = ∫ x, a x ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    simp [a, hφsupp x hx]
  have hABFull : (∫ x, a x * b x ∂ν) = ∫ x, φ x * (u x - v x) := by
    simp_rw [hab]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hφsupp x hx]
  rw [hABFull, hAFull] at hSq
  exact hSq.trans (by
    simp only [a, mul_pow]
    exact mul_le_mul_of_nonneg_left hMassBound (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The tested ordered gap is bounded by its noise bracket times the
local mass of the lower field, the total gap, and the regularization
error. This is the spatial estimate in the entropy argument. -/
theorem tested_gap_sq_le_bracket
    {u v φ : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) (hφ : Measurable φ)
    (hui : Integrable u) (hvi : Integrable v) (hv₀ : ∀ x, 0 ≤ v x) (hvu : ∀ x, v x ≤ u x)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    (hφsupp : ∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) {η : ℝ} (hη : 0 ≤ η) :
    (∫ x, φ x * (u x - v x)) ^ 2 ≤
      (∫ x, φ x ^ 2 * (regularizedCoeff η (u x) - regularizedCoeff η (v x)) ^ 2) *
        (4 * (∫ x in Icc (-1 : ℝ) 1, v x) + 2 * (∫ x, u x - v x) + 8 * η) := by
  have h := tested_gap_sq_le_bracket_on_interval hu hv hφ hui hvi hv₀ hvu hφ₀ hφ₁
    (show (-1 : ℝ) ≤ 1 by norm_num) hφsupp hη
  convert h using 2
  ring

/-- A square-root bound on the second derivative controls the tested
heat generator by the geometric mean of tested and total gap masses. -/
theorem tested_gap_generator_abs_le
    {Z φ ψ : ℝ → ℝ} (hZ : Integrable Z) (hφ : Measurable φ) (hψ : Measurable ψ)
    {C : ℝ} (hC : 0 ≤ C) (hZ₀ : ∀ x, 0 ≤ Z x)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    (hψB : ∀ x, |ψ x| ≤ C * Real.sqrt (φ x)) :
    |∫ x, ψ x * Z x| ≤ C * Real.sqrt ((∫ x, φ x * Z x) * (∫ x, Z x)) := by
  let A (x : ℝ) := Real.sqrt (φ x * Z x)
  let B (x : ℝ) := Real.sqrt (Z x)
  have hZ' : AEMeasurable Z volume := hZ.aemeasurable
  have hAm' : AEStronglyMeasurable A volume := (hφ.aemeasurable.mul hZ').sqrt.aestronglyMeasurable
  have hBm : AEStronglyMeasurable B volume := hZ'.sqrt.aestronglyMeasurable
  have hA (x : ℝ) : A x ^ 2 = φ x * Z x := Real.sq_sqrt (mul_nonneg (hφ₀ x) (hZ₀ x))
  have hB (x : ℝ) : B x ^ 2 = Z x := Real.sq_sqrt (hZ₀ x)
  have hφZ : Integrable (fun x => φ x * Z x) :=
    hZ.bdd_mul hφ.aestronglyMeasurable ⟨1, fun x => (Real.norm_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)⟩
  have hALp : MemLp A 2 volume := (memLp_two_iff_integrable_sq hAm').2 (by simpa only [hA] using hφZ)
  have hBLp : MemLp B 2 volume := (memLp_two_iff_integrable_sq hBm).2 (by simpa only [hB] using hZ)
  have hAB : Integrable (fun x => A x * B x) := hALp.integrable_mul hBLp
  have hPt (x : ℝ) : |ψ x * Z x| ≤ C * (A x * B x) := by
    rw [abs_mul, abs_of_nonneg (hZ₀ x)]
    refine (mul_le_mul_of_nonneg_right (hψB x) (hZ₀ x)).trans_eq ?_
    unfold A B
    rw [Real.sqrt_mul (hφ₀ x), mul_assoc, mul_assoc, Real.mul_self_sqrt (hZ₀ x)]
  have hI : Integrable (fun x => ψ x * Z x) := (hAB.const_mul C).mono'
    (hψ.aestronglyMeasurable.mul hZ.aestronglyMeasurable)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hPt x))
  have hALp' : MemLp A (ENNReal.ofReal 2) volume := by simpa using hALp
  have hBLp' : MemLp B (ENNReal.ofReal 2) volume := by simpa using hBLp
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => (show 0 ≤ A x from Real.sqrt_nonneg _))
    (ae_of_all _ fun x => (show 0 ≤ B x from Real.sqrt_nonneg _)) hALp' hBLp'
  have hCS' : (∫ x, A x * B x) ≤ Real.sqrt ((∫ x, φ x * Z x) * (∫ x, Z x)) := by
    rw [Real.sqrt_mul (integral_nonneg fun x => mul_nonneg (hφ₀ x) (hZ₀ x))]
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hA, hB] using hCS
  refine abs_integral_le_integral_abs.trans ((integral_mono hI.abs (hAB.const_mul _) hPt).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hCS' hC

end SBM

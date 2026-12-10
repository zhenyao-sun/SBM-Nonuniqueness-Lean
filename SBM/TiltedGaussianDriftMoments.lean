import SBM.GaussianIncrementMoments
import SBM.LikelihoodMomentBounds

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integral_abs_gaussian_le {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) : (∫ ω, |X ω| ∂P) ≤ Real.sqrt v := by
  have hLp := (memLp_of_gaussian_increment hX 2 (by simp)).norm
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp (μ := P)
    (f := fun ω => |X ω|) (g := fun _ => 1)
    (ae_of_all _ (fun _ => abs_nonneg _)) (ae_of_all _ (fun _ => zero_le_one))
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hLp)
    (by simpa using memLp_const (μ := P) (p := 2) (1 : ℝ))
  simpa only [← Real.sqrt_eq_rpow, Real.rpow_two, mul_one, sq_abs, one_pow,
    integral_const, measureReal_univ_eq_one, one_smul, Real.sqrt_one,
    integral_sq_of_gaussian_increment hX] using h

/-- A bounded drift preserves local moment integrability and provides
quantitative error bounds for the centered square and third moment
under a bounded likelihood. -/
theorem likelihood_gaussian_drift_moments {L X D : Ω → ℝ}
    (hL : Measurable L) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hLi : Integrable L P) (hLmean : (∫ ω, L ω ∂P) = 1)
    {M : ℝ} (hM : 0 ≤ M) (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (hDm : Measurable D)
    {B : ℝ} (hB : 0 ≤ B) (hD : ∀ᵐ ω ∂P, |D ω| ≤ B) :
    let Q := likelihoodMeasure P L
    Integrable (X - D) Q ∧
    Integrable (fun ω => (X ω - D ω) ^ 2) Q ∧
    Integrable (fun ω => |X ω - D ω| ^ 3) Q ∧
    (∫ ω, |(X ω - D ω) ^ 2 - X ω ^ 2| ∂Q) ≤
      2 * B * (M * Real.sqrt v) + B ^ 2 ∧
    (∫ ω, |X ω - D ω| ^ 3 ∂Q) ≤
      4 * (M * (Real.sqrt 3 * (v : ℝ) * Real.sqrt v) + B ^ 3) := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hLmean
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hXp := memLp_of_gaussian_increment hX 1 (by simp)
  have hXi := hXp.integrable (le_refl _)
  have hX2 := (memLp_sq_of_gaussian_increment hX).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hX3 : Integrable (fun ω => |X ω| ^ 3) P := by
    simpa only [Real.norm_eq_abs] using
      (memLp_of_gaussian_increment hX 3 (by simp)).integrable_norm_pow' (p := 3)
  have hD' := hD.filter_mono hQP.ae_le
  have hDi : Integrable D Q :=
    (integrable_const B).mono' hDm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hD')
  have hXq := (integrable_likelihoodMeasure_of_bounded hL hL₀ hLb hXi).1
  have hX2q := (integrable_likelihoodMeasure_of_bounded hL hL₀ hLb hX2).1
  have hX3q := (integrable_likelihoodMeasure_of_bounded hL hL₀ hLb hX3).1
  have habs := (integral_likelihoodMeasure_le_of_bound hL hL₀ hLb hXi.abs
      (ae_of_all _ fun _ => abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (integral_abs_gaussian_le hX) hM)
  have hcube := (integral_likelihoodMeasure_le_of_bound hL hL₀ hLb hX3
      (ae_of_all _ fun _ => by positivity)).trans
    (mul_le_mul_of_nonneg_left (integral_abs_cube_of_gaussian_increment_le hX) hM)
  have hZi := hXq.sub hDi
  have hdiff (ω : Ω) (hω : |D ω| ≤ B) :=
    pow_drift_perturbation_le (x := X ω) (d := D ω) hω
  have henv₂ := (hXq.abs.const_mul (2 * B)).add (integrable_const (B ^ 2))
  have henv₃ := (hX3q.add (integrable_const (B ^ 3))).const_mul 4
  have hZm := hZi.aestronglyMeasurable.aemeasurable
  have hMdiff : AEStronglyMeasurable (fun ω => (X ω - D ω) ^ 2 - X ω ^ 2) Q :=
    (hZm.pow_const 2).aestronglyMeasurable.sub hX2q.aestronglyMeasurable
  have hidiff : Integrable (fun ω => (X ω - D ω) ^ 2 - X ω ^ 2) Q := by
    apply henv₂.mono' hMdiff
    filter_upwards [hD'] with ω hω
    exact (hdiff ω hω).1
  have hi₂ : Integrable (fun ω => (X ω - D ω) ^ 2) Q := by
    apply (hidiff.add hX2q).congr
    exact ae_of_all _ fun ω => sub_add_cancel _ _
  have hi₃ : Integrable (fun ω => |X ω - D ω| ^ 3) Q := by
    apply henv₃.mono' (((continuous_abs.measurable.comp_aemeasurable hZm).pow_const 3).aestronglyMeasurable)
    filter_upwards [hD'] with ω hω
    change ‖|X ω - D ω| ^ 3‖ ≤ 4 * (|X ω| ^ 3 + B ^ 3)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    exact (hdiff ω hω).2
  refine ⟨hZi, hi₂, hi₃, ?_, ?_⟩
  · have h := integral_mono_ae hidiff.abs henv₂ (hD'.mono fun ω hω => (hdiff ω hω).1)
    refine h.trans ?_
    rw [integral_add' (hXq.abs.const_mul (2 * B)) (integrable_const _), integral_const_mul,
      integral_const, measureReal_univ_eq_one, one_smul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left habs (by positivity)) _
  · have h := integral_mono_ae hi₃ henv₃ (hD'.mono fun ω hω => (hdiff ω hω).2)
    refine h.trans ?_
    rw [integral_const_mul, integral_add' hX3q (integrable_const _),
      integral_const, measureReal_univ_eq_one, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hcube _) (by norm_num)

end SBM

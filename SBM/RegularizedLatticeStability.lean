import SBM.RegularizedContinuumKernelMild
import SBM.SelectionLatticeInitialError
import SBM.RegularizedMoments

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

open SelectionWalshKernelStability SelectionLatticeMild SelectionLatticeMildKernel
open SelectionLatticeWalshCells

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

private theorem weighted_sq_le_of_abs {a t C : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {X : Ω → ℝ} (hX : Measurable X) (hBound : ∀ ω, |X ω| ≤ C) :
    Integrable (fun ω => X ω ^ 2) P ∧ weightedMeanSquare P a t X ≤ C ^ 2 := by
  have hPt (ω : Ω) : X ω ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBound ω) 2
  have hInt : Integrable (fun ω => X ω ^ 2) P := (integrable_const (C ^ 2)).mono'
    (hX.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPt ω)
  refine ⟨hInt, ?_⟩
  have hE : (∫ ω, X ω ^ 2 ∂P) ≤ C ^ 2 := by
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono hInt (integrable_const (C ^ 2)) hPt
  have hexp : Real.exp (-a * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht)
  exact (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (sq_nonneg _) hexp)

private theorem regularized_coeff_uniform_sq {η : ℝ} (hη : 0 ≤ η)
    {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (hi : Integrable (fun ω => X ω ^ 2) P)
    (hB : (∫ ω, X ω ^ 2 ∂P) ≤ B) :
    Integrable (fun ω => regularizedCoeff η (X ω) ^ 2) P ∧
      (∫ ω, regularizedCoeff η (X ω) ^ 2 ∂P) ≤ 1 + B := by
  have hp (ω : Ω) : regularizedCoeff η (X ω) ^ 2 ≤ 1 + X ω ^ 2 :=
    (regularizedCoeff_sq_le_abs hη _).trans (by
      nlinarith only [sq_abs (X ω), sq_nonneg (|X ω| - 1)])
  have hσ : Measurable (fun ω => regularizedCoeff η (X ω)) :=
    (Real.continuous_sqrt.measurable.comp ((hX.max (measurable_const (a := (0 : ℝ)))).add_const η)).sub_const
      (Real.sqrt η)
  have hσ₂ : Measurable (fun ω => regularizedCoeff η (X ω) ^ 2) := hσ.pow_const 2
  have hd : Integrable (fun ω => 1 + X ω ^ 2) P := (integrable_const (1 : ℝ)).add hi
  have hj := hd.mono' hσ₂.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp ω)
  refine ⟨hj, (integral_mono hj hd hp).trans ?_⟩
  rw [integral_add (integrable_const _) hi, integral_const, measureReal_univ_eq_one, one_smul]
  exact add_le_add_left hB 1

/-- The actual cell-extended lattice mild equation satisfies all the
common-noise stability hypotheses when its deterministic initial and
source evaluation errors satisfy the stated budgets. -/
theorem lattice_comparisonInputs_of_errors
    {η h T : ℝ} (hη : 0 ≤ η) (hh : 0 < h) (hT : 0 ≤ T)
    {f : ℝ → ℝ} {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b u v : Field Ω}
    (hu : SelectionLatticeMild.IsLatticeMild W h (regularizedCoeff η)
      (fun j => f (h * (j : ℝ))) b u)
    (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    (hv : Measurable[F.predictable] (fun p : Ω × SpaceTime => v p.1 p.2.1 p.2.2))
    (hv₀ : ∀ x, ∀ᵐ ω ∂P, v ω 0 x = f x)
    (hvMild : ∀ t ∈ Ioc 0 T, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η v t x ∧
      ∀ᵐ ω ∂P, v ω t x = heatFlow f t x + W.walshIntegral.integral g ω +
        driftConvolution b ω t x)
    {B a ρ εK εI εS : ℝ} (ha : 0 ≤ a)
    (hB : ∀ t ∈ Icc 0 T, ∀ x,
      Integrable (fun ω => v ω t x ^ 2) P ∧ (∫ ω, v ω t x ^ 2 ∂P) ≤ B)
    (hGain : ∀ (t : Icc (0 : ℝ) T) x,
      Integrable (weightedRow a t (centeredRow h t x)) intensity ∧
      (∫ p, weightedRow a t (centeredRow h t x) p ∂intensity) ≤ ρ)
    (hRow : ∀ (t : Icc (0 : ℝ) T) x,
      Integrable (fun p => (centeredRow h t x p - convolutionKernel t x p) ^ 2) intensity ∧
      (∫ p, (centeredRow h t x p - convolutionKernel t x p) ^ 2 ∂intensity) ≤ εK)
    (hInitial : ∀ (t : Icc (0 : ℝ) T) x,
      |initialFlow h (fun j => f (h * (j : ℝ))) t (cellIndex h x) - heatFlow f t x| ≤ εI)
    (hSource : ∀ (t : Icc (0 : ℝ) T) x ω,
      |sourceFlow h b ω t (cellIndex h x) - driftConvolution b ω t x| ≤ εS) :
    ComparisonInputs (hu.kernelMild hh (fun _ => hBf _))
      (W.continuumKernelMild f b v hv₀ hvMild) a ρ εK (εI ^ 2) (εS ^ 2) (1 + B) := by
  have huM := hu.1.mono F.predictable_le le_rfl
  have hvM := hv.mono F.predictable_le le_rfl
  obtain ⟨K, hK⟩ := hu.2.2.2.1 T hT
  have hKL (t : Icc (0 : ℝ) T) (x : ℝ) :
      Integrable (fun ω => (u ω t x - v ω t x) ^ 2) P := by
    have hi : Measurable (fun ω => u ω t x) :=
      huM.comp (measurable_id.prodMk (measurable_const (a := ((t : ℝ), x))))
    have hj : Measurable (fun ω => v ω t x) :=
      hvM.comp (measurable_id.prodMk (measurable_const (a := ((t : ℝ), x))))
    have hi₂ := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 (hK t t.property x).1
    have hj₂ := (memLp_two_iff_integrable_sq hj.aestronglyMeasurable).2 (hB t t.property x).1
    exact (memLp_two_iff_integrable_sq (hi.sub hj).aestronglyMeasurable).1 (hi₂.sub hj₂)
  refine ⟨fun t x => ⟨measurable_centeredRow hh t x, measurable_convolutionKernel t x⟩,
    ?_, hGain, hRow, huM.sub hvM, ?_, hKL, ?_, ?_, ?_, ?_⟩
  · intro t x z hz
    refine ⟨centeredRow_support hz, ?_⟩
    have hn : ¬(0 < z.1 ∧ z.1 < (t : ℝ)) := fun he => hz ⟨he.1.le, he.2.le⟩
    simp [convolutionKernel, hn]
  · exact (Real.continuous_sqrt.measurable.comp ((hvM.max measurable_const).add_const η)).sub_const _
  · refine ⟨2 * K + 2 * B, fun t x => ?_⟩
    have hi : Integrable (fun ω => 2 * u ω t x ^ 2) P :=
      ((hK t t.property x).1.const_mul 2)
    have hj : Integrable (fun ω => 2 * v ω t x ^ 2) P :=
      ((hB t t.property x).1.const_mul 2)
    have hsq (ω : Ω) : (u ω t x - v ω t x) ^ 2 ≤ 2 * u ω t x ^ 2 + 2 * v ω t x ^ 2 := by
      nlinarith [sq_nonneg (u ω t x + v ω t x)]
    have hSum : Integrable (fun ω => 2 * u ω t x ^ 2 + 2 * v ω t x ^ 2) P := hi.add hj
    have hE := integral_mono (hKL t x) hSum hsq
    rw [integral_add hi hj, integral_const_mul, integral_const_mul] at hE
    have hExp : Real.exp (-a * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) t.property.1)
    unfold weightedMeanSquare
    exact (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hExp).trans
      (hE.trans (add_le_add (mul_le_mul_of_nonneg_left (hK t t.property x).2 (by norm_num))
        (mul_le_mul_of_nonneg_left (hB t t.property x).2 (by norm_num))))
  · intro t x
    exact regularized_coeff_uniform_sq hη
      (hvM.comp (measurable_id.prodMk (measurable_const (a := ((t : ℝ), x)))))
      (hB t t.property x).1 (hB t t.property x).2
  · intro t x
    have hm : Measurable (fun _ : Ω => initialFlow h (fun j => f (h * (j : ℝ))) t
        (cellIndex h x) - heatFlow f t x) := measurable_const
    exact weighted_sq_le_of_abs ha t.property.1 hm (fun _ => hInitial t x)
  · intro t x
    have hM := hb.mono F.predictable_le le_rfl
    have hm1 : Measurable (fun ω => sourceFlow h b ω t (cellIndex h x)) := by
      have hr : Measurable (fun z : Ω × SpaceTime => centeredRow h t x z.2) :=
        (measurable_centeredRow hh t x).comp measurable_snd
      exact (hr.mul hM).stronglyMeasurable.integral_prod_right'.measurable
    have hm2 : Measurable (fun ω => driftConvolution b ω t x) :=
      ((F.predictable_driftConvolution b hb).mono F.predictable_le le_rfl).comp
        (measurable_id.prodMk (measurable_const (a := ((t : ℝ), x))))
    exact weighted_sq_le_of_abs ha t.property.1 (hm1.sub hm2) (hSource t x)

end SBM

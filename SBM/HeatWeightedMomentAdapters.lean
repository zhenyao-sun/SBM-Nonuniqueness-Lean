import SBM.TemperedWeightedSupMoments
import SBM.TemperedMarginalHeatTranslation
import SBM.QuantitativeConvolutionIncrements

open MeasureTheory Set
open scoped ENNReal

namespace SBM

open private bddAbove_weightedSlab from SBM.TemperedWeightedSupMoments

/-- Convert the deterministic squared energy to the extended-valued form
used by the square-root Walsh moment bounds. -/
theorem lintegral_sq_enorm_eq_ofReal_integral_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf : Integrable (fun z ↦ f z ^ (2 : ℕ)) ν) :
    (∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ) ∂ν) = ENNReal.ofReal (∫ z, f z ^ (2 : ℕ) ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp_rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem lintegral_sq_enorm_convolutionKernel {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (∫⁻ z, ‖convolutionKernel t x z‖ₑ ^ (2 : ℕ) ∂intensity) =
      ENNReal.ofReal (Real.sqrt t / Real.sqrt Real.pi) := by
  rw [lintegral_sq_enorm_eq_ofReal_integral_sq (integrable_sq_convolutionKernel ht x),
    integral_sq_convolutionKernel ht]

theorem lintegral_sq_enorm_sub_convolutionKernel_le {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℝ) :
    (∫⁻ z, ‖convolutionKernel t x z - convolutionKernel s y z‖ₑ ^ (2 : ℕ) ∂intensity) ≤
      ENNReal.ofReal (8 * (Real.sqrt Real.pi)⁻¹ * (|x - y| + Real.sqrt |t - s|)) := by
  rw [lintegral_sq_enorm_eq_ofReal_integral_sq (integrable_sq_sub_convolutionKernel hs ht x y)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total s t with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using
      integral_sq_sub_convolutionKernel_joint_le hs h x y
  · have he (z : SpaceTime) : (convolutionKernel t x z - convolutionKernel s y z) ^ 2 =
        (convolutionKernel s y z - convolutionKernel t x z) ^ 2 := by ring
    simp_rw [he, abs_sub_comm x y, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact integral_sq_sub_convolutionKernel_joint_le ht h y x

private theorem weightedSup_nonneg_path (u : TemperedPathSpace) {T μ : ℝ}
    (hT : 0 ≤ T) (hμ : 0 < μ) : 0 ≤ weightedSup μ T u.testedValue := by
  let z : TemperedSlab T := (⟨0, le_rfl, hT⟩, 0)
  exact (show 0 ≤ weight μ (u.testedValue z.1.val) z.2 by unfold weight; positivity).trans
    (le_ciSup (bddAbove_weightedSlab u T μ hμ) z)

/-- Adding a fixed bounded heat path preserves every weighted-supremum
moment proved for the centered field. -/
theorem integrable_weightedSup_rpow_boundedHeatTranslate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    {Z : Ω → TemperedPathSpace} (hZ : Measurable Z)
    (f : ℝ → ℝ) (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    {T μ p : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ) (hp : 1 ≤ p)
    (hi : Integrable (fun ω ↦ weightedSup μ T (Z ω).testedValue ^ p) P) :
    Integrable (fun ω ↦ weightedSup μ T ((boundedHeatPath f hf hM).translate (Z ω)).testedValue ^ p) P := by
  let v := boundedHeatPath f hf hM
  let A (ω : Ω) := weightedSup μ T (Z ω).testedValue
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hA (ω : Ω) : 0 ≤ A ω := weightedSup_nonneg_path (Z ω) hT hμ
  have hB (u : TemperedPathSpace) : weightedSup μ T (v.translate u).testedValue ≤
      M + weightedSup μ T u.testedValue := by
    letI : Nonempty (TemperedSlab T) := ⟨(⟨0, le_rfl, hT⟩, 0)⟩
    apply ciSup_le
    intro a
    let z : TemperedSurfaceDomain := (⟨a.1, a.1.property.1⟩, a.2)
    have he : (v.translate u).testedValue a.1.val a.2 = heatFlow f a.1.val a.2 + u.testedValue a.1.val a.2 := by
      simp only [TemperedPathSpace.testedValue, TemperedSurface.asPath_of_nonneg _ a.1.property.1]
      change (v.translate u).eval z = _
      rw [TemperedPathSpace.eval_translate, eval_boundedHeatPath]
      rfl
    have hW : Real.exp (-μ * |a.2|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (abs_nonneg _))
    have hu := le_ciSup (bddAbove_weightedSlab u T μ hμ) a
    change Real.exp (-μ * |a.2|) * |(v.translate u).testedValue a.1.val a.2| ≤ _
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [mul_add]
    apply add_le_add _ hu
    exact (mul_le_mul_of_nonneg_right hW (abs_nonneg _)).trans
      (by simpa only [one_mul] using abs_heatFlow_le hf.measurable hM a.1.val a.2)
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ p * (M ^ p + A ω ^ p)) P :=
    ((integrable_const (M ^ p)).add hi).const_mul _
  refine hdom.mono' (((Real.continuous_rpow_const (zero_le_one.trans hp)).measurable.comp
      (measurable_temperedWeightedSup hT hμ)).comp
      ((v.continuous_translate.measurable).comp hZ)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω ↦ ?_
  have h₀ := weightedSup_nonneg_path (v.translate (Z ω)) hT hμ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h₀ _)]
  refine (Real.rpow_le_rpow h₀ (hB (Z ω)) (zero_le_one.trans hp)).trans ?_
  have hmax : 0 ≤ max M (A ω) := hM₀.trans (le_max_left _ _)
  have hsum : M + A ω ≤ 2 * max M (A ω) := by
    linarith [le_max_left M (A ω), le_max_right M (A ω)]
  calc
    _ ≤ (2 * max M (A ω)) ^ p :=
      Real.rpow_le_rpow (add_nonneg hM₀ (hA ω)) hsum (zero_le_one.trans hp)
    _ = (2 : ℝ) ^ p * (max M (A ω)) ^ p := Real.mul_rpow (by norm_num) hmax
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total M (A ω) with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hM₀ _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (hA ω) _)

private theorem heatFlow_neg_data (f : ℝ → ℝ) (t x : ℝ) :
    heatFlow (fun y ↦ -f y) t x = -heatFlow f t x := by
  unfold heatFlow
  split <;> simp [mul_neg, integral_neg]

/-- Evaluation of the centered path subtracts exactly the deterministic heat
flow, including at time zero. -/
theorem eval_boundedHeatCenter (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (u : TemperedPathSpace) (z : TemperedSurfaceDomain) :
    ((boundedHeatPath (fun x ↦ -f x) hf.neg
      (fun x ↦ by simpa only [abs_neg] using hM x)).translate u).eval z =
      u.eval z - heatFlow f z.1 z.2 := by
  rw [TemperedPathSpace.eval_translate, eval_boundedHeatPath, heatFlow_neg_data]
  ring

/-- Rectangle moments of the heat-centered law give the solution's
weighted-supremum moment on its original probability space. -/
theorem integrable_weightedSup_rpow_of_centeredHeatPathLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    {X : Ω → TemperedPathSpace} (hX : Measurable X)
    (f : ℝ → ℝ) (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    {q : ℝ} (hq : 8 < q)
    (hm : ArchivedMarginalRectangleMoments
      (fun _ : Unit ↦ P.map ((boundedHeatPath (fun x ↦ -f x) hf.neg
        (fun x ↦ by simpa only [abs_neg] using hM x)).translate ∘ X)) q)
    {T μ p : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ) (hp : 1 ≤ p) (hpq : p < q) :
    Integrable (fun ω ↦ weightedSup μ T (X ω).testedValue ^ p) P := by
  let v := boundedHeatPath f hf hM
  let v' := boundedHeatPath (fun x ↦ -f x) hf.neg (fun x ↦ by simpa only [abs_neg] using hM x)
  let Z := v'.translate ∘ X
  have hZ : Measurable Z := v'.continuous_translate.measurable.comp hX
  have hcenter := integrable_weightedSup_rpow_of_temperedPathLaw hZ hq hm hT hμ hp hpq
  have hback (ω : Ω) : v.translate (Z ω) = X ω := by
    apply TemperedPathSpace.eval_injective
    funext z
    change (v.translate (v'.translate (X ω))).eval z = _
    rw [TemperedPathSpace.eval_translate, eval_boundedHeatPath, eval_boundedHeatCenter f hf hM]
    ring
  have he := integrable_weightedSup_rpow_boundedHeatTranslate hZ f hf hM hT hμ hp hcenter
  change Integrable (fun ω ↦ weightedSup μ T (v.translate (Z ω)).testedValue ^ p) P at he
  simpa only [hback] using he

end SBM

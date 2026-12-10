import SBM.WhiteNoise
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SBM

private theorem integral_sq_fin_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {g : ι → α → ℝ} (hg : ∀ i, MemLp (g i) 2 μ) :
    (∫ x, (∑ i, g i x) ^ 2 ∂μ) = ∑ i, ∑ j, ∫ x, g i x * g j x ∂μ := by
  classical
  have hp (i j : ι) : Integrable (fun x => g i x * g j x) μ :=
    (hg i).integrable_mul (hg j)
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hp i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ (fun j _ => hp i j)

/-- Finite sums of predictable rectangles satisfy the full Walsh isometry.
The random coefficient on each rectangle uses information at its start. -/
theorem WhiteNoise.integral_sq_predictable_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {ι : Type*} [Fintype ι] (R : ι → Rectangle) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable[F.filtration (R i).start] (X i))
    (hLp : ∀ i, MemLp (X i) 2 P) :
    (∫ ω, (∑ i, X i ω * W.value (R i) ω) ^ 2 ∂P) =
      ∫ z, (∑ i, X i z.1 * (R i).region.indicator (fun _ => 1) z.2) ^ 2
        ∂noiseProductMeasure P := by
  classical
  let G : ι → Ω × SpaceTime → ℝ :=
    fun i z => X i z.1 * (R i).region.indicator (fun _ => 1) z.2
  have hInd {S : Set SpaceTime} (hm : MeasurableSet S) (hfin : intensity S < ∞) :
      Integrable (S.indicator (fun _ => (1 : ℝ))) intensity := by
    rw [integrable_indicator_iff hm]
    letI : IsFiniteMeasure (intensity.restrict S) := ⟨by simpa using hfin⟩
    exact integrable_const _
  have hG (i : ι) : MemLp (G i) 2 (noiseProductMeasure P) := by
    have hR := hInd (R i).measurableSet_region (R i).intensity_region_lt_top
    have hX' := (hX i).mono (F.filtration.le _) le_rfl
    have hGmeas : Measurable (G i) := hX'.comp measurable_fst |>.mul
      (measurable_const.indicator (R i).measurableSet_region |>.comp measurable_snd)
    rw [memLp_two_iff_integrable_sq hGmeas.aestronglyMeasurable]
    convert (hLp i).integrable_sq.mul_prod hR using 1
    ext z
    change (X i z.1 * (R i).region.indicator (fun _ => (1 : ℝ)) z.2) ^ 2 =
      X i z.1 ^ 2 * (R i).region.indicator (fun _ => (1 : ℝ)) z.2
    by_cases hz : z.2 ∈ (R i).region <;> simp [Set.indicator, hz]
  rw [integral_sq_fin_sum (fun i => W.memLp_mul_value_of_past (R i) (hX i) (hLp i)),
    integral_sq_fin_sum hG]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [W.integral_mul_predictable_rectangles (R i) (R j) (hX i) (hX j) (hLp i) (hLp j)]
  have hpoint (z : Ω × SpaceTime) : G i z * G j z =
      (X i z.1 * X j z.1) * ((R i).region ∩ (R j).region).indicator (fun _ => 1) z.2 := by
    by_cases hi : z.2 ∈ (R i).region <;> by_cases hj : z.2 ∈ (R j).region <;>
      simp [G, Set.indicator, hi, hj]
  symm
  change (∫ z, G i z * G j z ∂noiseProductMeasure P) = _
  simp_rw [hpoint]
  rw [noiseProductMeasure, integral_prod_mul (fun ω => X i ω * X j ω)
    (((R i).region ∩ (R j).region).indicator (fun _ => 1)),
    integral_indicator_const (1 : ℝ) ((R i).measurableSet_region.inter (R j).measurableSet_region)]
  simp [rectangleCovariance, measureReal_def, smul_eq_mul]

/-- The stochastic sum of elementary integrands is invariant under
almost-everywhere equality of their space-time representatives. -/
theorem WhiteNoise.predictable_sum_congr_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ι → Rectangle) (S : κ → Rectangle) (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ)
    (hX : ∀ i, Measurable[F.filtration (R i).start] (X i))
    (hY : ∀ j, Measurable[F.filtration (S j).start] (Y j))
    (hXLp : ∀ i, MemLp (X i) 2 P) (hYLp : ∀ j, MemLp (Y j) 2 P)
    (heq : ∀ᵐ z ∂noiseProductMeasure P,
      (∑ i, X i z.1 * (R i).region.indicator (fun _ => 1) z.2) =
        ∑ j, Y j z.1 * (S j).region.indicator (fun _ => 1) z.2) :
    ∀ᵐ ω ∂P, (∑ i, X i ω * W.value (R i) ω) = ∑ j, Y j ω * W.value (S j) ω := by
  classical
  let T : ι ⊕ κ → Rectangle := Sum.elim R S
  let Z : ι ⊕ κ → Ω → ℝ := Sum.elim X (fun j ω => -(Y j ω))
  have hZ (i : ι ⊕ κ) : Measurable[F.filtration (T i).start] (Z i) := by
    cases i with
    | inl i => exact hX i
    | inr j => exact (hY j).neg
  have hZLp (i : ι ⊕ κ) : MemLp (Z i) 2 P := by
    cases i with
    | inl i => exact hXLp i
    | inr j => exact (hYLp j).neg
  have hzero : (fun z : Ω × SpaceTime => ∑ i, Z i z.1 * (T i).region.indicator
      (fun _ => 1) z.2) =ᵐ[noiseProductMeasure P] 0 := by
    filter_upwards [heq] with z hz
    simp [T, Z, Fintype.sum_sum_type, Finset.sum_neg_distrib, hz]
  have hIso := W.integral_sq_predictable_sum T Z hZ hZLp
  have hzeroSq : (fun z : Ω × SpaceTime => (∑ i, Z i z.1 * (T i).region.indicator
      (fun _ => 1) z.2) ^ 2) =ᵐ[noiseProductMeasure P] 0 := by
    filter_upwards [hzero] with z hz
    change (∑ i, Z i z.1 * (T i).region.indicator (fun _ => 1) z.2) = 0 at hz
    simp [hz]
  rw [integral_congr_ae hzeroSq] at hIso
  simp only [Pi.zero_apply, integral_zero] at hIso
  have hNoiseLp : MemLp (fun ω => ∑ i, Z i ω * W.value (T i) ω) 2 P :=
    memLp_finset_sum _ (fun i _ => W.memLp_mul_value_of_past (T i) (hZ i) (hZLp i))
  have hNoiseZero :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _ => sq_nonneg _))
      hNoiseLp.integrable_sq).1 hIso
  filter_upwards [hNoiseZero] with ω hω
  have hshort : (∑ i, Z i ω * W.value (T i) ω) = 0 := by
    change (∑ i, Z i ω * W.value (T i) ω) ^ 2 = 0 at hω
    exact pow_eq_zero hω
  simp only [T, Z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    neg_mul, Finset.sum_neg_distrib, add_neg_eq_zero] at hshort
  exact hshort

end SBM

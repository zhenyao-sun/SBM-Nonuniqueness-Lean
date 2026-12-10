import SBM.ChronologicalGaussianTwelfth
import SBM.WhiteNoise
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : StochasticBasis Ω P}

/-- Covariance of the finite rectangle combination, evaluated at its
possibly random, past-measurable coefficient vector. -/
noncomputable def finiteSlabVariance {n : ℕ} (R : Fin n → Rectangle) (c : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * rectangleCovariance (R i) (R j)

theorem finiteSlabVariance_nonneg {n : ℕ} (R : Fin n → Rectangle) (c : Fin n → ℝ) :
    0 ≤ finiteSlabVariance R c :=
  rectangleCovariance_quadratic_nonneg n R c

theorem measurable_finiteSlabVariance {n : ℕ} (R : Fin n → Rectangle) :
    Measurable (finiteSlabVariance R) := by
  unfold finiteSlabVariance
  fun_prop

omit [IsProbabilityMeasure P] in
theorem integrable_twelfth_iff_memLp {Y : Ω → ℝ} (hm : AEStronglyMeasurable Y P) :
    Integrable (fun ω ↦ Y ω ^ 12) P ↔ MemLp Y 12 P := by
  have h (y : ℝ) : ‖y‖ ^ (12 : ℝ≥0∞).toReal = y ^ 12 := by
    rw [Real.norm_eq_abs, show (12 : ℝ≥0∞).toReal = ((12 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact (by decide : Even (12 : ℕ)).pow_abs y
  simpa only [h] using integrable_norm_rpow_iff (p := 12) hm (by norm_num) ENNReal.ofNat_ne_top

omit [IsProbabilityMeasure P] in
/-- Twelfth-integrable coefficients give an $L^6$ covariance energy. -/
theorem memLp_finiteSlabVariance_six {n : ℕ} (R : Fin n → Rectangle) (C : Ω → Fin n → ℝ)
    (hCi : ∀ i, MemLp (fun ω ↦ C ω i) 12 P) :
    MemLp (fun ω ↦ finiteSlabVariance R (C ω)) 6 P := by
  letI : ENNReal.HolderTriple 12 12 6 := ⟨by
    have h : (12 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ / 2 := by
      rw [show (12 : ℝ≥0∞) = 6 * 2 by norm_num, ENNReal.mul_inv
        (Or.inl (by norm_num)) (Or.inr (by norm_num)), div_eq_mul_inv]
    rw [h, ENNReal.add_halves]⟩
  unfold finiteSlabVariance
  apply memLp_finset_sum
  intro i _
  apply memLp_finset_sum
  intro j _
  simpa only [smul_eq_mul, mul_comm (rectangleCovariance (R i) (R j))] using
    ((hCi j).smul (hCi i)).const_mul (rectangleCovariance (R i) (R j))

omit [IsProbabilityMeasure P] in
/-- A past-measurable stochastic rectangle vector with twelfth-integrable
coefficients has a twelfth-integrable stochastic update. -/
theorem WhiteNoise.memLp_twelve_add_future_rectangleVector (W : WhiteNoise F)
    {s : ℝ} {n : ℕ} (R : Fin n → Rectangle) (hR : ∀ i, s ≤ (R i).start)
    (X : Ω → ℝ) (C : Ω → Fin n → ℝ) (hX : MemLp X 12 P)
    (hC : Measurable[F.filtration s] C) (hCi : ∀ i, MemLp (fun ω ↦ C ω i) 12 P) :
    MemLp (fun ω ↦ X ω + ∑ i, C ω i * W.value (R i) ω) 12 P := by
  apply hX.add
  apply memLp_finset_sum
  intro i _
  have hm : Measurable[F.filtration s] (fun ω ↦ C ω i) := (measurable_pi_apply i).comp hC
  have hInd := (W.indepFun_of_past (R i) (hm.mono (F.filtration.mono (hR i)) le_rfl)).comp
    (measurable_id.pow_const 12) (measurable_id.pow_const 12)
  have hZ : Integrable (fun ω ↦ W.value (R i) ω ^ 12) P := by
    have h := integrable_gaussianReal_centered_pow (rectangleCovariance (R i) (R i)).toNNReal 12
    rw [← W.map_value] at h
    exact (integrable_map_measure (measurable_id.pow_const 12).aestronglyMeasurable
      (W.measurable_value (R i)).aemeasurable).mp h
  have hi := hInd.integrable_mul ((integrable_twelfth_iff_memLp (hCi i).1).mpr (hCi i)) hZ
  exact (integrable_twelfth_iff_memLp ((hCi i).1.mul
    (W.measurable_value (R i)).aestronglyMeasurable)).mp (by simpa only [Function.comp_apply, id_eq, Pi.mul_apply, mul_pow] using hi)

/-- The exact moment identity for one future rectangle vector. Conditional
on the past, its linear combination has variance given by the full rectangle
covariance form, so overlapping rectangles need no independence assumption. -/
theorem WhiteNoise.integral_twelfth_add_future_rectangleVector
    (W : WhiteNoise F) {s : ℝ} (hs : 0 ≤ s) {n : ℕ}
    (R : Fin n → Rectangle) (hR : ∀ i, s ≤ (R i).start)
    (X : Ω → ℝ) (C : Ω → Fin n → ℝ)
    (hX : Measurable[F.filtration s] X) (hC : Measurable[F.filtration s] C)
    (hJ : Integrable (fun ω ↦ (X ω + ∑ i, C ω i * W.value (R i) ω) ^ 12) P) :
    (∫ ω, (X ω + ∑ i, C ω i * W.value (R i) ω) ^ 12 ∂P) =
      ∫ ω, gaussianTwelfthPolynomial (X ω ^ 2) (finiteSlabVariance R (C ω)) ∂P := by
  let S (ω : Ω) := (X ω, C ω)
  let V (ω : Ω) (i : Fin n) := W.value (R i) ω
  let μ := P.map S
  let ν := P.map V
  let J (z : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) :=
    (z.1.1 + ∑ i, z.1.2 i * z.2 i) ^ 12
  have hS : Measurable[F.filtration s] S := hX.prodMk hC
  have hSm : Measurable S := hS.mono (F.filtration.le _) le_rfl
  have hV : Measurable V := measurable_pi_lambda _ fun i ↦ W.measurable_value (R i)
  have hSmV : Measurable (fun ω ↦ (S ω, V ω)) := hSm.prodMk hV
  have hJm : Measurable J := by unfold J; fun_prop
  have hInd : IndepFun S V P :=
    indep_of_indep_of_le_left (W.independentFuture s hs n R hR) hS.comap_le
  have hProd : P.map (fun ω ↦ (S ω, V ω)) = μ.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hSm.aemeasurable hV.aemeasurable).mp hInd
  have hJi : Integrable J (μ.prod ν) := by
    rw [← hProd, integrable_map_measure hJm.aestronglyMeasurable hSmV.aemeasurable]
    exact hJ
  have hcalc (a : ℝ × (Fin n → ℝ)) :
      (∫ y, J (a, y) ∂ν) = gaussianTwelfthPolynomial (a.1 ^ 2) (finiteSlabVariance R a.2) := by
    let lin (y : Fin n → ℝ) := ∑ i, a.2 i * y i
    have hl : Measurable lin := by unfold lin; fun_prop
    have hmap : ν.map lin = gaussianReal 0 (finiteSlabVariance R a.2).toNNReal := by
      change (P.map V).map lin = _
      rw [Measure.map_map hl hV]
      exact W.gaussian n R a.2
    change (∫ y, (a.1 + lin y) ^ 12 ∂ν) = _
    rw [← integral_map hl.aemeasurable (f := fun y : ℝ ↦ (a.1 + y) ^ 12)
      ((measurable_const.add measurable_id).pow_const 12).aestronglyMeasurable, hmap,
      integral_gaussianReal_shift_twelfth, Real.coe_toNNReal _ (finiteSlabVariance_nonneg R a.2)]
  have hRm : Measurable
      (fun a : ℝ × (Fin n → ℝ) ↦ gaussianTwelfthPolynomial (a.1 ^ 2) (finiteSlabVariance R a.2)) := by
    unfold gaussianTwelfthPolynomial finiteSlabVariance
    fun_prop
  change (∫ ω, J (S ω, V ω) ∂P) = _
  rw [← integral_map hSmV.aemeasurable hJm.aestronglyMeasurable, hProd, integral_prod J hJi]
  simp_rw [hcalc]
  exact integral_map hSm.aemeasurable hRm.aestronglyMeasurable

/-- The quantitative one-step bound for the same future rectangle-vector
interface as the fourth-moment slab estimate. -/
theorem WhiteNoise.sixthRoot_twelfth_add_future_rectangleVector_le
    (W : WhiteNoise F) {s : ℝ} (hs : 0 ≤ s) {n : ℕ}
    (R : Fin n → Rectangle) (hR : ∀ i, s ≤ (R i).start)
    (X : Ω → ℝ) (C : Ω → Fin n → ℝ)
    (hX : Measurable[F.filtration s] X) (hXi : MemLp X 12 P)
    (hC : Measurable[F.filtration s] C) (hCi : ∀ i, MemLp (fun ω ↦ C ω i) 12 P) :
    (∫ ω, (X ω + ∑ i, C ω i * W.value (R i) ω) ^ 12 ∂P) ^ (1 / 6 : ℝ) ≤
      (∫ ω, X ω ^ 12 ∂P) ^ (1 / 6 : ℝ) +
        11 * (∫ ω, finiteSlabVariance R (C ω) ^ 6 ∂P) ^ (1 / 6 : ℝ) := by
  let V (ω : Ω) := finiteSlabVariance R (C ω)
  have hv := memLp_finiteSlabVariance_six R C hCi
  have hVi : Integrable (fun ω ↦ V ω ^ 6) P := by
    have h (ω : Ω) : ‖V ω‖ ^ (6 : ℝ≥0∞).toReal = V ω ^ 6 := by
      rw [Real.norm_of_nonneg (finiteSlabVariance_nonneg R (C ω)),
        show (6 : ℝ≥0∞).toReal = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hi : Integrable (fun ω ↦ ‖V ω‖ ^ (6 : ℝ≥0∞).toReal) P :=
      hv.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    simpa only [h] using hi
  have hJ := W.memLp_twelve_add_future_rectangleVector R hR X C hXi hC hCi
  exact sixthRoot_twelfth_le_of_gaussian_step hXi.1 hv.1
    (fun ω ↦ finiteSlabVariance_nonneg R (C ω)) ((integrable_twelfth_iff_memLp hXi.1).mpr hXi)
    hVi (W.integral_twelfth_add_future_rectangleVector hs R hR X C hX hC
      ((integrable_twelfth_iff_memLp hJ.1).mpr hJ))

/-- Chronological finite slabs give the twelfth-moment estimate with a
constant independent of both the slab partition and the number of rectangles.
The bound uses the $L^6$ norm of each slab variance. -/
theorem WhiteNoise.sixthRoot_twelfth_rectangleSlabs_le (W : WhiteNoise F)
    {n : ℕ} (time : ℕ → ℝ) (htime : Monotone time) (ht₀ : 0 ≤ time 0)
    (R : ℕ → Fin n → Rectangle) (C : ℕ → Ω → Fin n → ℝ)
    (hStart : ∀ k i, time k ≤ (R k i).start) (hStop : ∀ k i, (R k i).stop ≤ time (k + 1))
    (hC : ∀ k, Measurable[F.filtration (time k)] (C k))
    (hCi : ∀ k i, MemLp (fun ω ↦ C k ω i) 12 P) (k : ℕ) :
    let S (ω : Ω) := ∑ j ∈ Finset.range k, ∑ i, C j ω i * W.value (R j i) ω
    Measurable[F.filtration (time k)] S ∧ MemLp S 12 P ∧
      (∫ ω, S ω ^ 12 ∂P) ^ (1 / 6 : ℝ) ≤ 11 * ∑ j ∈ Finset.range k,
        (∫ ω, finiteSlabVariance (R j) (C j ω) ^ 6 ∂P) ^ (1 / 6 : ℝ) := by
  induction k with
  | zero => simp [measurable_const, Real.zero_rpow]
  | succ k ih =>
    obtain ⟨hS, hSi, hbound⟩ := ih
    let S (ω : Ω) := ∑ j ∈ Finset.range k, ∑ i, C j ω i * W.value (R j i) ω
    have hS' : Measurable[F.filtration (time k)] S := hS
    have hJ := W.memLp_twelve_add_future_rectangleVector (R k) (hStart k) S (C k)
      hSi (hC k) (hCi k)
    have htimeₖ : 0 ≤ time k := ht₀.trans (htime (Nat.zero_le k))
    simp only [Finset.sum_range_succ]
    refine ⟨?_, hJ, ?_⟩
    · have hnext := F.filtration.mono (htime (Nat.le_succ k))
      exact (hS'.mono hnext le_rfl).add (Finset.measurable_sum _ fun i _ ↦
        (((measurable_pi_apply i).comp (hC k)).mono hnext le_rfl).mul
          ((W.adapted (R k i)).mono (F.filtration.mono (hStop k i)) le_rfl))
    · have hb := W.sixthRoot_twelfth_add_future_rectangleVector_le htimeₖ (R k) (hStart k)
        S (C k) hS' hSi (hC k) (hCi k)
      rw [mul_add]
      exact hb.trans (add_le_add_right hbound _)

end SBM

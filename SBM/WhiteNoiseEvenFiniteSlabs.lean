import SBM.ChronologicalGaussianEvenMoments
import SBM.WhiteNoiseTwelfthFiniteSlabs

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : StochasticBasis Ω P} {m : ℕ}

omit [IsProbabilityMeasure P] in
theorem integrable_even_pow_iff_memLp (hm : 0 < m) {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y P) :
    Integrable (fun ω ↦ Y ω ^ (2 * m)) P ↔ MemLp Y ((2 * m : ℕ) : ℝ≥0∞) P := by
  have h (y : ℝ) : ‖y‖ ^ (((2 * m : ℕ) : ℝ≥0∞).toReal) = y ^ (2 * m) := by
    rw [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast]
    exact (even_iff_two_dvd.mpr ⟨m, rfl⟩ : Even (2 * m)).pow_abs y
  have hm₀ : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * m ≠ 0 by omega)
  simpa only [h] using integrable_norm_rpow_iff hY hm₀ (ENNReal.natCast_ne_top _)

omit [IsProbabilityMeasure P] in
/-- Coefficients in the even-order norm give covariance energy in its
half-order norm. -/
theorem memLp_finiteSlabVariance_halfOrder (hm : 0 < m) {n : ℕ}
    (R : Fin n → Rectangle) (C : Ω → Fin n → ℝ)
    (hCi : ∀ i, MemLp (fun ω ↦ C ω i) ((2 * m : ℕ) : ℝ≥0∞) P) :
    MemLp (fun ω ↦ finiteSlabVariance R (C ω)) (m : ℝ≥0∞) P := by
  letI : ENNReal.HolderTriple ((2 * m : ℕ) : ℝ≥0∞) ((2 * m : ℕ) : ℝ≥0∞) (m : ℝ≥0∞) := ⟨by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have h : (2 * (m : ℝ≥0∞))⁻¹ = (m : ℝ≥0∞)⁻¹ / 2 := by
      rw [ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inr (by exact_mod_cast hm.ne')), div_eq_mul_inv, mul_comm]
    rw [h, ENNReal.add_halves]⟩
  unfold finiteSlabVariance
  apply memLp_finset_sum
  intro i _
  apply memLp_finset_sum
  intro j _
  simpa only [smul_eq_mul, mul_comm (rectangleCovariance (R i) (R j))] using
    ((hCi j).smul (hCi i)).const_mul (rectangleCovariance (R i) (R j))

omit [IsProbabilityMeasure P] in
/-- A past-measurable stochastic rectangle vector with even-order integrable
coefficients has a even-order integrable stochastic update. -/
theorem WhiteNoise.memLp_even_add_future_rectangleVector (W : WhiteNoise F) (hm : 0 < m)
    {s : ℝ} {n : ℕ} (R : Fin n → Rectangle) (hR : ∀ i, s ≤ (R i).start)
    (X : Ω → ℝ) (C : Ω → Fin n → ℝ) (hX : MemLp X ((2 * m : ℕ) : ℝ≥0∞) P)
    (hC : Measurable[F.filtration s] C) (hCi : ∀ i, MemLp (fun ω ↦ C ω i) ((2 * m : ℕ) : ℝ≥0∞) P) :
    MemLp (fun ω ↦ X ω + ∑ i, C ω i * W.value (R i) ω) ((2 * m : ℕ) : ℝ≥0∞) P := by
  apply hX.add
  apply memLp_finset_sum
  intro i _
  have hmeas : Measurable[F.filtration s] (fun ω ↦ C ω i) := (measurable_pi_apply i).comp hC
  have hInd := (W.indepFun_of_past (R i) (hmeas.mono (F.filtration.mono (hR i)) le_rfl)).comp
    (measurable_id.pow_const (2 * m)) (measurable_id.pow_const (2 * m))
  have hZ : Integrable (fun ω ↦ W.value (R i) ω ^ (2 * m)) P := by
    have h := integrable_gaussianReal_centered_pow (rectangleCovariance (R i) (R i)).toNNReal (2 * m)
    rw [← W.map_value] at h
    exact (integrable_map_measure (measurable_id.pow_const (2 * m)).aestronglyMeasurable
      (W.measurable_value (R i)).aemeasurable).mp h
  have hi := hInd.integrable_mul ((integrable_even_pow_iff_memLp hm (hCi i).1).mpr (hCi i)) hZ
  exact (integrable_even_pow_iff_memLp hm ((hCi i).1.mul
    (W.measurable_value (R i)).aestronglyMeasurable)).mp (by simpa only [Function.comp_apply, id_eq, Pi.mul_apply, mul_pow] using hi)

/-- The exact moment identity for one future rectangle vector. Conditional
on the past, its linear combination has variance given by the full rectangle
covariance form, so overlapping rectangles need no independence assumption. -/
theorem WhiteNoise.integral_even_add_future_rectangleVector
    (W : WhiteNoise F) {s : ℝ} (hs : 0 ≤ s) {n : ℕ}
    (R : Fin n → Rectangle) (hR : ∀ i, s ≤ (R i).start)
    (X : Ω → ℝ) (C : Ω → Fin n → ℝ)
    (hX : Measurable[F.filtration s] X) (hC : Measurable[F.filtration s] C)
    (hJ : Integrable (fun ω ↦ (X ω + ∑ i, C ω i * W.value (R i) ω) ^ (2 * m)) P) :
    (∫ ω, (X ω + ∑ i, C ω i * W.value (R i) ω) ^ (2 * m) ∂P) =
      ∫ ω, gaussianEvenPolynomial m (X ω ^ 2) (finiteSlabVariance R (C ω)) ∂P := by
  let S (ω : Ω) := (X ω, C ω)
  let V (ω : Ω) (i : Fin n) := W.value (R i) ω
  let μ := P.map S
  let ν := P.map V
  let J (z : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) :=
    (z.1.1 + ∑ i, z.1.2 i * z.2 i) ^ (2 * m)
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
      (∫ y, J (a, y) ∂ν) = gaussianEvenPolynomial m (a.1 ^ 2) (finiteSlabVariance R a.2) := by
    let lin (y : Fin n → ℝ) := ∑ i, a.2 i * y i
    have hl : Measurable lin := by unfold lin; fun_prop
    have hmap : ν.map lin = gaussianReal 0 (finiteSlabVariance R a.2).toNNReal := by
      change (P.map V).map lin = _
      rw [Measure.map_map hl hV]
      exact W.gaussian n R a.2
    change (∫ y, (a.1 + lin y) ^ (2 * m) ∂ν) = _
    rw [← integral_map hl.aemeasurable (f := fun y : ℝ ↦ (a.1 + y) ^ (2 * m))
      ((measurable_const.add measurable_id).pow_const (2 * m)).aestronglyMeasurable, hmap,
      integral_gaussianReal_shift_even, Real.coe_toNNReal _ (finiteSlabVariance_nonneg R a.2)]
  have hRm : Measurable
      (fun a : ℝ × (Fin n → ℝ) ↦ gaussianEvenPolynomial m (a.1 ^ 2) (finiteSlabVariance R a.2)) := by
    unfold gaussianEvenPolynomial finiteSlabVariance
    apply Finset.measurable_sum
    intro j _
    fun_prop
  change (∫ ω, J (S ω, V ω) ∂P) = _
  rw [← integral_map hSmV.aemeasurable hJm.aestronglyMeasurable, hProd, integral_prod J hJi]
  simp_rw [hcalc]
  exact integral_map hSm.aemeasurable hRm.aestronglyMeasurable

/-- One finite, conditionally Gaussian step increases the squared
even-order norm by at most the variance half-order norm times a constant
depending only on the moment order. -/
theorem WhiteNoise.root_even_add_future_rectangleVector_le
    (W : WhiteNoise F) (hm : 0 < m) {s : ℝ} (hs : 0 ≤ s) {n : ℕ}
    (R : Fin n → Rectangle) (hR : ∀ i, s ≤ (R i).start)
    (X : Ω → ℝ) (C : Ω → Fin n → ℝ)
    (hX : Measurable[F.filtration s] X) (hXi : MemLp X ((2 * m : ℕ) : ℝ≥0∞) P)
    (hC : Measurable[F.filtration s] C)
    (hCi : ∀ i, MemLp (fun ω ↦ C ω i) ((2 * m : ℕ) : ℝ≥0∞) P) :
    (∫ ω, (X ω + ∑ i, C ω i * W.value (R i) ω) ^ (2 * m) ∂P) ^ (1 / (m : ℝ)) ≤
      (∫ ω, X ω ^ (2 * m) ∂P) ^ (1 / (m : ℝ)) +
        gaussianEvenStepConstant m *
          (∫ ω, finiteSlabVariance R (C ω) ^ m ∂P) ^ (1 / (m : ℝ)) := by
  let V (ω : Ω) := finiteSlabVariance R (C ω)
  have hv := memLp_finiteSlabVariance_halfOrder hm R C hCi
  have hv₀ (ω : Ω) : 0 ≤ V ω := finiteSlabVariance_nonneg R (C ω)
  have hVi : Integrable (fun ω ↦ V ω ^ m) P := by
    have hi : Integrable (fun ω ↦ ‖V ω‖ ^ m) P := hv.integrable_norm_pow'
    simpa only [Real.norm_of_nonneg (hv₀ _)] using hi
  have hJ := W.memLp_even_add_future_rectangleVector hm R hR X C hXi hC hCi
  rw [W.integral_even_add_future_rectangleVector hs R hR X C hX hC
    ((integrable_even_pow_iff_memLp hm hJ.1).mpr hJ)]
  have h := gaussianEvenPolynomial_integral_root_le hm
    ((continuous_id.pow 2).comp_aestronglyMeasurable hXi.1) hv.1 (fun _ ↦ sq_nonneg _) hv₀
    (by simpa only [← pow_mul] using (integrable_even_pow_iff_memLp hm hXi.1).mpr hXi) hVi
  simpa only [id_eq, ← pow_mul] using h

/-- Chronological finite slabs give the even-moment estimate with a
constant independent of both the slab partition and the number of rectangles.
The bound uses the $L^6$ norm of each slab variance. -/
theorem WhiteNoise.root_even_rectangleSlabs_le (W : WhiteNoise F) (hm : 0 < m)
    {n : ℕ} (time : ℕ → ℝ) (htime : Monotone time) (ht₀ : 0 ≤ time 0)
    (R : ℕ → Fin n → Rectangle) (C : ℕ → Ω → Fin n → ℝ)
    (hStart : ∀ k i, time k ≤ (R k i).start) (hStop : ∀ k i, (R k i).stop ≤ time (k + 1))
    (hC : ∀ k, Measurable[F.filtration (time k)] (C k))
    (hCi : ∀ k i, MemLp (fun ω ↦ C k ω i) ((2 * m : ℕ) : ℝ≥0∞) P) (k : ℕ) :
    let S (ω : Ω) := ∑ j ∈ Finset.range k, ∑ i, C j ω i * W.value (R j i) ω
    Measurable[F.filtration (time k)] S ∧ MemLp S ((2 * m : ℕ) : ℝ≥0∞) P ∧
      (∫ ω, S ω ^ (2 * m) ∂P) ^ (1 / (m : ℝ)) ≤ gaussianEvenStepConstant m * ∑ j ∈ Finset.range k,
        (∫ ω, finiteSlabVariance (R j) (C j ω) ^ m ∂P) ^ (1 / (m : ℝ)) := by
  induction k with
  | zero =>
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simp [measurable_const, zero_pow (show 2 * m ≠ 0 by omega),
      Real.zero_rpow (inv_pos.mpr hm').ne']
  | succ k ih =>
    obtain ⟨hS, hSi, hbound⟩ := ih
    let S (ω : Ω) := ∑ j ∈ Finset.range k, ∑ i, C j ω i * W.value (R j i) ω
    have hS' : Measurable[F.filtration (time k)] S := hS
    have hJ := W.memLp_even_add_future_rectangleVector hm (R k) (hStart k) S (C k)
      hSi (hC k) (hCi k)
    have htimeₖ : 0 ≤ time k := ht₀.trans (htime (Nat.zero_le k))
    simp only [Finset.sum_range_succ]
    refine ⟨?_, hJ, ?_⟩
    · have hnext := F.filtration.mono (htime (Nat.le_succ k))
      exact (hS'.mono hnext le_rfl).add (Finset.measurable_sum _ fun i _ ↦
        (((measurable_pi_apply i).comp (hC k)).mono hnext le_rfl).mul
          ((W.adapted (R k i)).mono (F.filtration.mono (hStop k i)) le_rfl))
    · have hb := W.root_even_add_future_rectangleVector_le hm htimeₖ (R k) (hStart k)
        S (C k) hS' hSi (hC k) (hCi k)
      rw [mul_add]
      exact hb.trans (add_le_add_right hbound _)

end SBM

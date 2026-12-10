import SBM.WalshTwelfthMixedLimit

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private theorem eLpNorm_real_sq_six {X : Ω → ℝ} :
    eLpNorm (fun ω ↦ X ω ^ 2) 6 P = eLpNorm X 12 P ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (6 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (12 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  have he (x : ℝ) : ‖x ^ 2‖ₑ = ‖x‖ₑ ^ 2 := by
    rw [pow_two, enorm_mul, pow_two]
  simp_rw [he, ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul_natCast]
  norm_num

theorem eLpNorm_six_eq_ofReal_sixthRoot {E : Ω → ℝ} (hE : MemLp E 6 P) :
    eLpNorm E 6 P = ENNReal.ofReal ((∫ ω, E ω ^ 6 ∂P) ^ (1 / 6 : ℝ)) := by
  have he (x : ℝ) : ‖x‖ ^ (6 : ℝ≥0∞).toReal = x ^ 6 := by
    rw [Real.norm_eq_abs, show (6 : ℝ≥0∞).toReal = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact (by decide : Even (6 : ℕ)).pow_abs x
  simp only [ENNReal.toReal_ofNat] at he
  simpa only [he, one_div, ENNReal.toReal_ofNat] using
    hE.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top

theorem eLpNorm_twelve_sq_eq_ofReal_sixthRoot {X : Ω → ℝ} (hX : MemLp X 12 P) :
    eLpNorm X 12 P ^ 2 = ENNReal.ofReal ((∫ ω, X ω ^ 12 ∂P) ^ (1 / 6 : ℝ)) := by
  have hsq : MemLp (fun ω ↦ X ω ^ 2) 6 P := by
    refine ⟨(continuous_id.pow 2).comp_aestronglyMeasurable hX.1, ?_⟩
    rw [eLpNorm_real_sq_six]
    exact ENNReal.pow_lt_top hX.eLpNorm_lt_top
  rw [← eLpNorm_real_sq_six, eLpNorm_six_eq_ofReal_sixthRoot hsq]
  simp only [← pow_mul]

/-- The sample integrand of a finite collection of rectangle cells. -/
noncomputable def walshFiniteCellFunction {ι : Type*} (K : Finset ι)
    (R : ι → Rectangle) (c : ι → Ω → ℝ) (z : Ω × SpaceTime) : ℝ :=
  ∑ i ∈ K, (R i).region.indicator (fun _ ↦ c i z.1) z.2

/-- On disjoint cells the exact mixed energy is the volume-weighted sum of
the squared coefficient norms. -/
theorem walshMixedEnergy12_finiteCells {ι : Type*} {K : Finset ι}
    (R : ι → Rectangle) (c : ι → Ω → ℝ)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (R i).region (R j).region) :
    walshMixedEnergy12 P (walshFiniteCellFunction K R c) =
      ∑ i ∈ K, intensity (R i).region * eLpNorm (c i) 12 P ^ 2 := by
  classical
  have he (z : SpaceTime) :
      eLpNorm (fun ω ↦ walshFiniteCellFunction K R c (ω, z)) 12 P ^ 2 =
        ∑ i ∈ K, (R i).region.indicator (fun _ ↦ eLpNorm (c i) 12 P ^ 2) z := by
    by_cases hz : ∃ i ∈ K, z ∈ (R i).region
    · obtain ⟨i, hi, hzi⟩ := hz
      have hj (j : ι) (hjk : j ∈ K) (hji : j ≠ i) : z ∉ (R j).region :=
        fun h ↦ (Set.disjoint_left.mp (hd j hjk i hi hji) h hzi)
      have hc : (fun ω ↦ walshFiniteCellFunction K R c (ω, z)) = c i := by
        funext ω
        unfold walshFiniteCellFunction
        rw [Finset.sum_eq_single_of_mem i hi (fun j hjk hji ↦ indicator_of_notMem (hj j hjk hji) _)]
        exact indicator_of_mem hzi _
      rw [hc, Finset.sum_eq_single_of_mem i hi (fun j hjk hji ↦ indicator_of_notMem (hj j hjk hji) _),
        indicator_of_mem hzi]
    · have hj (j : ι) (hjk : j ∈ K) : z ∉ (R j).region := fun h ↦ hz ⟨j, hjk, h⟩
      have hc : (fun ω ↦ walshFiniteCellFunction K R c (ω, z)) = 0 := by
        funext ω
        exact Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hj i hi) _
      rw [hc, eLpNorm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hj i hi) _]
  unfold walshMixedEnergy12
  simp_rw [he]
  rw [lintegral_finset_sum _ (fun i _ ↦ measurable_const.indicator (R i).measurableSet_region)]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator_const (R i).measurableSet_region, mul_comm]

private theorem finiteSlabVariance_eq_sum {n : ℕ} (R : Fin n → Rectangle) (a : Fin n → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (R i).region (R j).region) :
    finiteSlabVariance R a = ∑ i, (intensity (R i).region).toReal * a i ^ 2 := by
  unfold finiteSlabVariance
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji ↦ ?_)]
  · simp only [rectangleCovariance, inter_self]
    ring
  · simp [rectangleCovariance, Set.disjoint_iff_inter_eq_empty.mp (hd i j hji.symm)]

/-- The $L^6$ slab variance budget is controlled by its squared
$L^2(\mathrm{space\text{-}time};L^{12})$ energy. -/
theorem eLpNorm_six_finiteSlabVariance_le {n : ℕ} (R : Fin n → Rectangle)
    (c : Fin n → Ω → ℝ) (hc : ∀ i, MemLp (c i) 12 P)
    (hd : ∀ i j, i ≠ j → Disjoint (R i).region (R j).region) :
    eLpNorm (fun ω ↦ finiteSlabVariance R (fun i ↦ c i ω)) 6 P ≤
      ∑ i, intensity (R i).region * eLpNorm (c i) 12 P ^ 2 := by
  let f (i : Fin n) (ω : Ω) := (intensity (R i).region).toReal * c i ω ^ 2
  have hmeas (i : Fin n) : AEStronglyMeasurable (f i) P :=
    ((continuous_const.mul (continuous_id.pow 2)).comp_aestronglyMeasurable (hc i).1)
  have he : (fun ω ↦ finiteSlabVariance R (fun i ↦ c i ω)) = ∑ i, f i := by
    funext ω
    rw [finiteSlabVariance_eq_sum R _ hd, Finset.sum_apply]
  rw [he]
  refine (eLpNorm_sum_le (fun i _ ↦ hmeas i) (by norm_num)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  change eLpNorm ((intensity (R i).region).toReal • (fun ω ↦ c i ω ^ 2)) 6 P = _
  rw [eLpNorm_const_smul, eLpNorm_real_sq_six, ← ofReal_norm_eq_enorm,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (R i).intensity_region_lt_top.ne]

end SBM

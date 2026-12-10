import SBM.WalshTwelfthSimpleSlabs
import SBM.WalshMixedEnergyLimit
import SBM.WhiteNoiseEvenFiniteSlabs

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

open private finiteSlabVariance_eq_sum from SBM.WalshTwelfthPartitionEnergy

private theorem eLpNorm_real_sq_half {X : Ω → ℝ} (m : ℕ) :
    eLpNorm (fun ω ↦ X ω ^ 2) (m : ℝ≥0∞) P =
      eLpNorm X ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 := by
  have he (ω : Ω) : X ω ^ (2 : ℕ) = ‖X ω‖ ^ (2 : ℝ) := by
    rw [Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
  simp_rw [he, eLpNorm_norm_rpow X (by norm_num : 0 < (2 : ℝ))]
  rw [ENNReal.rpow_ofNat, ENNReal.ofReal_ofNat, Nat.cast_mul, Nat.cast_ofNat, mul_comm]

private theorem eLpNorm_nat_eq_ofReal_root {m : ℕ} (hm : 0 < m) {X : Ω → ℝ}
    (hX : MemLp X (m : ℝ≥0∞) P) (h₀ : ∀ ω, 0 ≤ X ω) :
    eLpNorm X (m : ℝ≥0∞) P = ENNReal.ofReal ((∫ ω, X ω ^ m ∂P) ^ (1 / (m : ℝ))) := by
  have he (ω : Ω) : ‖X ω‖ ^ ((m : ℝ≥0∞).toReal) = X ω ^ m := by
    rw [Real.norm_of_nonneg (h₀ ω), ENNReal.toReal_natCast, Real.rpow_natCast]
  have hm₀ : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hX.eLpNorm_eq_integral_rpow_norm hm₀ (ENNReal.natCast_ne_top _)]
  simp_rw [he, ENNReal.toReal_natCast, one_div]

private theorem eLpNorm_even_sq_eq_ofReal_root {m : ℕ} (hm : 0 < m) {X : Ω → ℝ}
    (hX : MemLp X ((2 * m : ℕ) : ℝ≥0∞) P) :
    eLpNorm X ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 =
      ENNReal.ofReal ((∫ ω, X ω ^ (2 * m) ∂P) ^ (1 / (m : ℝ))) := by
  have hsq : MemLp (fun ω ↦ X ω ^ 2) (m : ℝ≥0∞) P := by
    refine ⟨(continuous_id.pow 2).comp_aestronglyMeasurable hX.1, ?_⟩
    rw [eLpNorm_real_sq_half]
    exact ENNReal.pow_lt_top hX.eLpNorm_lt_top
  rw [← eLpNorm_real_sq_half, eLpNorm_nat_eq_ofReal_root hm hsq (fun ω ↦ sq_nonneg _)]
  simp only [← pow_mul]

/-- On disjoint cells the exact mixed energy is the volume-weighted sum of
the squared coefficient norms. -/
theorem walshMixedEnergy_finiteCells (p : ℝ≥0∞) {ι : Type*} {K : Finset ι}
    (R : ι → Rectangle) (c : ι → Ω → ℝ)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (R i).region (R j).region) :
    walshMixedEnergy p P (walshFiniteCellFunction K R c) =
      ∑ i ∈ K, intensity (R i).region * eLpNorm (c i) p P ^ 2 := by
  classical
  have he (z : SpaceTime) :
      eLpNorm (fun ω ↦ walshFiniteCellFunction K R c (ω, z)) p P ^ 2 =
        ∑ i ∈ K, (R i).region.indicator (fun _ ↦ eLpNorm (c i) p P ^ 2) z := by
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
  unfold walshMixedEnergy
  simp_rw [he]
  rw [lintegral_finset_sum _ (fun i _ ↦ measurable_const.indicator (R i).measurableSet_region)]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator_const (R i).measurableSet_region, mul_comm]

/-- The $L^m$ slab variance budget is controlled by its squared
$L^2(\mathrm{space\text{-}time};L^{2m})$ energy. -/
theorem eLpNorm_halfOrder_finiteSlabVariance_le {m : ℕ} (hm : 0 < m) {n : ℕ} (R : Fin n → Rectangle)
    (c : Fin n → Ω → ℝ) (hc : ∀ i, MemLp (c i) ((2 * m : ℕ) : ℝ≥0∞) P)
    (hd : ∀ i j, i ≠ j → Disjoint (R i).region (R j).region) :
    eLpNorm (fun ω ↦ finiteSlabVariance R (fun i ↦ c i ω)) (m : ℝ≥0∞) P ≤
      ∑ i, intensity (R i).region * eLpNorm (c i) ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 := by
  let f (i : Fin n) (ω : Ω) := (intensity (R i).region).toReal * c i ω ^ 2
  have hmeas (i : Fin n) : AEStronglyMeasurable (f i) P :=
    ((continuous_const.mul (continuous_id.pow 2)).comp_aestronglyMeasurable (hc i).1)
  have he : (fun ω ↦ finiteSlabVariance R (fun i ↦ c i ω)) = ∑ i, f i := by
    funext ω
    rw [finiteSlabVariance_eq_sum R _ hd, Finset.sum_apply]
  rw [he]
  refine (eLpNorm_sum_le (fun i _ ↦ hmeas i) (by exact_mod_cast hm)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  change eLpNorm ((intensity (R i).region).toReal • (fun ω ↦ c i ω ^ 2)) (m : ℝ≥0∞) P = _
  rw [eLpNorm_const_smul, eLpNorm_real_sq_half, ← ofReal_norm_eq_enorm,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (R i).intensity_region_lt_top.ne]

variable [IsProbabilityMeasure P] {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The even-order bound on an actual Walsh integral of simple
chronological disjoint cells. The right-hand side is its exact mixed energy. -/
theorem WalshIntegral.eLpNorm_even_sq_fromTwelfthSimpleSlabs_le (I : WalshIntegral W)
    {m : ℕ} (hm : 0 < m)
    {n : ℕ} (time : ℕ → ℝ) (htime : Monotone time) (ht₀ : 0 ≤ time 0)
    (R : ℕ → Fin n → Rectangle) (hStart : ∀ j i, time j ≤ (R j i).start)
    (hStop : ∀ j i, (R j i).stop ≤ time (j + 1))
    (hd : ∀ j i l, i ≠ l → Disjoint (R j i).region (R j l).region)
    (c : ℕ → Fin n → SimpleFunc Ω ℝ)
    (hc : ∀ j i, Measurable[F.filtration (time j)] (c j i)) (k : ℕ) :
    let g := PredictableL2.fromTwelfthSimpleSlabs time R hStart c hc k
    eLpNorm (I.integral g : Ω → ℝ) ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 ≤ ENNReal.ofReal (gaussianEvenStepConstant m) * walshMixedEnergy ((2 * m : ℕ) : ℝ≥0∞) P g.val := by
  let C (j : ℕ) (ω : Ω) (i : Fin n) := c j i ω
  have hC (j : ℕ) : Measurable[F.filtration (time j)] (C j) := by
    letI : MeasurableSpace Ω := F.filtration (time j)
    exact measurable_pi_lambda _ fun i ↦ hc j i
  have hCi (j : ℕ) (i : Fin n) : MemLp (fun ω ↦ C j ω i) ((2 * m : ℕ) : ℝ≥0∞) P := by
    obtain ⟨b, hb⟩ := (c j i).exists_forall_norm_le
    have hm : AEStronglyMeasurable (fun ω ↦ C j ω i) P := (c j i).measurable.aestronglyMeasurable
    exact MemLp.of_bound hm b (ae_of_all _ hb)
  have hsep (j l : ℕ) (i m : Fin n) (hjl : j < l) : Disjoint (R j i).region (R l m).region := by
    rw [Set.disjoint_left]
    intro z hzj hzl
    have h := (hStop j i).trans ((htime (Nat.succ_le_of_lt hjl)).trans (hStart l m))
    exact (not_lt_of_ge (hzj.1.2.trans h)) hzl.1.1
  have hall (i j : ℕ × Fin n) (hij : i ≠ j) :
      Disjoint (R i.1 i.2).region (R j.1 j.2).region := by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact hsep i.1 j.1 i.2 j.2 h
    · have hs : i.2 ≠ j.2 := fun e ↦ hij (Prod.ext h e)
      exact h ▸ hd i.1 i.2 j.2 hs
    · exact (hsep j.1 i.1 j.2 i.2 h).symm
  obtain ⟨_, hS, hbound⟩ := W.root_even_rectangleSlabs_le hm time htime ht₀ R C hStart hStop hC hCi k
  dsimp only
  rw [eLpNorm_congr_ae (I.integral_fromTwelfthSimpleSlabs time R hStart c hc k),
    eLpNorm_even_sq_eq_ofReal_root hm hS,
    PredictableL2.val_fromTwelfthSimpleSlabs,
    walshMixedEnergy_finiteCells _ _ _ (fun i _ j _ h ↦ hall i j h), Finset.sum_product]
  refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans (one_le_gaussianEvenStepConstant m)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
      Real.rpow_nonneg (integral_nonneg fun ω ↦ pow_nonneg
        (finiteSlabVariance_nonneg (R j) (C j ω)) m) _)]
  refine mul_le_mul_left' (Finset.sum_le_sum fun j _ ↦ ?_) _
  rw [← eLpNorm_nat_eq_ofReal_root hm (memLp_finiteSlabVariance_halfOrder hm (R j) (C j) (hCi j))
    (fun ω ↦ finiteSlabVariance_nonneg (R j) (C j ω))]
  exact eLpNorm_halfOrder_finiteSlabVariance_le hm (R j) (fun i ω ↦ C j ω i) (hCi j) (hd j)

/-- Any chronological mixed-energy approximation gives a bound on the
Walsh integral at even order. The finite slab representation can be reused
at every exponent. -/
theorem WalshIntegral.memLp_even_of_chronological_approximation
    (I : WalshIntegral W) {m : ℕ} (hm : 0 < m) (g : PredictableL2 F)
    (A : ℕ → TwelfthChronologicalApproximation F)
    (hfin : walshMixedEnergy ((2 * m : ℕ) : ℝ≥0∞) P g.val ≠ ⊤)
    (hconv : Filter.Tendsto
      (fun n ↦ walshMixedEnergy ((2 * m : ℕ) : ℝ≥0∞) P ((A n).toPredictableL2.val - g.val))
      Filter.atTop (nhds 0)) :
    MemLp (I.integral g : Ω → ℝ) ((2 * m : ℕ) : ℝ≥0∞) P ∧
      eLpNorm (I.integral g : Ω → ℝ) ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 ≤
        ENNReal.ofReal (gaussianEvenStepConstant m) * walshMixedEnergy ((2 * m : ℕ) : ℝ≥0∞) P g.val := by
  refine I.memLp_of_mixed_approximation (by exact_mod_cast (show 2 ≤ 2 * m by omega))
    (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top g (fun n ↦ (A n).toPredictableL2) hfin hconv ?_
  intro n
  exact I.eLpNorm_even_sq_fromTwelfthSimpleSlabs_le hm (A n).time (A n).time_mono
    (A n).initial_nonneg (A n).rectangle (A n).starts_after (A n).stops_before
    (A n).row_disjoint (A n).coefficient (A n).coefficient_past (A n).slabs

end SBM

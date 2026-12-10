import SBM.SelectionLatticeScalarQuadrature
import SBM.SelectionLatticeScalarRemainder
import SBM.SelectionBackwardStoppedCompensation

namespace SBM.SelectionLatticeScalarGrid

open MeasureTheory Filter Finset Set
open scoped Topology
open SBM.SelectionLatticeNegativePart SBM.SelectionSignedMeshEnergy
open SBM.SelectionSignedProductLimit SBM.SelectionBackwardStoppedCompensation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ}

private theorem integrable_bounded {f : Ω → ℝ} (hm : Measurable f)
    {R : ℝ} (hR : ∀ᵐ ω ∂P, |f ω| ≤ R) : Integrable f P :=
  (integrable_const R).mono' hm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hR)

private theorem integralOn_abs_rate_bound {b : ℝ → ℝ} (hb : Measurable b)
    {s t D : ℝ} (ht : s ≤ t) (hB : ∀ᵐ r ∂volume.restrict (Ioc s t), |b r| ≤ D) :
    |∫ r in Ioc s t, b r| ≤ D * (t - s) := by
  have hb' : IntegrableOn b (Ioc s t) :=
    (integrable_const D).mono' hb.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hB)
  have h := abs_integral_le_integral_abs.trans (integral_mono_ae hb'.abs (integrable_const D) hB)
  simpa [measureReal_def, Real.volume_Ioc, sub_nonneg.mpr ht, mul_comm D] using h

set_option maxHeartbeats 1100000 in
/-- Expected scalar Itô identity for bounded semimartingales and a
smooth test with controlled Taylor remainder. -/
theorem expected_test_bounded {T K D k L J : ℝ} (hT : 0 ≤ T)
    (φ slope curvature : ℝ → ℝ) (hφm : Measurable φ)
    (hpm : Continuous slope) (hcm : Continuous curvature)
    (hφb : ∀ x, |x| ≤ K → |φ x| ≤ J)
    (hpb : ∀ x, |slope x| ≤ 1) (hcb : ∀ x, |curvature x| ≤ L)
    (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hTaylor : ∀ x m b δ : ℝ, |m + b| ≤ δ → |m| ≤ δ →
      |φ (x + (m + b)) - φ x - (slope x * b) - curvature x * m ^ 2 / 2 - slope x * m| ≤
        k * δ * (m + b) ^ 2 + L * δ * |b|)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (X M A b a : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hM : Martingale M F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hXm : Measurable (Function.uncurry X))
    (hb : Measurable (Function.uncurry b)) (ha : Measurable (Function.uncurry a))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T) ∧
      ContinuousOn (fun t => M t ω) (Icc 0 T))
    (hB : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |X t ω| ≤ K ∧ |M t ω| ≤ K)
    (hR : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ D ∧ a r ω ∈ Icc 0 D)
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω - M 0 ω + (∫ r in Ioc 0 t, b r ω) ∧
      A t ω = ∫ r in Ioc 0 t, a r ω) :
    (∫ ω, φ (X T ω) ∂P) = (∫ ω, φ (X 0 ω) ∂P) +
      ∫ s in Ioc 0 T, ∫ ω, slope (X s ω) * b s ω +
        curvature (X s ω) * a s ω / 2 ∂P := by
  let t := grid T
  let m (n i : ℕ) := M (t n (i + 1)) - M (t n i)
  let B (n i : ℕ) (ω : Ω) := ∫ r in Ioc (t n i) (t n (i + 1)), b r ω
  let C (n i : ℕ) := A (t n (i + 1)) - A (t n i)
  let Q (n i : ℕ) : ℝ := D * (t n (i + 1) - t n i)
  let δ := meshOsc T X M
  let G (n : ℕ) : Filtration ℕ mΩ := ⟨fun i => F (t n i),
    fun _ _ hi => F.mono (grid_mono hT n hi), fun _ => F.le _⟩
  have hXR (r : ℝ) := (hX r).measurable.mono (F.le r) le_rfl
  have hMR (r : ℝ) := (hM.stronglyMeasurable r).measurable.mono (F.le r) le_rfl
  have hAm (r : ℝ) : Measurable (A r) := by
    have H := ((hMR r).pow_const 2).sub ((hA.stronglyMeasurable r).measurable.mono (F.le r) le_rfl)
    convert H using 1
    ext ω
    simp
  have hXb (r : ℝ) (hr : r ∈ Icc 0 T) : ∀ᵐ ω ∂P, |X r ω| ≤ K :=
    hB.mono fun _ H => (H r hr).1
  have hMb (r : ℝ) (hr : r ∈ Icc 0 T) : ∀ᵐ ω ∂P, |M r ω| ≤ K :=
    hB.mono fun _ H => (H r hr).2
  have hML (r : ℝ) (hr : r ∈ Icc 0 T) : MemLp (M r) 2 P :=
    MemLp.of_bound (hMR r).aestronglyMeasurable K
      (by simpa only [Real.norm_eq_abs] using hMb r hr)
  have hmM (n i : ℕ) : Measurable[G n (i + 1)] (m n i) :=
    (hM.stronglyMeasurable _).measurable.sub
      ((hM.stronglyMeasurable _).measurable.mono (F.mono (grid_mono hT n (Nat.le_succ _))) le_rfl)
  have hMm (n i : ℕ) : Measurable (m n i) := (hmM n i).mono ((G n).le _) le_rfl
  have hBm (n i : ℕ) : Measurable (B n i) :=
    ((hb.comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (t n i) (t n (i + 1))))).measurable
  have hCm (n i : ℕ) : Measurable (C n i) := (hAm _).sub (hAm _)
  have hmb (n i : ℕ) (hi : i < n + 1) : ∀ᵐ ω ∂P, |m n i ω| ≤ 2 * K := by
    filter_upwards [hMb _ (grid_mem hT n hi), hMb _ (grid_mem hT n hi.le)] with ω h₁ h₂
    exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
  have hcell (n i : ℕ) (hi : i < n + 1) : ∀ᵐ ω ∂P,
      X (t n (i + 1)) ω = X (t n i) ω + (m n i ω + B n i ω) ∧
      C n i ω = (∫ r in Ioc (t n i) (t n (i + 1)), a r ω) ∧
      |B n i ω| ≤ Q n i ∧ C n i ω ∈ Icc 0 (Q n i) := by
    filter_upwards [hI, hR] with ω hI' hR'
    have hs := grid_mem hT n hi.le
    have ht := grid_mem hT n hi
    have hst := grid_mono hT n (Nat.le_succ i)
    have hmB : Measurable (fun r => b r ω) := hb.comp (measurable_id.prodMk measurable_const)
    have hmA : Measurable (fun r => a r ω) := ha.comp (measurable_id.prodMk measurable_const)
    have hρ := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs.1 ht.2) hR'
    have hIB : IntegrableOn (fun r => b r ω) (Ioc 0 T) :=
      (integrable_const D).mono' hmB.aestronglyMeasurable
        (hR'.mono fun r hr => by simpa only [Real.norm_eq_abs] using hr.1)
    have hIA : IntegrableOn (fun r => a r ω) (Ioc 0 T) :=
      (integrable_const D).mono' hmA.aestronglyMeasurable
        (hR'.mono fun r hr => by simpa only [Real.norm_eq_abs, abs_of_nonneg hr.2.1] using hr.2.2)
    have split {p : ℝ → ℝ} (hp : IntegrableOn p (Ioc 0 T)) :
        (∫ r in Ioc 0 (t n (i + 1)), p r) - (∫ r in Ioc 0 (t n i), p r) =
          ∫ r in Ioc (t n i) (t n (i + 1)), p r := by
      have H := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
          (hp.mono_set (Ioc_subset_Ioc_right hs.2)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
          (hp.mono_set (Ioc_subset_Ioc hs.1 ht.2)))
      simp only [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le hst] at H
      linarith only [H]
    have hC : C n i ω = ∫ r in Ioc (t n i) (t n (i + 1)), a r ω := by
      change A (t n (i + 1)) ω - A (t n i) ω = _
      rw [(hI' _ hs).2, (hI' _ ht).2, split hIA]
    refine ⟨?_, hC, integralOn_abs_rate_bound hmB hst (hρ.mono fun _ h => h.1), ?_⟩
    · dsimp only [m, B, Pi.sub_apply]
      linarith only [(hI' _ hs).1, (hI' _ ht).1, split hIB]
    · rw [hC]
      have hpos := integral_nonneg_of_ae (hρ.mono fun _ h => h.2.1)
      refine ⟨hpos, ?_⟩
      have H := integralOn_abs_rate_bound hmA hst
        (hρ.mono fun _ h => by simpa only [abs_of_nonneg h.2.1] using h.2.2)
      rwa [abs_of_nonneg hpos] at H
  have hQ (n i : ℕ) : 0 ≤ Q n i :=
    mul_nonneg hD (sub_nonneg.mpr (grid_mono hT n (Nat.le_succ _)))
  have hQsum (n : ℕ) : ∑ i ∈ range (n + 1), Q n i = D * T := by
    simp only [Q, ← mul_sum, Finset.sum_range_sub, t, grid_end, grid_zero, sub_zero]
  have hma (n i : ℕ) (hi : i < n + 1) :
      P[(fun ω => m n i ω ^ 2 - C n i ω) | G n i] =ᵐ[P] 0 := by
    have H : Martingale (fun r ω => M r ω * M r ω - A r ω) F P := by simpa only [pow_two] using hA
    have h₁ := hML _ (grid_mem hT n hi.le)
    have h₂ := hML _ (grid_mem hT n hi)
    simpa only [pow_two, m, C, G, Pi.sub_apply] using
      condExp_cross_increment_sub_compensator_zero hM hM H (grid_mono hT n (Nat.le_succ i)) h₁ h₂ h₁ h₂
  have hδm (n : ℕ) : Measurable (δ n) :=
    meshOsc_measurable T X M (fun r _ => hXR r) (fun r _ => hMR r) hT n
  have hδb (n : ℕ) : ∀ᵐ ω ∂P, |δ n ω| ≤ 2 * K + 2 * K := by
    filter_upwards [hB] with ω H
    exact meshOsc_le hT X M ω (fun r hr => (H r hr).1) (fun r hr => (H r hr).2) n
  have hδ₀ (n : ℕ) : 0 ≤ᵐ[P] δ n := Eventually.of_forall fun ω =>
    (abs_nonneg _).trans (meshOsc_cell_le T X M n 0 (Nat.zero_lt_succ _) ω).1
  have hδlim : ∀ᵐ ω ∂P, Tendsto (fun n => δ n ω) atTop (𝓝 0) :=
    hc.mono fun ω H => meshOsc_tendsto hT X M ω H.1 H.2
  have hδM (n : ℕ) : MemLp (δ n) 2 P :=
    MemLp.of_bound (hδm n).aestronglyMeasurable _ (by simpa only [Real.norm_eq_abs] using hδb n)
  have hE (n : ℕ) : MemLp (squaredMeshEnergy (m n) (n + 1)) 2 P ∧
      (∫ ω, (squaredMeshEnergy (m n) (n + 1) ω) ^ 2 ∂P) ≤
        ((2 * K) ^ 2 + 2 * (D * T)) * (D * T) :=
    squaredMeshEnergy_second_moment_le (G n) (mul_nonneg hD hT) (fun i _ => hQ n i)
      (hQsum n).le (fun i _ => hmM n i) (fun i _ => hCm n i)
      (hmb n) (fun i hi => (hcell n i hi).mono fun _ H => H.2.2.2) (hma n)
  have hδ₂ := integral_sq_bounded_oscillation_tendsto_zero
    (fun n => (hδm n).aestronglyMeasurable) hδb hδlim
  have hδE := oscillation_times_energy_tendsto_zero hδM (fun n => (hE n).1) hδ₀
    (fun n => Eventually.of_forall (squaredMeshEnergy_nonneg (m n) (n + 1))) (fun n => (hE n).2) hδ₂
  have hδmean := oscillation_times_energy_tendsto_zero hδM
    (fun _ => show MemLp (fun _ : Ω => (1 : ℝ)) 2 P from memLp_const _)
    hδ₀ (fun _ => Eventually.of_forall fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    (B := 1) (fun _ => by simp) hδ₂
  let R (n i : ℕ) (ω : Ω) :=
    slope (X (t n i) ω) * B n i ω + curvature (X (t n i) ω) * C n i ω / 2
  let E (n i : ℕ) (ω : Ω) :=
    k * δ n ω * (m n i ω + B n i ω) ^ 2 + L * δ n ω * |B n i ω|
  have hRb (n i : ℕ) (hi : i < n + 1) : Integrable (R n i) P := by
    apply integrable_bounded (R := 1 * Q n i + (L * Q n i) / 2) (((hpm.measurable.comp (hXR _)).mul (hBm n i)).add
      (((hcm.measurable.comp (hXR _)).mul (hCm n i)).div_const 2))
    filter_upwards [hcell n i hi] with ω H
    have hcb' : |C n i ω| ≤ Q n i := by simpa only [abs_of_nonneg H.2.2.2.1] using H.2.2.2.2
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul (hpb _) H.2.2.1 (abs_nonneg _) zero_le_one)
      (by rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul (hcb _) hcb' (abs_nonneg _) hL) (by norm_num)))
  have hEb (n i : ℕ) (hi : i < n + 1) : Integrable (E n i) P := by
    have hme : Measurable (E n i) := by
      unfold E
      exact (((hδm n).const_mul k).mul (((hMm n i).add (hBm n i)).pow_const 2)).add
        (((hδm n).const_mul L).mul (hBm n i).abs)
    apply integrable_bounded (R := k * (2 * K + 2 * K) * (2 * K + Q n i) ^ 2 +
      L * (2 * K + 2 * K) * Q n i) hme
    filter_upwards [hδb n, hδ₀ n, hmb n i hi, hcell n i hi] with ω hd hd₀ hm H
    have hu : |m n i ω + B n i ω| ≤ 2 * K + Q n i :=
      (abs_add_le _ _).trans (add_le_add hm H.2.2.1)
    rw [abs_of_nonneg (show 0 ≤ E n i ω from
      add_nonneg (mul_nonneg (mul_nonneg hk hd₀) (sq_nonneg _))
        (mul_nonneg (mul_nonneg hL hd₀) (abs_nonneg _)))]
    dsimp only [E]
    rw [← sq_abs (m n i ω + B n i ω)]
    have hd' : δ n ω ≤ 2 * K + 2 * K := (le_abs_self _).trans hd
    gcongr
    exact H.2.2.1
  have hpart (n : ℕ) :
      |(∫ ω, φ (X T ω) ∂P) - (∫ ω, φ (X 0 ω) ∂P) -
        ∑ i ∈ range (n + 1), ∫ ω, R n i ω ∂P| ≤
        ∑ i ∈ range (n + 1), ∫ ω, E n i ω ∂P := by
    have H := abs_expected_test_partition_error_le (P := P) φ slope curvature hpm.measurable hcm.measurable
      hTaylor (G n) (n + 1)
      (fun i => X (t n i)) (m n) (B n) (C n) (δ n)
    have hφ (i : ℕ) (hi : i ≤ n + 1) : Integrable (fun ω => φ (X (t n i) ω)) P := by
      apply integrable_bounded (R := J) (hφm.comp (hXR _))
      exact (hXb _ (grid_mem hT n hi)).mono fun _ h => hφb _ h
    have hmI (i : ℕ) (hi : i < n + 1) : Integrable (m n i) P :=
      integrable_bounded (hMm n i) (hmb n i hi)
    have hcI (i : ℕ) (hi : i < n + 1) : Integrable (fun ω => m n i ω ^ 2 - C n i ω) P := by
      apply integrable_bounded (R := (2 * K) ^ 2 + Q n i) (((hMm n i).pow_const 2).sub (hCm n i))
      filter_upwards [hmb n i hi, hcell n i hi] with ω hm H
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (m n i ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hm 2
      · simpa only [abs_of_nonneg H.2.2.2.1] using H.2.2.2.2
    have hl (i : ℕ) (hi : i < n + 1) : Integrable (fun ω =>
        slope (X (t n i) ω) * m n i ω) P := by
      apply integrable_bounded (R := 1 * (2 * K)) ((hpm.measurable.comp (hXR _)).mul (hMm n i))
      filter_upwards [hmb n i hi] with ω hm
      rw [abs_mul]
      exact mul_le_mul (hpb _) hm (abs_nonneg _) zero_le_one
    have hq (i : ℕ) (hi : i < n + 1) : Integrable (fun ω =>
        curvature (X (t n i) ω) / 2 * (m n i ω ^ 2 - C n i ω)) P := by
      refine ((hcI i hi).abs.const_mul (L / 2)).mono'
        ((((hcm.measurable.comp (hXR _)).div_const 2).mul
          (((hMm n i).pow_const 2).sub (hCm n i))).aestronglyMeasurable) ?_
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hcb _) (by norm_num))
          (abs_nonneg _)
    have hinc (i : ℕ) (hi : i < n + 1) : ∀ᵐ ω ∂P,
        X (t n (i + 1)) ω = X (t n i) ω + (m n i ω + B n i ω) ∧
          |m n i ω + B n i ω| ≤ δ n ω ∧ |m n i ω| ≤ δ n ω := by
      filter_upwards [hcell n i hi] with ω H
      have hbnd := meshOsc_cell_le T X M n i hi ω
      have he : X (t n (i + 1)) ω - X (t n i) ω = m n i ω + B n i ω := by linarith only [H.1]
      rw [← he]
      exact ⟨by linarith, hbnd⟩
    simpa only [t, grid_zero, grid_end] using H
      (fun i _ => (hX _).measurable) hφ hmI hcI hl hq (hRb n) (hEb n)
      (fun i _ => condExp_increment_zero hM (grid_mono hT n (Nat.le_succ i))) (hma n) hinc
  have hErr (n : ℕ) : (∑ i ∈ range (n + 1), ∫ ω, E n i ω ∂P) ≤
      (2 * k) * (∫ ω, δ n ω * squaredMeshEnergy (m n) (n + 1) ω ∂P) +
        (2 * k * (D * T) ^ 2 + L * (D * T)) * (∫ ω, δ n ω ∂P) := by
    rw [← integral_finset_sum _ (fun i hi => hEb n i (mem_range.mp hi))]
    let z (ω : Ω) := δ n ω * squaredMeshEnergy (m n) (n + 1) ω
    have hz : Integrable z P := (hδM n).integrable_mul (hE n).1
    have hδi := (hδM n).integrable (by norm_num)
    let d := 2 * k * (D * T) ^ 2 + L * (D * T)
    have heq : (∫ ω, (2 * k) * z ω + d * δ n ω ∂P) =
        (2 * k) * (∫ ω, z ω ∂P) + d * (∫ ω, δ n ω ∂P) := by
      have H := integral_add (hz.const_mul (2 * k)) (hδi.const_mul d)
      change (∫ ω, (2 * k) * z ω + d * δ n ω ∂P) = _ at H
      rw [H, integral_const_mul, integral_const_mul]
    rw [← heq]
    apply integral_mono_ae (integrable_finset_sum _ (fun i hi => hEb n i (mem_range.mp hi)))
      ((hz.const_mul _).add (hδi.const_mul _))
    have hall := (ae_ball_iff (range (n + 1)).finite_toSet.countable).mpr
      (fun i hi => hcell n i (mem_range.mp hi))
    filter_upwards [hδ₀ n, hall] with ω hd ho
    have hterms : (∑ i ∈ range (n + 1), E n i ω) ≤
        ∑ i ∈ range (n + 1), ((2 * k) * δ n ω * (m n i ω) ^ 2 +
          (2 * k * (D * T) + L) * δ n ω * Q n i) := by
      apply sum_le_sum
      intro i hi
      have hB := (ho i hi).2.2.1
      have hQ' := (single_le_sum (fun j _ => hQ n j) hi).trans_eq (hQsum n)
      have hu : (m n i ω + B n i ω) ^ 2 ≤ 2 * (m n i ω) ^ 2 + 2 * (D * T) * Q n i := by
        have hq : (B n i ω) ^ 2 ≤ (D * T) * Q n i := by
          rw [← sq_abs (B n i ω), pow_two]
          exact mul_le_mul (hB.trans hQ') hB (abs_nonneg _) (mul_nonneg hD hT)
        nlinarith only [hq, sq_nonneg (m n i ω - B n i ω)]
      have H := mul_le_mul_of_nonneg_left hu (mul_nonneg hk hd)
      have H' := mul_le_mul_of_nonneg_left hB (mul_nonneg hL hd)
      dsimp only [E]
      nlinarith only [H, H']
    refine hterms.trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hQsum]
    simp only [z, d, squaredMeshEnergy, Pi.add_apply]
    ring
  have hlimErr : Tendsto (fun n => (2 * k) *
      (∫ ω, δ n ω * squaredMeshEnergy (m n) (n + 1) ω ∂P) +
      (2 * k * (D * T) ^ 2 + L * (D * T)) * (∫ ω, δ n ω ∂P)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, mul_one] using
      (hδE.const_mul (2 * k)).add (hδmean.const_mul (2 * k * (D * T) ^ 2 + L * (D * T)))
  have hbq := expected_grid_quadrature (D := D) hT zero_le_one b
    (fun s ω => slope (X s ω)) hb (hpm.measurable.comp hXm)
    (hc.mono fun ω h => hpm.comp_continuousOn h.1)
    (Eventually.of_forall fun _ _ _ => hpb _) (hR.mono fun _ h => h.mono fun _ H => H.1)
  have haq := expected_grid_quadrature (D := D) (L := L / 2) hT (div_nonneg hL (by norm_num)) a
    (fun s ω => curvature (X s ω) / 2) ha ((hcm.measurable.comp hXm).div_const 2)
    (hc.mono fun ω h => (hcm.comp_continuousOn h.1).div_const 2)
    (Eventually.of_forall fun ω s _ => by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right (hcb _) (by norm_num))
    (hR.mono fun _ h => h.mono fun _ H => by simpa only [abs_of_nonneg H.2.1] using H.2.2)
  have hQuad (n : ℕ) : (∑ i ∈ range (n + 1), ∫ ω, R n i ω ∂P) =
      (∫ ω, ∑ i ∈ range (n + 1), slope (X (t n i) ω) * B n i ω ∂P) +
      ∫ ω, ∑ i ∈ range (n + 1), (curvature (X (t n i) ω) / 2) *
        (∫ r in Ioc (t n i) (t n (i + 1)), a r ω) ∂P := by
    rw [← integral_finset_sum _ (fun i hi => hRb n i (mem_range.mp hi))]
    have hiB (i : ℕ) (hi : i ∈ range (n + 1)) : Integrable
        (fun ω => slope (X (t n i) ω) * B n i ω) P := by
      apply integrable_bounded (R := 1 * Q n i) ((hpm.measurable.comp (hXR _)).mul (hBm n i))
      filter_upwards [hcell n i (mem_range.mp hi)] with ω H
      rw [abs_mul]
      exact mul_le_mul (hpb _) H.2.2.1 (abs_nonneg _) zero_le_one
    have hiA (i : ℕ) (hi : i ∈ range (n + 1)) : Integrable
        (fun ω => (curvature (X (t n i) ω) / 2) *
          (∫ r in Ioc (t n i) (t n (i + 1)), a r ω)) P := by
      have hJ : Integrable (fun ω => curvature (X (t n i) ω) / 2 * C n i ω) P := by
        apply integrable_bounded (R := (L / 2) * Q n i)
          (((hcm.measurable.comp (hXR _)).div_const 2).mul (hCm n i))
        filter_upwards [hcell n i (mem_range.mp hi)] with ω H
        rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg H.2.2.2.1]
        exact mul_le_mul (div_le_div_of_nonneg_right (hcb _) (by norm_num)) H.2.2.2.2
          H.2.2.2.1 (div_nonneg hL (by norm_num))
      refine hJ.congr ((hcell n i (mem_range.mp hi)).mono fun ω H => ?_)
      change _ * C n i ω = _
      rw [H.2.1]
    rw [← integral_add (integrable_finset_sum _ hiB) (integrable_finset_sum _ hiA)]
    apply integral_congr_ae
    have hall := (ae_ball_iff (range (n + 1)).finite_toSet.countable).mpr
      (fun i hi => hcell n i (mem_range.mp hi))
    filter_upwards [hall] with ω H
    simp only [← sum_add_distrib]
    exact sum_congr rfl (fun i hi => by simp only [R, (H i hi).2.1, div_mul_eq_mul_div])
  have hQuadlim := (hbq.add haq).congr (fun n => (hQuad n).symm)
  have hRate :
      (∫ s in Ioc 0 T, ∫ ω, slope (X s ω) * b s ω ∂P) +
        (∫ s in Ioc 0 T, ∫ ω, curvature (X s ω) / 2 * a s ω ∂P) =
      ∫ s in Ioc 0 T, ∫ ω, slope (X s ω) * b s ω +
        curvature (X s ω) * a s ω / 2 ∂P := by
    -- The equality follows from joint integrability of the two bounded rates.
    let μ := volume.restrict (Ioc 0 T)
    let f (z : ℝ × Ω) := slope (X z.1 z.2) * b z.1 z.2
    let g (z : ℝ × Ω) := curvature (X z.1 z.2) / 2 * a z.1 z.2
    have hf : Measurable f := (hpm.measurable.comp hXm).mul hb
    have hg : Measurable g := ((hcm.measurable.comp hXm).div_const 2).mul ha
    have hfa : Integrable f (μ.prod P) := by
      refine (integrable_const D).mono' hf.aestronglyMeasurable ?_
      have hs : MeasurableSet {z : ℝ × Ω | ‖f z‖ ≤ D} := measurableSet_le hf.norm measurable_const
      apply (Measure.ae_prod_iff_ae_ae hs).mpr
      apply (Measure.ae_ae_comm hs).mpr
      filter_upwards [hR] with ω H
      filter_upwards [H] with r hr
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hpb _) hr.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hga : Integrable g (μ.prod P) := by
      refine (integrable_const (L / 2 * D)).mono' hg.aestronglyMeasurable ?_
      have hs : MeasurableSet {z : ℝ × Ω | ‖g z‖ ≤ L / 2 * D} := measurableSet_le hg.norm measurable_const
      apply (Measure.ae_prod_iff_ae_ae hs).mpr
      apply (Measure.ae_ae_comm hs).mpr
      filter_upwards [hR] with ω H
      filter_upwards [H] with r hr
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hr.2.1]
      exact mul_le_mul (div_le_div_of_nonneg_right (hcb _) (by norm_num)) hr.2.2
        hr.2.1 (div_nonneg hL (by norm_num))
    have H := (integral_add hfa hga).symm
    have Hsum := integral_prod (f + g) (hfa.add hga)
    simp only [Pi.add_apply] at Hsum
    rw [integral_prod _ hfa, integral_prod _ hga, Hsum] at H
    simpa only [f, g, Pi.add_apply, div_mul_eq_mul_div] using H
  rw [hRate] at hQuadlim
  let Z := (∫ ω, φ (X T ω) ∂P) - ∫ ω, φ (X 0 ω) ∂P
  have hconst : Tendsto (fun _ : ℕ => Z) atTop (𝓝 Z) := tendsto_const_nhds
  have hAbs := (hconst.sub hQuadlim).abs
  have hle := le_of_tendsto_of_tendsto hAbs hlimErr
    (Eventually.of_forall fun n => (hpart n).trans (hErr n))
  have he := abs_nonpos_iff.mp hle
  dsimp only [Z] at he
  linarith only [he]

set_option maxHeartbeats 900000 in
/-- Expected smooth negative-part identity for a bounded continuous scalar
semimartingale with a bounded absolutely continuous bracket and drift. -/
theorem expected_smoothNeg_bounded {T ε K D : ℝ} (hT : 0 ≤ T) (hε : 0 < ε)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (X M A b a : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hM : Martingale M F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hXm : Measurable (Function.uncurry X))
    (hb : Measurable (Function.uncurry b)) (ha : Measurable (Function.uncurry a))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T) ∧
      ContinuousOn (fun t => M t ω) (Icc 0 T))
    (hB : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |X t ω| ≤ K ∧ |M t ω| ≤ K)
    (hR : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ D ∧ a r ω ∈ Icc 0 D)
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω - M 0 ω + (∫ r in Ioc 0 t, b r ω) ∧
      A t ω = ∫ r in Ioc 0 t, a r ω) :
    (∫ ω, smoothNeg ε (X T ω) ∂P) = (∫ ω, smoothNeg ε (X 0 ω) ∂P) +
      ∫ s in Ioc 0 T, ∫ ω, smoothSlope ε (X s ω) * b s ω +
        smoothCurvature ε (X s ω) * a s ω / 2 ∂P := by
  have hφm : Measurable (smoothNeg ε) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothNeg hε x).continuousAt).measurable
  have hpm : Continuous (smoothSlope ε) := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_smoothSlope hε x).continuousAt
  have hcm : Continuous (smoothCurvature ε) := by
    unfold smoothCurvature smoothRadius
    have hr : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 + ε ^ 2)) := by fun_prop
    exact continuous_const.div (continuous_const.mul (hr.pow 3))
      (fun x => mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'))
  have hpb (x : ℝ) : |smoothSlope ε x| ≤ 1 := by
    have H := smoothSlope_bounds hε x
    rw [abs_of_nonpos H.2]
    linarith only [H.1]
  have hcb (x : ℝ) : |smoothCurvature ε x| ≤ (2 * ε)⁻¹ := by
    rw [abs_of_nonneg (smoothCurvature_nonneg _ _)]
    exact smoothCurvature_le_inv hε x
  have hφb (x : ℝ) (hx : |x| ≤ K) : |smoothNeg ε x| ≤ K + ε / 2 := by
    have h := smoothNeg_bounds hε.le x
    rw [abs_of_nonneg ((le_max_right _ _).trans h.1)]
    exact h.2.trans (add_le_add_right ((max_le (neg_le_abs _) (abs_nonneg _)).trans hx) _)
  refine expected_test_bounded hT (smoothNeg ε) (smoothSlope ε) (smoothCurvature ε) hφm hpm hcm
    hφb hpb hcb (k := 3 / (2 * ε ^ 2)) (by positivity) (by positivity) ?_
    hK hD X M A b a hX hM hA hXm hb ha hc hB hR hI
  intro x m b q hmb hm
  have h₀ := abs_smoothNeg_compensated_step_le hε (x := x) (A := 0) hmb hm
  have hq₀ : 0 ≤ q := (abs_nonneg m).trans hm
  have hUpper : smoothCurvature ε x * q * |b| ≤ (2 * ε)⁻¹ * q * |b| :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (smoothCurvature_le_inv hε x) hq₀) (abs_nonneg _)
  refine (le_of_eq ?_).trans (h₀.trans (add_le_add_left hUpper _))
  congr 1
  ring

end SBM.SelectionLatticeScalarGrid

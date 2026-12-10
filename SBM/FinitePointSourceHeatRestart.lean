import SBM.ZeroTimePointMassHeatSeries
import SBM.PointMassHeatKernelMeasurability

open MeasureTheory Set Filter
open scoped Nat Topology

namespace SBM

theorem finitePointSource_potential_abs_bound {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (z : ℝ) :
    |v (r, z)| ≤ (q / Real.sqrt (2 * Real.pi)) / Real.sqrt r := by
  obtain ⟨hn, hb⟩ := hv.2.1 r hr z
  rw [abs_of_nonneg hn]
  refine hb.trans ((mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq).trans_eq ?_)
  rw [heatKernel, if_pos hr, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  ring

theorem finitePointSource_potential_bound_from_positive_time {q a : ℝ} (hq : 0 ≤ q)
    (ha : 0 < a) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) :
    ∀ r ≥ a, ∀ z, v (r, z) ∈ Icc 0 (q * heatKernel a 0) := by
  intro r hr z
  obtain ⟨hn, hb⟩ := hv.2.1 r (ha.trans_le hr) z
  exact ⟨hn, hb.trans (mul_le_mul_of_nonneg_left
    ((heatKernel_le_at_zero (ha.trans_le hr) _).trans (heatKernel_zero_antitone ha hr)) hq)⟩

theorem measurable_finitePointSourceKilledHeatKernel_joint {q a : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) :
    Measurable (fun p : ℝ × ℝ × ℝ => finitePointSourceKilledHeatKernel v a p.1 p.2.2 p.2.1) := by
  rcases ha.eq_or_lt with h | ha
  · subst a
    refine measurable_of_tendsto_metrizable
      (f := fun n (p : ℝ × ℝ × ℝ) =>
        ∑ k ∈ Finset.range n, pointMassHeatTerm (-v) 0 p.2.2 k p.1 p.2.1)
      (fun n => Finset.measurable_sum _ fun k _ => measurable_pointMassHeatTerm_joint hv.1.neg 0 k) ?_
    apply tendsto_pi_nhds.mpr
    intro p
    have hs : Summable (fun n => pointMassHeatTerm (-v) 0 p.2.2 n p.1 p.2.1) := by
      by_cases hp : 0 < p.1
      · exact (summable_finitePointSourceKilledHeatKernel_zero_time hq hv hp _ _).of_norm
      · apply summable_zero.congr
        intro n
        cases n with
        | zero => simp [pointMassHeatTerm, heatKernel, hp]
        | succ n => simp [pointMassHeatTerm, heatDuhamel, Ioo_eq_empty hp]
    exact hs.hasSum.tendsto_sum_nat
  · exact measurable_pointMassHeatSeries_joint hv.1.neg (mul_nonneg hq (heatKernel_nonneg _ _))
      (fun r hr z => by
        simp only [abs_neg, abs_of_nonneg (hv.2.1 r (ha.trans hr) z).1]
        exact (finitePointSource_potential_bound_from_positive_time hq ha hv r hr.le z).2)

theorem abs_finitePointSourceKilledHeatKernel_zero_le {q s : ℝ} (hq : 0 ≤ q)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (hs : 0 < s) (y x : ℝ) :
    |finitePointSourceKilledHeatKernel v 0 s y x| ≤
      Real.exp (2 * (q / Real.sqrt (2 * Real.pi)) * Real.sqrt s) * heatKernel s (x - y) := by
  let D := q / Real.sqrt (2 * Real.pi)
  have hD : 0 ≤ D := by positivity
  have hb (n : ℕ) : ‖pointMassHeatTerm (-v) 0 y n s x‖ ≤
      (2 * D * Real.sqrt s) ^ n / (n ! : ℝ) * heatKernel s (x - y) := by
    rw [Real.norm_eq_abs]
    exact abs_pointMassHeatTerm_zero_time_le hv.1.neg hD
      (fun r hr z => by simpa only [Pi.neg_apply, abs_neg] using finitePointSource_potential_abs_bound hq hr hv z)
      n hs y x
  have hsum := summable_finitePointSourceKilledHeatKernel_zero_time hq hv hs y x
  have he : HasSum (fun n : ℕ => (2 * D * Real.sqrt s) ^ n / (n ! : ℝ))
      (Real.exp (2 * D * Real.sqrt s)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (2 * D * Real.sqrt s)
  have he' := he.mul_right (heatKernel s (x - y))
  rw [finitePointSourceKilledHeatKernel, pointMassHeatSeries, ← Real.norm_eq_abs, ← he'.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hb he'.summable)

theorem exists_finitePointSourceKilledHeatKernel_heat_envelope {q a T : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) :
    ∃ C > (0 : ℝ), ∀ r ∈ Ioc a T, ∀ y x, |finitePointSourceKilledHeatKernel v a r y x| ≤
      C * heatKernel (r - a) (x - y) := by
  rcases ha.eq_or_lt with h | ha
  · subst a
    let D := q / Real.sqrt (2 * Real.pi)
    refine ⟨Real.exp (2 * D * Real.sqrt T), Real.exp_pos _, fun r hr y x => ?_⟩
    rw [sub_zero]
    exact (abs_finitePointSourceKilledHeatKernel_zero_le hq hv hr.1 y x).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2) (by positivity)))
        (heatKernel_nonneg _ _))
  · let B := q * heatKernel a 0
    have hB : 0 ≤ B := mul_nonneg hq (heatKernel_nonneg _ _)
    refine ⟨Real.exp (B * (T - a)), Real.exp_pos _, fun r hr y x => ?_⟩
    refine (abs_pointMassHeatSeries_le hv.1.neg hB (fun t ht z => ?_) hr x).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) hB)) (heatKernel_nonneg _ _))
    have h := finitePointSource_potential_bound_from_positive_time hq ha hv t ht.1.le z
    simpa only [Pi.neg_apply, abs_neg, abs_of_nonneg h.1] using h.2

/-- Restart the exact finite-source point-mass kernel at a positive split,
including kernels whose initial time is zero. -/
theorem finitePointSourceKilledHeatKernel_restart {q a c s : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hac : a < c) (hcs : c < s)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (y x : ℝ) :
    finitePointSourceKilledHeatKernel v a s y x =
      heatFlow (fun z => finitePointSourceKilledHeatKernel v a c y z) (s - c) x +
      heatDuhamel (fun p => -(v p * finitePointSourceKilledHeatKernel v a p.1 y p.2)) c s x := by
  let w (p : ℝ × ℝ) := finitePointSourceKilledHeatKernel v a p.1 y p.2
  let D := q / Real.sqrt (2 * Real.pi)
  have hw : Measurable w :=
    (measurable_finitePointSourceKilledHeatKernel_joint hq ha hv).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  obtain ⟨C, hC, hb⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope
    (T := s) hq ha hv
  have hD : 0 ≤ D := by positivity
  have hsi : IntegrableOn (fun r : ℝ => (C * D) * (Real.sqrt r)⁻¹) (Ioo a s) :=
    ((integrableOn_invSqrt_pos ((ha.trans_lt hac).trans hcs).le).mono_set
      (Ioo_subset_Ioo_left ha)).const_mul _
  have hm (r : ℝ) (hr : a < r) (z : ℝ) :
      w (r, z) = heatKernel (r - a) (z - y) + heatDuhamel (fun p => -(v p * w p)) a r z := by
    rcases ha.eq_or_lt with h | ha
    · subst a
      simpa only [sub_zero] using finitePointSourceKilledHeatKernel_zero_time_mild hq hv hr y z
    · exact finitePointSourceKilledHeatKernel_mild hq ha hr hv y z
  exact pointMass_mild_restart (hv.1.mul hw).neg hac hcs hsi
    (fun r hr z => by
      rw [abs_neg, abs_mul]
      exact (mul_le_mul (finitePointSource_potential_abs_bound hq (ha.trans_lt hr.1) hv z)
        (hb r ⟨hr.1, hr.2.le⟩ y z) (abs_nonneg _) (div_nonneg hD (Real.sqrt_nonneg _))).trans_eq
        (by rw [div_eq_mul_inv]; ring)) (hm c hac) (hm s (hac.trans hcs)) x

end SBM

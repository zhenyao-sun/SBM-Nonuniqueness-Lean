import SBM.FinitePointSourceHeatRestart
import SBM.AbsorptionDamping

open MeasureTheory Set

namespace SBM

private theorem integral_invSqrt_between {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) :
    (∫ r in Ioo a c, (Real.sqrt r)⁻¹) = 2 * (Real.sqrt c - Real.sqrt a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hac.le]
  have h : (∫ r in a..c, (Real.sqrt r)⁻¹) = ∫ r in a..c, r ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hac.le] at hr
    dsimp only
    rw [Real.rpow_neg (ha.trans hr.1), Real.sqrt_eq_rpow]
  rw [h, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

/-- Nonnegativity of the finite-source Dyson kernel at every nonnegative
start. A short first slab has positive data by the Gaussian majorant,
and the restarted equation preserves the sign. -/
theorem finitePointSourceKilledHeatKernel_nonneg {q a s : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (has : a < s) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (y x : ℝ) :
    0 ≤ finitePointSourceKilledHeatKernel v a s y x := by
  let u (p : ℝ × ℝ) := finitePointSourceKilledHeatKernel v a p.1 y p.2
  let g (p : ℝ × ℝ) := -(v p * u p)
  have hu : Measurable u := (measurable_finitePointSourceKilledHeatKernel_joint hq ha hv).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hg : Measurable g := (hv.1.mul hu).neg
  obtain ⟨C, hC, hU⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope (T := s) hq ha hv
  let D := q / Real.sqrt (2 * Real.pi)
  have hD : 0 ≤ D := by positivity
  let E (r : ℝ) := (C * D) * (2 * (Real.sqrt r - Real.sqrt a))
  have hopen : IsOpen {r : ℝ | E r < 1} := isOpen_lt (by dsimp [E]; fun_prop) continuous_const
  have hEa : a ∈ {r : ℝ | E r < 1} := by simp [E]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen a hEa
  let c := a + min (ε / 2) ((s - a) / 2)
  have hδ : 0 < min (ε / 2) ((s - a) / 2) := lt_min (by positivity) (by linarith)
  have hac : a < c := lt_add_of_pos_right _ hδ
  have hcs : c < s := by dsimp [c]; linarith [min_le_right (ε / 2) ((s - a) / 2)]
  have hc := ha.trans_lt hac
  have hCE : E c < 1 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hac)]
    dsimp [c]
    linarith [min_le_left (ε / 2) ((s - a) / 2)])
  have hgi : IntegrableOn (fun r : ℝ => (C * D) * (Real.sqrt r)⁻¹) (Ioo a c) :=
    ((integrableOn_invSqrt_pos hc.le).mono_set (Ioo_subset_Ioo_left ha)).const_mul _
  have hgb (r : ℝ) (hr : r ∈ Ioo a c) (z : ℝ) :
      |g (r, z)| ≤ ((C * D) * (Real.sqrt r)⁻¹) * heatKernel (r - a) (z - y) := by
    change |-(v (r, z) * u (r, z))| ≤ _
    rw [abs_neg, abs_mul]
    exact (mul_le_mul (finitePointSource_potential_abs_bound hq (ha.trans_lt hr.1) hv z)
      (hU r ⟨hr.1, hr.2.le.trans hcs.le⟩ y z) (abs_nonneg _)
      (div_nonneg hD (Real.sqrt_nonneg _))).trans_eq (by rw [div_eq_mul_inv]; ring)
  have hmild (z : ℝ) :
      u (c, z) = heatKernel (c - a) (z - y) + heatDuhamel g a c z := by
    rcases ha.eq_or_lt with h | ha
    · subst a
      simpa only [sub_zero] using finitePointSourceKilledHeatKernel_zero_time_mild hq hv hac y z
    · exact finitePointSourceKilledHeatKernel_mild hq ha hac hv y z
  have hInit (z : ℝ) : 0 ≤ u (c, z) := by
    have hd := abs_heatDuhamel_le_pointMassEnvelope hg hgi hgb z
    rw [integral_const_mul, integral_invSqrt_between ha hac] at hd
    change |heatDuhamel g a c z| ≤ E c * heatKernel (c - a) (z - y) at hd
    have hn := mul_le_mul_of_nonneg_right hCE.le (heatKernel_nonneg (c - a) (z - y))
    rw [hmild]
    linarith [neg_le_abs (heatDuhamel g a c z)]
  let M := C * heatKernel (c - a) 0
  let B := q * heatKernel c 0
  let κ := B + 1
  have hB : 0 ≤ B := mul_nonneg hq (heatKernel_nonneg _ _)
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hM : 0 ≤ M := mul_nonneg hC.le (heatKernel_nonneg _ _)
  have huBound (r : ℝ) (hr : r ∈ Icc c s) (z : ℝ) : |u (r, z)| ≤ M := by
    refine (hU r ⟨hac.trans_le hr.1, hr.2⟩ y z).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact (heatKernel_le_at_zero (sub_pos.mpr (hac.trans_le hr.1)) _).trans
      (heatKernel_zero_antitone (sub_pos.mpr hac) (sub_le_sub_right hr.1 a))
  have hV (r : ℝ) (hr : c ≤ r) (z : ℝ) : v (r, z) ∈ Icc 0 B :=
    finitePointSource_potential_bound_from_positive_time hq hc hv r hr z
  have hgBound (r : ℝ) (hr : r ∈ Ioo c s) (z : ℝ) : |g (r, z)| ≤ B * M := by
    change |-(v (r, z) * u (r, z))| ≤ _
    rw [abs_neg, abs_mul, abs_of_nonneg (hV r hr.1.le z).1]
    exact mul_le_mul (hV r hr.1.le z).2 (huBound r ⟨hr.1.le, hr.2.le⟩ z) (abs_nonneg _) hB
  have hsmall : κ * ((1 - Real.exp (κ * (c - s))) / κ) < 1 := by
    calc
      _ = 1 - Real.exp (κ * (c - s)) := by field_simp
      _ < 1 := by linarith [Real.exp_pos (κ * (c - s))]
  have hEq (r : ℝ) (hr : r ∈ Icc c s) (z : ℝ) :
      u (r, z) = heatFlow (fun w => u (c, w)) (r - c) z + heatDuhamel g c r z := by
    rcases hr.1.eq_or_lt with hh | hh
    · subst r
      simp [heatFlow, heatDuhamel]
    · exact finitePointSourceKilledHeatKernel_restart hq ha hac hh hv y z
  exact mildHeat_nonneg_of_dampedKilling (hu.comp (measurable_const.prodMk measurable_id)) hInit hu hg
    hcs.le hκ hκ.le (mul_nonneg hB hM) hsmall (huBound c ⟨le_rfl, hcs.le⟩) huBound hgBound hEq
    (fun r hr z => ⟨sub_nonneg.mpr ((hV r hr.1.le z).2.trans (by dsimp [κ]; linarith)),
      sub_le_self _ (hV r hr.1.le z).1⟩) (fun _ _ _ => le_rfl)
    s ⟨hcs.le, le_rfl⟩ x

/-- Unconditional domination of the physical killed kernel by free heat. -/
theorem finitePointSourceKilledHeatKernel_mem_Icc_free {q a s : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (has : a < s) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (y x : ℝ) :
    finitePointSourceKilledHeatKernel v a s y x ∈ Icc 0 (heatKernel (s - a) (x - y)) := by
  refine ⟨finitePointSourceKilledHeatKernel_nonneg hq ha has hv y x, ?_⟩
  have hh : finitePointSourceKilledHeatKernel v a s y x = heatKernel (s - a) (x - y) +
      heatDuhamel (fun p => -(v p * finitePointSourceKilledHeatKernel v a p.1 y p.2)) a s x := by
    rcases ha.eq_or_lt with h | ha
    · subst a
      simpa only [sub_zero] using finitePointSourceKilledHeatKernel_zero_time_mild hq hv has y x
    · exact finitePointSourceKilledHeatKernel_mild hq ha has hv y x
  rw [hh]
  apply add_le_of_nonpos_right
  unfold heatDuhamel
  apply setIntegral_nonpos measurableSet_Ioo
  intro r hr
  rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
  apply integral_nonpos
  intro z
  exact mul_nonpos_of_nonneg_of_nonpos (heatKernel_nonneg _ _)
    (neg_nonpos.mpr (mul_nonneg (hv.2.1 r (ha.trans_lt hr.1) z).1
      (finitePointSourceKilledHeatKernel_nonneg hq ha hr.1 hv y z)))

end SBM

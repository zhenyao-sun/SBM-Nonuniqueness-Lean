import SBM.FinitePointSourceKilledHeatKernel

open MeasureTheory Set
open scoped Nat Topology

namespace SBM

private noncomputable def earlyCoeff (D s : ℝ) (n : ℕ) : ℝ :=
  (2 * D * Real.sqrt s) ^ n / (n ! : ℝ)

private noncomputable def earlyMajorant (D : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (D / Real.sqrt r) * earlyCoeff D r n

private theorem earlyMajorant_eq_rpow (D : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    earlyMajorant D n r =
      (D * (2 * D) ^ n / (n ! : ℝ)) * r ^ (((n : ℝ) - 1) / 2) := by
  have hs : Real.sqrt r = r ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow r
  have he : r ^ (((n : ℝ) - 1) / 2) =
      (Real.sqrt r) ^ n / Real.sqrt r := by
    rw [show ((n : ℝ) - 1) / 2 = (1 / 2 : ℝ) * n - 1 / 2 by ring,
      Real.rpow_sub hr, Real.rpow_mul hr.le, Real.rpow_natCast, ← hs]
  rw [earlyMajorant, earlyCoeff, mul_pow, he]
  ring

private theorem integrable_earlyMajorant {s : ℝ} (hs : 0 < s) (D : ℝ) (n : ℕ) :
    IntegrableOn (earlyMajorant D n) (Ioo 0 s) := by
  have hn : (-1 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h : IntegrableOn (fun r : ℝ => r ^ (((n : ℝ) - 1) / 2)) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mp (intervalIntegral.intervalIntegrable_rpow' hn)
  exact ((h.mono_set Ioo_subset_Ioc_self).const_mul (D * (2 * D) ^ n / (n ! : ℝ))).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => (earlyMajorant_eq_rpow D n hr.1).symm)

private theorem integral_earlyMajorant {s : ℝ} (hs : 0 < s) (D : ℝ) (n : ℕ) :
    (∫ r in Ioo 0 s, earlyMajorant D n r) = earlyCoeff D s (n + 1) := by
  have hn : (-1 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun r hr => earlyMajorant_eq_rpow D n hr.1),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
    integral_rpow (Or.inl hn), Real.zero_rpow (by linarith : ((n : ℝ) - 1) / 2 + 1 ≠ 0),
    sub_zero, show ((n : ℝ) - 1) / 2 + 1 = (1 / 2 : ℝ) * (n + 1) by ring,
    Real.rpow_mul hs.le, ← Nat.cast_succ, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  simp only [earlyCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow]
  field_simp
  ring

private theorem measurable_zeroTime_term {A : ℝ × ℝ → ℝ} (hA : Measurable A) (y : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => pointMassHeatTerm A 0 y n p.1 p.2) := by
  induction n with
  | zero =>
    have hpair : Measurable (fun p : ℝ × ℝ => heatKernel p.1 (p.2 - y)) := by
      unfold heatKernel
      apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      · fun_prop
      · exact measurable_const
    simpa only [pointMassHeatTerm, sub_zero] using hpair
  | succ _ ih => exact measurable_heatDuhamel (hA.mul ih) 0

/-- The point-mass insertions converge even when the coefficient has the
integrable time singularity `D / sqrt r` at the initial time zero. -/
theorem abs_pointMassHeatTerm_zero_time_le {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {D : ℝ} (hD : 0 ≤ D) (hAb : ∀ r > 0, ∀ z, |A (r, z)| ≤ D / Real.sqrt r)
    (n : ℕ) {s : ℝ} (hs : 0 < s) (y x : ℝ) :
    |pointMassHeatTerm A 0 y n s x| ≤
      ((2 * D * Real.sqrt s) ^ n / (n ! : ℝ)) * heatKernel s (x - y) := by
  change _ ≤ earlyCoeff D s n * _
  induction n generalizing s x with
  | zero => simp [pointMassHeatTerm, earlyCoeff, abs_of_nonneg (heatKernel_nonneg _ _)]
  | succ n ih =>
    rw [pointMassHeatTerm, ← integral_earlyMajorant hs]
    have hh := abs_heatDuhamel_le_pointMassEnvelope
      (hA.mul (measurable_zeroTime_term hA y n)) (integrable_earlyMajorant hs D n)
      (a := 0) (y := y) (fun r hr z => ?_) x
    · simpa only [sub_zero] using hh
    · simp only [sub_zero]
      rw [abs_mul, earlyMajorant, mul_assoc]
      exact mul_le_mul (hAb r hr.1 z) (ih hr.1 z) (abs_nonneg _)
        (div_nonneg hD (Real.sqrt_nonneg _))

private theorem zeroTime_terms_summable {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {D : ℝ} (hD : 0 ≤ D) (hAb : ∀ r > 0, ∀ z, |A (r, z)| ≤ D / Real.sqrt r)
    {s : ℝ} (hs : 0 < s) (y x : ℝ) :
    Summable (fun n => pointMassHeatTerm A 0 y n s x) :=
  ((Real.summable_pow_div_factorial (2 * D * Real.sqrt s)).mul_right
    (heatKernel s (x - y))).of_norm_bounded
      (fun n => by simpa only [Real.norm_eq_abs] using abs_pointMassHeatTerm_zero_time_le hA hD hAb n hs y x)

/-- The homogeneous zero-start mild problem has only the zero solution
in the Gaussian envelope, even for inverse-square-root time singularity. -/
theorem pointMassHeat_zero_time_zero_of_homogeneous_mild {A w : ℝ × ℝ → ℝ}
    (hA : Measurable A) (hw : Measurable w) {D C T y : ℝ} (hD : 0 ≤ D)
    (hAb : ∀ r > 0, ∀ z, |A (r, z)| ≤ D / Real.sqrt r)
    (hW : ∀ s ∈ Ioc 0 T, ∀ x, |w (s, x)| ≤ C * heatKernel s (x - y))
    (hEq : ∀ s ∈ Ioc 0 T, ∀ x, w (s, x) = heatDuhamel (fun p => A p * w p) 0 s x) :
    ∀ s ∈ Ioc 0 T, ∀ x, w (s, x) = 0 := by
  have hstep (n : ℕ) : ∀ s ∈ Ioc 0 T, ∀ x,
      |w (s, x)| ≤ (C * earlyCoeff D s n) * heatKernel s (x - y) := by
    induction n with
    | zero => simpa [earlyCoeff] using hW
    | succ n ih =>
      intro s hs x
      have hb := (integrable_earlyMajorant hs.1 D n).const_mul C
      have hh := abs_heatDuhamel_le_pointMassEnvelope (hA.mul hw) hb (a := 0) (y := y)
        (fun r hr z => by
          rw [sub_zero, abs_mul]
          calc
            _ ≤ (D / Real.sqrt r) * ((C * earlyCoeff D r n) * heatKernel r (z - y)) :=
              mul_le_mul (hAb r hr.1 z) (ih r ⟨hr.1, hr.2.le.trans hs.2⟩ z)
                (abs_nonneg _) (div_nonneg hD (Real.sqrt_nonneg _))
            _ = _ := by rw [earlyMajorant]; ring) x
      rw [integral_const_mul, integral_earlyMajorant hs.1, sub_zero] at hh
      rwa [hEq s hs]
  intro s hs x
  have hh : Summable (fun n => (C * earlyCoeff D s n) * heatKernel s (x - y)) :=
    ((Real.summable_pow_div_factorial (2 * D * Real.sqrt s)).mul_left C).mul_right _
  exact abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hh.tendsto_atTop_zero fun n => hstep n s hs x)
    (abs_nonneg _))

set_option maxHeartbeats 400000 in
/-- Pointwise mild evolution of the singular zero-time series. Both
integrations in the Duhamel term admit summable absolute majorants. -/
theorem pointMassHeatSeries_zero_time_mild {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {D s : ℝ} (hD : 0 ≤ D) (hAb : ∀ r > 0, ∀ z, |A (r, z)| ≤ D / Real.sqrt r)
    (hs : 0 < s) (y x : ℝ) :
    pointMassHeatSeries A 0 y s x = heatKernel s (x - y) +
      heatDuhamel (fun p => A p * pointMassHeatSeries A 0 y p.1 p.2) 0 s x := by
  let g (n : ℕ) (p : ℝ × ℝ) := A p * pointMassHeatTerm A 0 y n p.1 p.2
  let f (n : ℕ) (r : ℝ) := heatFlow (fun z => g n (r, z)) (s - r) x
  let k := heatKernel s (x - y)
  have hG (n : ℕ) : (∀ r ∈ Ioo 0 s,
      Integrable (fun z => heatKernel (s - r) (x - z) * g n (r, z)) ∧
      (∫ z, |heatKernel (s - r) (x - z) * g n (r, z)|) ≤ earlyMajorant D n r * k) ∧
      IntegrableOn (f n) (Ioo 0 s) ∧ ∀ r ∈ Ioo 0 s, |f n r| ≤ earlyMajorant D n r * k := by
    simpa only [sub_zero] using pointMassHeat_source_integrable
      (hA.mul (measurable_zeroTime_term hA y n)) (integrable_earlyMajorant hs D n)
      (a := 0) (y := y) (fun r hr z => by
        change |A (r, z) * pointMassHeatTerm A 0 y n r z| ≤ _
        rw [sub_zero, abs_mul, earlyMajorant, mul_assoc]
        exact mul_le_mul (hAb r hr.1 z) (abs_pointMassHeatTerm_zero_time_le hA hD hAb n hr.1 y z)
          (abs_nonneg _) (div_nonneg hD (Real.sqrt_nonneg _))) x
  have hh (r : ℝ) (hr : r ∈ Ioo 0 s) :
      heatFlow (fun z => A (r, z) * pointMassHeatSeries A 0 y r z) (s - r) x =
        ∑' n, f n r := by
    simp only [f, heatFlow, if_pos (sub_pos.mpr hr.2)]
    have hi : ∀ n, Integrable (fun z => heatKernel (s - r) (x - z) * g n (r, z)) :=
      fun n => ((hG n).1 r hr).1
    have hc : Summable (fun n => earlyMajorant D n r * k) :=
      ((Real.summable_pow_div_factorial (2 * D * Real.sqrt r)).mul_left (D / Real.sqrt r)).mul_right k
    have hn : Summable (fun n => ∫ z, ‖heatKernel (s - r) (x - z) * g n (r, z)‖) :=
      hc.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => by
        simpa only [Real.norm_eq_abs] using ((hG n).1 r hr).2)
    refine ((integral_congr_ae (ae_of_all _ (fun z => ?_))).trans
      (integral_tsum_of_summable_integral_norm hi hn).symm)
    simp [g, pointMassHeatSeries, tsum_mul_left]
  have hsum : Summable (fun n => ∫ r in Ioo 0 s, ‖f n r‖) := by
    have hc : Summable (fun n => earlyCoeff D s (n + 1) * k) :=
      ((Real.summable_pow_div_factorial (2 * D * Real.sqrt s)).comp_injective Nat.succ_injective).mul_right k
    refine hc.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    rw [← integral_earlyMajorant hs, ← integral_mul_const]
    exact integral_mono_ae (hG n).2.1.norm ((integrable_earlyMajorant hs D n).mul_const k)
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        simpa only [Real.norm_eq_abs] using (hG n).2.2 r hr)
  have hd : heatDuhamel (fun p => A p * pointMassHeatSeries A 0 y p.1 p.2) 0 s x =
      ∑' n, pointMassHeatTerm A 0 y (n + 1) s x := by
    unfold heatDuhamel
    rw [setIntegral_congr_fun measurableSet_Ioo hh]
    exact (integral_tsum_of_summable_integral_norm (F := f) (fun n => (hG n).2.1) hsum).symm
  rw [hd, pointMassHeatSeries]
  simpa only [pointMassHeatTerm, sub_zero] using (zeroTime_terms_summable hA hD hAb hs y x).tsum_eq_zero_add

private theorem zeroTime_potential_bound {q : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ}
    (hv : IsPointSourceLimit q 0 v) :
    ∀ r > 0, ∀ z, |(-v) (r, z)| ≤ (q / Real.sqrt (2 * Real.pi)) / Real.sqrt r := by
  intro r hr z
  obtain ⟨h₀, h₁⟩ := hv.2.1 r hr z
  simp only [Pi.neg_apply, abs_neg, abs_of_nonneg h₀]
  refine h₁.trans ((mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq).trans_eq ?_)
  rw [heatKernel, if_pos hr, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  ring

/-- Absolute convergence for the actual finite absorption potential at
initial time zero, with the same heat point mass as at positive starts. -/
theorem summable_finitePointSourceKilledHeatKernel_zero_time {q s : ℝ} (hq : 0 ≤ q)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (hs : 0 < s) (y x : ℝ) :
    Summable (fun n => ‖pointMassHeatTerm (-v) 0 y n s x‖) :=
  (zeroTime_terms_summable hv.1.neg (div_nonneg hq (Real.sqrt_nonneg _))
    (zeroTime_potential_bound hq hv) hs y x).norm

/-- The finite-source kernel started at time zero solves the physical
point-mass mild equation with its actual absorption potential. -/
theorem finitePointSourceKilledHeatKernel_zero_time_mild {q s : ℝ} (hq : 0 ≤ q)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (hs : 0 < s) (y x : ℝ) :
    finitePointSourceKilledHeatKernel v 0 s y x = heatKernel s (x - y) +
      heatDuhamel (fun p => -(v p * finitePointSourceKilledHeatKernel v 0 p.1 y p.2)) 0 s x := by
  simpa only [finitePointSourceKilledHeatKernel, Pi.neg_apply, neg_mul] using
    pointMassHeatSeries_zero_time_mild hv.1.neg (div_nonneg hq (Real.sqrt_nonneg _))
      (zeroTime_potential_bound hq hv) hs y x

end SBM

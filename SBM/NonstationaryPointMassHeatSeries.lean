import SBM.PointMassHeatMildUniqueness

open MeasureTheory Set Filter
open scoped Topology Nat

namespace SBM

/-- The (n)th insertion for a space-time coefficient, based at a point
mass at time `a`. A killing coefficient enters with a minus sign. -/
noncomputable def pointMassHeatTerm (A : ℝ × ℝ → ℝ) (a y : ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => fun s x => heatKernel (s - a) (x - y)
  | n + 1 => heatDuhamel (fun p => A p * pointMassHeatTerm A a y n p.1 p.2) a

private theorem measurable_pointMassHeatTerm {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    (a y : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => pointMassHeatTerm A a y n p.1 p.2) := by
  induction n with
  | zero =>
    change Measurable (fun p : ℝ × ℝ => heatKernel (p.1 - a) (p.2 - y))
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_fst.sub_const a))
    · fun_prop
    · exact measurable_const
  | succ n ih => exact measurable_heatDuhamel (hA.mul ih) a

private noncomputable def pointMassCoeff (B t : ℝ) (n : ℕ) : ℝ :=
  (B * t) ^ n / (n ! : ℝ)

private theorem pointMassCoeff_summable (B t : ℝ) : Summable (pointMassCoeff B t) :=
  Real.summable_pow_div_factorial _

private theorem pointMass_integral_coeff {a s B : ℝ} (has : a < s) (n : ℕ) :
    (∫ r in Ioo a s, B * pointMassCoeff B (r - a) n) =
      pointMassCoeff B (s - a) (n + 1) := by
  have he (r : ℝ) : B * pointMassCoeff B (r - a) n =
      (B ^ (n + 1) / (n ! : ℝ)) * (r - a) ^ n := by
    simp only [pointMassCoeff, mul_pow, pow_succ B]
    ring
  simp_rw [he, integral_const_mul]
  have hpower : (∫ r in Ioo a s, (r - a) ^ n) =
      (s - a) ^ (n + 1) / ((n : ℝ) + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le has.le]
    calc
      _ = ∫ t in a - a..s - a, t ^ n :=
        intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ n) a
      _ = _ := by rw [integral_pow]; simp
  rw [hpower]
  simp only [pointMassCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow]
  field_simp

theorem abs_pointMassHeatTerm_le {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {a T y B : ℝ} (hB : 0 ≤ B) (hAb : ∀ r ∈ Ioo a T, ∀ z, |A (r, z)| ≤ B)
    (n : ℕ) {s : ℝ} (hs : s ∈ Ioc a T) (x : ℝ) :
    |pointMassHeatTerm A a y n s x| ≤
      ((B * (s - a)) ^ n / (n ! : ℝ)) * heatKernel (s - a) (x - y) := by
  change _ ≤ pointMassCoeff B (s - a) n * _
  induction n generalizing s x with
  | zero => simp [pointMassHeatTerm, pointMassCoeff, abs_of_nonneg (heatKernel_nonneg _ _)]
  | succ n ih =>
    rw [pointMassHeatTerm, ← pointMass_integral_coeff hs.1]
    refine abs_heatDuhamel_le_pointMassEnvelope (hA.mul (measurable_pointMassHeatTerm hA a y n))
      ((Continuous.integrableOn_Icc (by unfold pointMassCoeff; fun_prop)).mono_set Ioo_subset_Icc_self)
      (fun r hr z => ?_) x
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hAb r ⟨hr.1, hr.2.trans_le hs.2⟩ z)
      (ih ⟨hr.1, hr.2.le.trans hs.2⟩ z) (abs_nonneg _) hB

/-- Deterministic Dyson series for point-mass heat flow with a space-time
multiplication coefficient. Use `-A` for the killing potential `A`. -/
noncomputable def pointMassHeatSeries (A : ℝ × ℝ → ℝ) (a y s x : ℝ) : ℝ :=
  ∑' n, pointMassHeatTerm A a y n s x

private theorem pointMass_terms_summable {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {a T y B : ℝ} (hB : 0 ≤ B) (hAb : ∀ r ∈ Ioo a T, ∀ z, |A (r, z)| ≤ B)
    {s : ℝ} (hs : s ∈ Ioc a T) (x : ℝ) :
    Summable (fun n => pointMassHeatTerm A a y n s x) :=
  ((pointMassCoeff_summable B (s - a)).mul_right (heatKernel (s - a) (x - y))).of_norm_bounded fun n =>
    by simpa only [Real.norm_eq_abs] using abs_pointMassHeatTerm_le hA hB hAb n hs x

theorem measurable_pointMassHeatSeries {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {a y B : ℝ} (hB : 0 ≤ B) (hAb : ∀ r > a, ∀ z, |A (r, z)| ≤ B) :
    Measurable (fun p : ℝ × ℝ => pointMassHeatSeries A a y p.1 p.2) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : ℝ × ℝ) => ∑ k ∈ Finset.range n, pointMassHeatTerm A a y k p.1 p.2)
    (fun n => Finset.measurable_sum _ fun k _ => measurable_pointMassHeatTerm hA a y k) ?_
  apply tendsto_pi_nhds.mpr
  intro p
  have hs : Summable (fun n => pointMassHeatTerm A a y n p.1 p.2) := by
    by_cases hp : a < p.1
    · exact pointMass_terms_summable hA hB (fun r hr => hAb r hr.1) ⟨hp, le_rfl⟩ _
    · apply summable_zero.congr
      intro n
      cases n with
      | zero => simp [pointMassHeatTerm, heatKernel, sub_pos, hp]
      | succ n =>
        simp [pointMassHeatTerm, heatDuhamel, Ioo_eq_empty hp]
  exact hs.hasSum.tendsto_sum_nat

theorem abs_pointMassHeatSeries_le {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {a T y B s : ℝ} (hB : 0 ≤ B) (hAb : ∀ r ∈ Ioo a T, ∀ z, |A (r, z)| ≤ B)
    (hs : s ∈ Ioc a T) (x : ℝ) :
    |pointMassHeatSeries A a y s x| ≤ Real.exp (B * (s - a)) * heatKernel (s - a) (x - y) := by
  have he : HasSum (pointMassCoeff B (s - a)) (Real.exp (B * (s - a))) := by
    simpa only [pointMassCoeff, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp ℝ (B * (s - a)))
  rw [pointMassHeatSeries, ← (he.mul_right (heatKernel (s - a) (x - y))).tsum_eq]
  rw [← Real.norm_eq_abs]
  have hnorm (n : ℕ) : ‖pointMassHeatTerm A a y n s x‖ ≤
      pointMassCoeff B (s - a) n * heatKernel (s - a) (x - y) := by
    simpa only [Real.norm_eq_abs] using abs_pointMassHeatTerm_le hA hB hAb n hs x
  have hsum := (pointMass_terms_summable (y := y) hA hB hAb hs x).norm
  exact (norm_tsum_le_tsum_norm hsum).trans
    (hsum.tsum_le_tsum hnorm (he.summable.mul_right _))

set_option maxHeartbeats 400000 in
/-- The signed insertion series solves the physical linear mild equation
pointwise from a point mass, including spatial and temporal integrability
of the insertions. -/
theorem pointMassHeatSeries_mild {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {a T y B s : ℝ} (hB : 0 ≤ B) (hAb : ∀ r ∈ Ioo a T, ∀ z, |A (r, z)| ≤ B)
    (hs : s ∈ Ioc a T) (x : ℝ) :
    pointMassHeatSeries A a y s x = heatKernel (s - a) (x - y) +
      heatDuhamel (fun p => A p * pointMassHeatSeries A a y p.1 p.2) a s x := by
  let g (n : ℕ) (p : ℝ × ℝ) := A p * pointMassHeatTerm A a y n p.1 p.2
  let b (n : ℕ) (r : ℝ) := B * pointMassCoeff B (r - a) n
  let f (n : ℕ) (r : ℝ) := heatFlow (fun z => g n (r, z)) (s - r) x
  let k := heatKernel (s - a) (x - y)
  have hb (n : ℕ) : IntegrableOn (b n) (Ioo a s) := by
    have hc : Continuous (b n) := by unfold b pointMassCoeff; fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hG (n : ℕ) : (∀ r ∈ Ioo a s,
      Integrable (fun z => heatKernel (s - r) (x - z) * g n (r, z)) ∧
      (∫ z, |heatKernel (s - r) (x - z) * g n (r, z)|) ≤ b n r * k) ∧
      IntegrableOn (f n) (Ioo a s) ∧ ∀ r ∈ Ioo a s, |f n r| ≤ b n r * k := pointMassHeat_source_integrable
    (hA.mul (measurable_pointMassHeatTerm hA a y n))
    (b := b n) (a := a) (s := s)
    (hb n)
    (fun r hr z => by
      change |A (r, z) * pointMassHeatTerm A a y n r z| ≤ _
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hAb r ⟨hr.1, hr.2.trans_le hs.2⟩ z)
        (abs_pointMassHeatTerm_le hA hB hAb n ⟨hr.1, hr.2.le.trans hs.2⟩ z)
        (abs_nonneg _) hB) x
  have hh (r : ℝ) (hr : r ∈ Ioo a s) :
      heatFlow (fun z => A (r, z) * pointMassHeatSeries A a y r z) (s - r) x =
        ∑' n, f n r := by
    simp only [f, heatFlow, if_pos (sub_pos.mpr hr.2)]
    have hi : ∀ n, Integrable (fun z => heatKernel (s - r) (x - z) * g n (r, z)) :=
      fun n => ((hG n).1 r hr).1
    have hn : Summable (fun n => ∫ z, ‖heatKernel (s - r) (x - z) * g n (r, z)‖) :=
      ((pointMassCoeff_summable B (r - a)).mul_left B |>.mul_right k).of_nonneg_of_le
        (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => by
          simpa only [Real.norm_eq_abs] using ((hG n).1 r hr).2)
    refine ((integral_congr_ae (ae_of_all _ (fun z => ?_))).trans
      (integral_tsum_of_summable_integral_norm hi hn).symm)
    simp [g, pointMassHeatSeries, tsum_mul_left]
  have hsum : Summable (fun n => ∫ r in Ioo a s, ‖f n r‖) := by
    have hc := ((pointMassCoeff_summable B (s - a)).comp_injective Nat.succ_injective).mul_right k
    refine hc.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    change _ ≤ pointMassCoeff B (s - a) (n + 1) * k
    rw [← pointMass_integral_coeff hs.1, ← integral_mul_const]
    exact integral_mono_ae (hG n).2.1.norm
      ((hb n).mul_const k)
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        simpa only [Real.norm_eq_abs] using (hG n).2.2 r hr)
  have hd : heatDuhamel (fun p => A p * pointMassHeatSeries A a y p.1 p.2) a s x =
      ∑' n, pointMassHeatTerm A a y (n + 1) s x := by
    unfold heatDuhamel
    rw [setIntegral_congr_fun measurableSet_Ioo hh]
    exact (integral_tsum_of_summable_integral_norm (F := f) (fun n => (hG n).2.1) hsum).symm
  rw [hd, pointMassHeatSeries]
  exact (pointMass_terms_summable hA hB hAb hs x).tsum_eq_zero_add

end SBM

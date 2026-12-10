import SBM.PointSourceFiniteLogPotential

open MeasureTheory Filter Set
open scoped Topology

namespace SBM

private theorem heatFlow_tendsto_of_uniform_bound {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Measurable (f n)) {M : ℝ} (hM : ∀ n x, |f n x| ≤ M)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun n => heatFlow (f n) t x) atTop (𝓝 (heatFlow g t x)) := by
  simp only [heatFlow, if_pos ht]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => heatKernel t (x - y) * M)
  · exact Eventually.of_forall fun n =>
      (((continuous_heatKernel ht).comp (by fun_prop)).measurable.mul (hf n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hM n y) (heatKernel_nonneg _ _)
  · exact (integrable_heatKernel_sub ht x).mul_const M
  · exact ae_of_all _ fun y => (hlim y).const_mul _

/-- Restarted quadratic mild identities are stable under pointwise convergence
with a common boundedness estimate on the positive-time slab. -/
theorem quadraticAbsorption_restart_of_tendsto {U : ℕ → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hU : ∀ n, Measurable (U n)) {a s M : ℝ} (has : a < s)
    (hbound : ∀ n v, v ∈ Icc a s → ∀ x, |U n (v, x)| ≤ M)
    (hlim : ∀ v, v ∈ Icc a s → ∀ x, Tendsto (fun n => U n (v, x)) atTop (𝓝 (u (v, x))))
    (hmild : ∀ n x, U n (s, x) = quadraticAbsorptionMap (fun y => U n (a, y)) (U n) a s x)
    (x : ℝ) : u (s, x) = quadraticAbsorptionMap (fun y => u (a, y)) u a s x := by
  have ha : a ∈ Icc a s := ⟨le_rfl, has.le⟩
  have hs : s ∈ Icc a s := ⟨has.le, le_rfl⟩
  have hinit := heatFlow_tendsto_of_uniform_bound
    (fun n => (hU n).comp (measurable_const.prodMk measurable_id))
    (fun n => hbound n a ha) (hlim a ha) (sub_pos.mpr has) x
  have hd : Tendsto (fun n => heatDuhamel (fun p => U n p ^ 2) a s x) atTop
      (𝓝 (heatDuhamel (fun p => u p ^ 2) a s x)) := by
    unfold heatDuhamel
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2)
    · exact Eventually.of_forall fun n =>
        ((measurable_heatFlow_source_varying ((hU n).pow_const 2) s).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
      rw [Real.norm_eq_abs]
      apply abs_heatFlow_le (((hU n).comp (measurable_const.prodMk measurable_id)).pow_const 2)
      intro y
      change |U n (v, y) ^ 2| ≤ M ^ 2
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (U n (v, y))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound n v ⟨hv.1.le, hv.2.le⟩ y) _
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
      have hv' : v ∈ Icc a s := ⟨hv.1.le, hv.2.le⟩
      refine heatFlow_tendsto_of_uniform_bound (M := M ^ 2)
        (fun n => ((hU n).comp (measurable_const.prodMk measurable_id)).pow_const 2)
        (fun n y => ?_) (fun y => (hlim v hv' y).pow 2) (sub_pos.mpr hv.2) x
      change |U n (v, y) ^ 2| ≤ M ^ 2
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (U n (v, y))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound n v hv' y) _
  have h := hlim s hs x
  simp_rw [hmild, quadraticAbsorptionMap] at h
  exact tendsto_nhds_unique h (hinit.sub (hd.const_mul (1 / 2 : ℝ)))

/-- Every finite point-source solution satisfies the restarted mild equation
between any two strictly positive times. -/
theorem IsPointSourceLimit.restart {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hq : 0 ≤ q) {a s : ℝ} (ha : 0 < a) (has : a < s)
    (x : ℝ) : u (s, x) = quadraticAbsorptionMap (fun z => u (a, z)) u a s x := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU using fun n : ℕ => exists_isRegularizedPointSource hq (hε n) y
  refine quadraticAbsorption_restart_of_tendsto (fun n => (hU n).1) has
    (M := q * heatKernel a 0) (fun n v hv z => ?_)
    (fun v hv z => hu.tendsto_of_sequence hε hε₀ hU (ha.trans_le hv.1) z)
    (fun n z => ?_) x
  · have hvε : 0 < v + ε n := by linarith [hv.1, hε n]
    obtain ⟨hn, hbound, _⟩ := (hU n).2 v (ha.le.trans hv.1) z
    rw [abs_of_nonneg hn]
    exact hbound.trans (mul_le_mul_of_nonneg_left
      ((heatKernel_le_at_zero hvε _).trans (heatKernel_zero_antitone ha (by linarith [hv.1, hε n]))) hq)
  · have hinit : Measurable (fun z => q * heatKernel (ε n) (z - y)) :=
      ((continuous_heatKernel (hε n)).comp (by fun_prop)).measurable.const_mul _
    refine quadraticAbsorption_restart hinit (hU n).1 ha.le has.le
      (M := q * heatKernel (ε n) 0) (R := q * heatKernel (ε n) 0)
      (fun z => ?_) (fun r hr z => ?_)
      (fun z => ((hU n).2 a ha.le z).2.2)
      (fun z => ((hU n).2 s (ha.trans has).le z).2.2) z
    · rw [abs_of_nonneg (mul_nonneg hq (heatKernel_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (heatKernel_le_at_zero (hε n) _) hq
    · have h := (hU n).uniform_bound hq (hε n) hr.1.le z
      rw [abs_of_nonneg h.1]
      exact h.2

/-- The infinite-strength self-similar field associated to the time-one
profile. -/
noncomputable def infinitePointSource (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  F (p.2 / Real.sqrt p.1) / p.1

/-- The actual infinite-strength profile generates a restarted quadratic
mild evolution at all positive times by parabolic scaling. -/
theorem exists_pointSourceProfile_restart {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ L : NNReal, ∃ F : ℝ → ℝ, LipschitzWith L F ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x) ∧
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, F x - u (1, x) ∈ Icc 0 e) ∧
      ∀ a > 0, ∀ s > a, ∀ x, infinitePointSource F (s, x) =
        quadraticAbsorptionMap (fun z => infinitePointSource F (a, z))
          (infinitePointSource F) a s x := by
  obtain ⟨C, hC, L, F, hF, hbar, _, hconv⟩ := exists_pointSourceProfile_uniform hd hd'
  obtain ⟨B, hB, henvelope⟩ := exists_pointSourceLimit_gaussianEnvelope hd hd'
  choose U hU using fun n : ℕ => exists_isPointSourceLimit (Nat.cast_nonneg n) 0
  have hlim (v : ℝ) (hv : 0 < v) (x : ℝ) :
      Tendsto (fun n => U n (v, x)) atTop (𝓝 (infinitePointSource F (v, x))) := by
    let r := Real.sqrt v
    have hr : 0 < r := Real.sqrt_pos.mpr hv
    have hrsq : r ^ 2 = v := Real.sq_sqrt hv.le
    choose W hW using fun n : ℕ => exists_isPointSourceLimit (mul_nonneg (Nat.cast_nonneg n) hr.le) 0
    have hscale (n : ℕ) : W n (1, x / r) = v * U n (v, x) := by
      have h := (hU n).parabolic_scale (hW n) (Nat.cast_nonneg n) hr zero_lt_one (x / r)
      rw [mul_one, mul_div_cancel₀ _ hr.ne', hrsq] at h
      exact h.symm
    have hw : Tendsto (fun n => W n (1, x / r)) atTop (𝓝 (F (x / r))) := by
      apply Metric.tendsto_nhds.mpr
      intro e he
      obtain ⟨N, hN⟩ := hconv (e / 2) (by positivity)
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) * r) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hr
      refine (hnat.eventually (eventually_ge_atTop (N : ℝ))).mono fun n hn => ?_
      have h := hN hn (hW n) (x / r)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h.1]
      exact h.2.trans_lt (by linarith)
    have he (n : ℕ) : W n (1, x / r) / v = U n (v, x) := by
      rw [hscale, mul_comm, mul_div_cancel_right₀ _ hv.ne']
    simpa only [he, infinitePointSource] using hw.div_const v
  refine ⟨C, hC, L, F, hF, hbar, hconv, fun a ha s has x => ?_⟩
  refine quadraticAbsorption_restart_of_tendsto (fun n => (hU n).1) has
    (M := B / a) (fun n v hv z => ?_) (fun v hv => hlim v (ha.trans_le hv.1))
    (fun n => (hU n).restart (Nat.cast_nonneg n) ha has) x
  have hv₀ := ha.trans_le hv.1
  rw [abs_of_nonneg ((hU n).2.1 v hv₀ z).1]
  refine (henvelope (Nat.cast_nonneg n) (hU n) v hv₀ z).trans ?_
  unfold pointSourceGaussianBarrier
  refine (mul_le_of_le_one_right (div_nonneg hB.le hv₀.le)
    (Real.exp_le_one_iff.mpr ?_)).trans (div_le_div_of_nonneg_left hB.le ha hv.1)
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg z)) hv₀.le

end SBM

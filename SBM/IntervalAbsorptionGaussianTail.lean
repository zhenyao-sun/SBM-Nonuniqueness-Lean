import SBM.AbsorptionTestTimeRegularity
import SBM.BoundedQuadraticClassicalComparison
import SBM.CriticalWeightedEntropyTest
import SBM.IntervalAbsorptionGaussianBarrier

open Filter MeasureTheory Set
open scoped Topology ContDiff ENat

namespace SBM

/-- Compactly supported smooth initial data on the unit interval obey the
height-independent absorption barrier on every bounded forward slab. -/
theorem quadraticAbsorption_le_intervalGaussianBarrier_of_smooth
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {M T : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hb : ∀ x, |f x| ≤ M) (hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, f x = 0)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u)
    (hU : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      u p ∈ Icc 0 M ∧ u p = quadraticAbsorptionMap f u 0 p.1 p.2)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : ℝ) :
    u (t, x) ≤ intervalAbsorptionGaussianBarrier t x := by
  have hf₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf₁).2
  have hfs : HasCompactSupport f := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy ↦ ?_) isClosed_Icc)
    by_contra h
    exact hy (hsupp y h)
  obtain ⟨D, hD⟩ := hf₁.continuous.abs.bddAbove_range_of_hasCompactSupport hfs.deriv.abs
  obtain ⟨E, hE⟩ := hf₂.continuous.abs.bddAbove_range_of_hasCompactSupport hfs.deriv.deriv.abs
  have hR (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : |u (s, y)| ≤ M := by
    have h := (hU (s, y) ⟨hs, mem_univ _⟩).1
    rw [abs_of_nonneg h.1]
    exact h.2
  have hmild (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) :
      u (s, y) = quadraticAbsorptionMap f u 0 s y :=
    (hU (s, y) ⟨hs, mem_univ _⟩).2
  have hfFinite : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hC := quadraticAbsorption_spatialC2_closed hfFinite hb
    (fun y ↦ hD (mem_range_self y)) (fun y ↦ hE (mem_range_self y)) hu hM hR hmild
  have htime := (quadraticAbsorption_classical_time_closed hf.continuous hT hb hu hR hmild hC).2
  have hzero (y : ℝ) : u (0, y) = f y := by
    rw [hmild 0 ⟨le_rfl, hT⟩]
    simp [quadraticAbsorptionMap, heatFlow, heatDuhamel]
  have hεle (ε : ℝ) (hε : 0 < ε) (hεM : ε * M ≤ intervalAbsorptionBarrierAmplitude) :
      u (t, x) ≤ intervalAbsorptionGaussianBarrier (t + ε) x := by
    let b (s y : ℝ) := intervalAbsorptionGaussianBarrier (s + ε) y
    have hCb : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 p.2) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
      continuousOn_intervalAbsorptionGaussianBarrier.comp
        (show Continuous (fun p : ℝ × ℝ ↦ (p.1 + ε, p.2)) by fun_prop).continuousOn
        (fun p hp ↦ ⟨add_pos_of_nonneg_of_pos hp.1.1 hε, mem_univ _⟩)
    refine bounded_quadratic_classical_le (fun s y ↦ u (s, y)) b hT hM hC.value_continuous hCb
      (fun s hs ↦ ⟨(hC.slices s hs).differentiable (by norm_num),
        (hC.slices s hs).differentiable_deriv_two⟩) ?_ ?_ ?_ ?_ ?_ ?_ t ⟨ht.1.le, ht.2⟩ x
    · intro s hs
      have hp := add_pos_of_nonneg_of_pos hs.1 hε
      exact ⟨differentiable_intervalAbsorptionGaussianBarrier hp,
        differentiable_deriv_intervalAbsorptionGaussianBarrier hp⟩
    · intro s hs y
      refine ⟨_, htime s ⟨hs.1.le, hs.2⟩ y, ?_⟩
      unfold absorptionTestGenerator absorptionSpaceDeriv
      dsimp only
      linarith
    · intro s hs y
      have hp := add_pos_of_nonneg_of_pos hs.1.le hε
      have hD := (hasDerivAt_intervalAbsorptionGaussianBarrier_time hp y).comp s
        ((hasDerivAt_id s).add_const ε)
      refine ⟨deriv (fun r ↦ intervalAbsorptionGaussianBarrier r y) (s + ε), ?_, ?_⟩
      · simpa only [Function.comp_apply, mul_one,
          (hasDerivAt_intervalAbsorptionGaussianBarrier_time hp y).deriv] using hD.hasDerivWithinAt
      · have hsup := intervalAbsorptionGaussianBarrier_super hp y
        dsimp only [b]
        linarith
    · exact fun s hs y ↦ (le_abs_self _).trans (hR s hs y)
    · exact fun s hs y ↦ intervalAbsorptionGaussianBarrier_nonneg (add_pos_of_nonneg_of_pos hs.1 hε) y
    · intro y
      change u (0, y) ≤ intervalAbsorptionGaussianBarrier (0 + ε) y
      rw [hzero]
      rw [zero_add]
      by_cases hy : y ∈ Icc (-1 : ℝ) 1
      · rw [intervalAbsorptionGaussianBarrier_at_interval hy]
        exact ((le_abs_self _).trans (hb y)).trans ((le_div_iff₀ hε).mpr (by simpa [mul_comm] using hεM))
      · rw [hsupp y hy]
        exact intervalAbsorptionGaussianBarrier_nonneg hε y
  have hcv : ContinuousAt (fun ε ↦ intervalAbsorptionGaussianBarrier (t + ε) x) 0 := by
    have h := (hasDerivAt_intervalAbsorptionGaussianBarrier_time ht.1 x).continuousAt
    exact h.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero t)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * M ≤ intervalAbsorptionBarrierAmplitude := by
    have hc : ContinuousAt (fun ε : ℝ ↦ ε * M) 0 := (continuous_id.mul continuous_const).continuousAt
    have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, ε * M < intervalAbsorptionBarrierAmplitude :=
      hc (gt_mem_nhds (show 0 * M < intervalAbsorptionBarrierAmplitude by
      simpa using intervalAbsorptionBarrierAmplitude_pos))
    exact (hsmall.filter_mono nhdsWithin_le_nhds).mono fun ε h ↦ le_of_lt h
  have hlim : Tendsto (fun ε ↦ intervalAbsorptionGaussianBarrier (t + ε) x) (𝓝[>] 0)
      (𝓝 (intervalAbsorptionGaussianBarrier t x)) := by
    have h := hcv.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [add_zero] using h
  exact ge_of_tendsto hlim (hpos.and hbound |>.mono fun ε h ↦ hεle ε h.1 h.2)

/-- Every bounded nonnegative mild solution from the archived interval
datum obeys the same Gaussian barrier, uniformly in the datum height. -/
theorem quadraticAbsorption_indicator_le_intervalGaussianBarrier
    {L T M : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u)
    (hU : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      u p ∈ Icc 0 M ∧ u p = quadraticAbsorptionMap
        ((Icc (-1 : ℝ) 1).indicator (fun _ ↦ L)) u 0 p.1 p.2)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : ℝ) :
    u (t, x) ≤ intervalAbsorptionGaussianBarrier t x := by
  let J := Icc (-1 : ℝ) 1
  let f := J.indicator (fun _ ↦ L)
  have hfm : Measurable f := measurable_const.indicator measurableSet_Icc
  have hf₀ (y : ℝ) : f y ∈ Icc 0 L := by
    by_cases hy : y ∈ J <;> simp [f, hy, hL.le]
  obtain ⟨ρ, hρ, hρlim⟩ := exists_critical_interval_smoothTests
  let g (n : ℕ) (y : ℝ) := L * ρ n y
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := contDiff_const.mul (hρ n).1
  have hg₀ (n : ℕ) (y : ℝ) : g n y ∈ Icc 0 L := by
    have h := (hρ n).2 y
    have h₁ : J.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := by by_cases hy : y ∈ J <;> simp [Set.indicator, hy]
    refine ⟨mul_nonneg hL.le h.1, ?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h.2.trans h₁) hL.le
  have hgZ (n : ℕ) (y : ℝ) (hy : y ∉ J) : g n y = 0 := by
    have h := (hρ n).2 y
    have hle := h.2
    change ρ n y ≤ J.indicator (fun _ ↦ 1) y at hle
    rw [indicator_of_notMem hy] at hle
    have he : ρ n y = 0 := le_antisymm hle h.1
    simp [g, he]
  choose v hv hV using fun n ↦ exists_quadraticAbsorption_nonneg_finite
    (a := 0) (T := T) (hg n).continuous.measurable (hg₀ n)
  have hbar (n : ℕ) : v n (t, x) ≤ intervalAbsorptionGaussianBarrier t x :=
    quadraticAbsorption_le_intervalGaussianBarrier_of_smooth (hg n) hT hL.le
      (fun y ↦ by rw [abs_of_nonneg (hg₀ n y).1]; exact (hg₀ n y).2) (hgZ n)
      (hv n) (hV n) ht x
  have hcmp (n : ℕ) : |u (t, x) - v n (t, x)| ≤ heatFlow (fun y ↦ |f y - g n y|) t x := by
    have hd := abs_quadraticAbsorption_sub_le_heatFlow hfm (hg n).continuous.measurable hu (hv n)
      hT (R := max M L) (lt_of_lt_of_le hL (le_max_right _ _))
      (fun y ↦ by rw [abs_of_nonneg (hf₀ y).1]; exact (hf₀ y).2)
      (fun y ↦ by rw [abs_of_nonneg (hg₀ n y).1]; exact (hg₀ n y).2)
      (fun p hp ↦ ⟨(hU p hp).1.1, (hU p hp).1.2.trans (le_max_left _ _)⟩)
      (fun p hp ↦ ⟨(hV n p hp).1.1, (hV n p hp).1.2.trans (le_max_right _ _)⟩)
      (fun p hp ↦ (hU p hp).2) (fun p hp ↦ (hV n p hp).2) t ⟨ht.1.le, ht.2⟩ x
    simpa only [sub_zero] using hd
  have hae : ∀ᵐ y : ℝ, |y| ≠ 1 := by
    have ha : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff]
    have hb : ∀ᵐ y : ℝ, y ≠ -1 := by simp [ae_iff]
    filter_upwards [ha, hb] with y h₁ h₂
    intro he
    by_cases hy : 0 ≤ y
    · exact h₁ (by simpa only [abs_of_nonneg hy] using he)
    · rw [abs_of_neg (lt_of_not_ge hy)] at he
      exact h₂ (by linarith)
  have hlim : Tendsto (fun n ↦ heatFlow (fun y ↦ |f y - g n y|) t x) atTop (𝓝 0) := by
    simp only [heatFlow, if_pos ht.1]
    have hh := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atTop) (F := fun n y ↦ heatKernel t (x - y) * |f y - g n y|)
      (f := fun _ : ℝ ↦ 0) (fun y ↦ heatKernel t (x - y) * (2 * L))
    simp only [integral_zero] at hh
    apply hh
    · exact Eventually.of_forall fun n ↦
        (((continuous_heatKernel ht.1).comp (continuous_const.sub continuous_id)).measurable.mul
          ((hfm.sub (hg n).continuous.measurable).abs)).aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _))]
        apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hf₀ y).1, abs_of_nonneg (hg₀ n y).1]
        linarith only [(hf₀ y).2, (hg₀ n y).2]
    · exact (integrable_heatKernel_sub ht.1 x).mul_const _
    · filter_upwards [hae] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [hρlim y hy] with n hn
      have he : g n y = f y := by
        change L * ρ n y = J.indicator (fun _ ↦ L) y
        rw [hn]
        change L * J.indicator (fun _ ↦ 1) y = J.indicator (fun _ ↦ L) y
        by_cases hh : y ∈ J <;> simp [Set.indicator, hh]
      simp [he]
  have hh : ∀ n, u (t, x) - intervalAbsorptionGaussianBarrier t x ≤
      heatFlow (fun y ↦ |f y - g n y|) t x := fun n ↦ by
    linarith [hbar n, (le_abs_self _).trans (hcmp n)]
  exact sub_nonpos.mp (ge_of_tendsto' hlim hh)

/-- The archive's interval-potential bound with explicit uniform constant
and the exact terminal exponent `3/16`. -/
theorem quadraticAbsorption_indicator_gaussian_tail
    {L T M : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u)
    (hU : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      u p ∈ Icc 0 M ∧ u p = quadraticAbsorptionMap
        ((Icc (-1 : ℝ) 1).indicator (fun _ ↦ L)) u 0 p.1 p.2)
    {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) (htT : t ≤ T) (x : ℝ) :
    u (t, x) ≤ (2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) *
      Real.exp (-(3 / 16 : ℝ) * x ^ 2) := by
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1
  exact (quadraticAbsorption_indicator_le_intervalGaussianBarrier hL hT hu hU ⟨ht₀, htT⟩ x).trans
    (intervalAbsorptionGaussianBarrier_terminal ht x)

end SBM

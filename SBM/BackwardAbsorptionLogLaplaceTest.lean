import SBM.AbsorptionTestTimeRegularity

open MeasureTheory Set

namespace SBM

/-- Reflect a forward absorption flow about its terminal test time. -/
def backwardAbsorptionTest (T : ℝ) (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => u (T - p.1, p.2)

/-- Deterministic regularity and restart identities for the backward
log-Laplace test on the entire closed test interval. -/
structure BackwardAbsorptionLogLaplaceTest (f : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (T M : ℝ) : Prop where
  terminal : ∀ x, G (T, x) = f x
  nonneg_bounded : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ), G p ∈ Icc 0 M
  spatial : AbsorptionTestSpatialC2 G 0 T
  time : ∀ r ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => G (s, x))
    (G (r, x) ^ 2 / 2 - absorptionSpaceDeriv (absorptionSpaceDeriv G) (r, x) / 2) (Icc 0 T) r
  restart : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T, r ≤ s → ∀ x,
    G (r, x) = heatFlow (fun y => G (s, y)) (s - r) x -
      (1 / 2 : ℝ) * ∫ v in r..s, heatFlow (fun y => G (v, y) ^ 2) (v - r) x
  time_bound : ∃ L ≥ (0 : ℝ), ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T, r ≤ s → ∀ x,
    |G (s, x) - G (r, x)| ≤ L * (s - r)

private theorem absorptionTest_time_bound {u : ℝ × ℝ → ℝ} {T M : ℝ}
    (hM : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ), |u p| ≤ M)
    (hC : AbsorptionTestSpatialC2 u 0 T)
    (hEq : ∀ s ∈ Icc 0 T, ∀ x,
      u (s, x) = u (0, x) + ∫ r in 0..s, absorptionTestGenerator u (r, x)) :
    ∃ L ≥ (0 : ℝ), ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T, r ≤ s → ∀ x,
      |u (s, x) - u (r, x)| ≤ L * (s - r) := by
  obtain ⟨E, hE, hEB⟩ := hC.second_bound
  let L := (E + M ^ 2) / 2
  refine ⟨L, by dsimp [L]; positivity, fun r hr s hs hrs x => ?_⟩
  let A (v : ℝ) := absorptionTestGenerator u (v, x)
  have hc : ContinuousOn A (Icc 0 T) := hC.continuous_generator.comp
    (show Continuous (fun v : ℝ => (v, x)) by fun_prop).continuousOn
    (fun _ hv => ⟨hv, mem_univ _⟩)
  have hi {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ T) (hpq : p ≤ q) :
      IntervalIntegrable A volume p q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    exact hc.mono fun v hv => ⟨hp.trans hv.1, hv.2.trans hq⟩
  have he : u (s, x) - u (r, x) = ∫ v in r..s, A v := by
    rw [hEq s hs x, hEq r hr x]
    change u (0, x) + (∫ v in 0..s, A v) - (u (0, x) + ∫ v in 0..r, A v) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hr.2 hr.1) (hi hr.1 hs.2 hrs)]
    ring
  have hbound : ∀ v ∈ uIoc r s, ‖A v‖ ≤ L := by
    intro v hv
    rw [uIoc_of_le hrs] at hv
    have hmm := hM (v, x) ⟨⟨hr.1.trans hv.1.le, hv.2.trans hs.2⟩, mem_univ _⟩
    have hEE := hEB (v, x) ⟨⟨hr.1.trans hv.1.le, hv.2.trans hs.2⟩, mem_univ _⟩
    change ‖absorptionTestGenerator u (v, x)‖ ≤ L
    rw [Real.norm_eq_abs, absorptionTestGenerator, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_sub _ _).trans (add_le_add hEE ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hmm 2
  rw [he]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrs)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- A forward bounded absorption solution gives a deterministic backward
test with the exact positive quadratic drift, including the terminal
endpoint and estimates uniform in space. -/
theorem backwardAbsorptionTest_spec
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T M D E : ℝ} (hT : 0 ≤ T)
    (hM : ∀ x, f x ∈ Icc 0 M) (hD : ∀ x, |deriv f x| ≤ D)
    (hE : ∀ x, |deriv (deriv f) x| ≤ E)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u)
    (huM : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ), u p ∈ Icc 0 M)
    (hmild : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u 0 p.1 p.2) :
    BackwardAbsorptionLogLaplaceTest f (backwardAbsorptionTest T u) T M := by
  let S := Icc (0 : ℝ) T ×ˢ (univ : Set ℝ)
  let G := backwardAbsorptionTest T u
  let rev (p : ℝ × ℝ) := (T - p.1, p.2)
  have hr (r : ℝ) (h : r ∈ Icc 0 T) : T - r ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have hrev : MapsTo rev S S := fun p hp => ⟨hr p.1 hp.1, hp.2⟩
  have hcrev : Continuous rev := by unfold rev; fun_prop
  have hM₀ : 0 ≤ M := (hM 0).1.trans (hM 0).2
  have hfM (x : ℝ) : |f x| ≤ M := (abs_of_nonneg (hM x).1).trans_le (hM x).2
  have huB (p : ℝ × ℝ) (hp : p ∈ S) : |u p| ≤ M :=
    (abs_of_nonneg (huM p hp).1).trans_le (huM p hp).2
  have hC := quadraticAbsorption_spatialC2_closed hf hfM hD hE hu hM₀
    (fun r hr x => huB (r, x) ⟨hr, mem_univ _⟩)
    (fun r hr x => hmild (r, x) ⟨hr, mem_univ _⟩)
  obtain ⟨hEq, htime⟩ := quadraticAbsorption_classical_time_closed hf.continuous hT hfM hu
    (fun r hr x => huB (r, x) ⟨hr, mem_univ _⟩)
    (fun r hr x => hmild (r, x) ⟨hr, mem_univ _⟩) hC
  obtain ⟨L, hL, htimeB⟩ := absorptionTest_time_bound huB hC hEq
  have hCG : AbsorptionTestSpatialC2 G 0 T := by
    refine ⟨hC.value_continuous.comp hcrev.continuousOn hrev,
      hC.first_continuous.comp hcrev.continuousOn hrev,
      hC.second_continuous.comp hcrev.continuousOn hrev,
      fun r h => hC.slices _ (hr r h), ?_, ?_⟩
    · obtain ⟨B, hB, h⟩ := hC.first_bound
      exact ⟨B, hB, fun p hp => h (rev p) (hrev hp)⟩
    · obtain ⟨B, hB, h⟩ := hC.second_bound
      exact ⟨B, hB, fun p hp => h (rev p) (hrev hp)⟩
  refine ⟨?_, fun p hp => huM (rev p) (hrev hp), hCG, ?_, ?_, ?_⟩
  · intro x
    have h := hmild (0, x) ⟨⟨le_rfl, hT⟩, mem_univ _⟩
    simpa [backwardAbsorptionTest, quadraticAbsorptionMap, heatDuhamel, heatFlow] using h
  · intro r hr' x
    have hd := (htime (T - r) (hr r hr') x).comp r
      ((hasDerivAt_const r T).sub (hasDerivAt_id r)).hasDerivWithinAt
      (fun s hs => hr s hs)
    convert hd using 1
    simp only [absorptionTestGenerator, absorptionSpaceDeriv, backwardAbsorptionTest]
    ring
  · intro r hr' s hs hrs x
    have hsr : T - s ≤ T - r := sub_le_sub_left hrs T
    have he := quadraticAbsorption_restart hf.continuous.measurable hu (hr s hs).1 hsr hfM
      (fun v hv y => huB (v, y) ⟨⟨hv.1.le, hv.2.le.trans (hr r hr').2⟩, mem_univ _⟩)
      (fun y => hmild (T - s, y) ⟨hr s hs, mem_univ _⟩)
      (fun y => hmild (T - r, y) ⟨hr r hr', mem_univ _⟩) x
    rw [quadraticAbsorptionMap, show T - r - (T - s) = s - r by ring,
      heatDuhamel_eq_intervalIntegral _ hsr] at he
    let k (v : ℝ) := heatFlow (fun y => u (v, y) ^ 2) (T - r - v) x
    have hcut : (∫ v in r..s, heatFlow (fun y => G (v, y) ^ 2) (v - r) x) =
        ∫ v in (T - s)..(T - r), k v := by
      rw [← intervalIntegral.integral_comp_sub_left k T]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp [k, G, backwardAbsorptionTest]
      rw [show T - r - (T - v) = v - r by ring]
    change G (r, x) = _
    rw [hcut]
    exact he
  · refine ⟨L, hL, fun r hr' s hs hrs x => ?_⟩
    have h := htimeB (T - s) (hr s hs) (T - r) (hr r hr') (sub_le_sub_left hrs T) x
    rw [show T - r - (T - s) = s - r by ring] at h
    simpa only [G, backwardAbsorptionTest, abs_sub_comm] using h

/-- Existence of the closed-slab backward log-Laplace test for bounded
nonnegative data with bounded first and second derivatives. -/
theorem exists_backwardAbsorptionLogLaplaceTest {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {T M D E : ℝ} (hT : 0 ≤ T) (hM : ∀ x, f x ∈ Icc 0 M)
    (hD : ∀ x, |deriv f x| ≤ D) (hE : ∀ x, |deriv (deriv f) x| ≤ E) :
    ∃ u : ℝ × ℝ → ℝ, Measurable u ∧
      (∀ p ∈ Ici 0 ×ˢ (univ : Set ℝ), u p ∈ Icc 0 M ∧ u p = quadraticAbsorptionMap f u 0 p.1 p.2) ∧
      BackwardAbsorptionLogLaplaceTest f (backwardAbsorptionTest T u) T M := by
  obtain ⟨u, hu, h⟩ := exists_quadraticAbsorption_nonneg_global hf.continuous.measurable (a := 0) hM
  exact ⟨u, hu, h, backwardAbsorptionTest_spec hf hT hM hD hE hu
    (fun p hp => (h p ⟨hp.1.1, hp.2⟩).1) (fun p hp => (h p ⟨hp.1.1, hp.2⟩).2)⟩

end SBM

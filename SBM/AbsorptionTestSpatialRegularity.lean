import SBM.AbsorptionClosedHeatRegularity

open MeasureTheory Set

namespace SBM

/-- The spatial derivative of the time section of a space-time field. -/
noncomputable def absorptionSpaceDeriv (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => u (p.1, x)) p.2

theorem continuousOn_closed_heat_slice {f : ℝ → ℝ} (hf : Continuous f)
    {a T M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ => heatFlow f (p.1 - a) p.2) (Icc a T ×ˢ (univ : Set ℝ)) :=
  (continuousOn_heatFlow_closed hf hM).comp
    (show Continuous (fun p : ℝ × ℝ => (p.1 - a, p.2)) by fun_prop).continuousOn
    (fun _ hp => ⟨sub_nonneg.mpr hp.1.1, mem_univ _⟩)

theorem closed_mild_firstDerivative
    {f f₁ : ℝ → ℝ} (hf : Continuous f) (hf₁ : Continuous f₁)
    (hdf : ∀ x, HasDerivAt f (f₁ x) x) {M D N a T : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hD : ∀ x, |f₁ x| ≤ D)
    {g w : ℝ × ℝ → ℝ} (hg : Measurable g) (hN₀ : 0 ≤ N)
    (hN : ∀ r ∈ Icc a T, ∀ y, |g (r, y)| ≤ N)
    (hw : ∀ r ∈ Icc a T, ∀ y, w (r, y) = heatFlow f (r - a) y + heatDuhamel g a r y) :
    ContinuousOn w (Icc a T ×ˢ (univ : Set ℝ)) ∧
      ContinuousOn (absorptionSpaceDeriv w) (Icc a T ×ˢ (univ : Set ℝ)) ∧
      ∀ r ∈ Icc a T, ∀ y, HasDerivAt (fun x => w (r, x))
          (absorptionSpaceDeriv w (r, y)) y ∧
        absorptionSpaceDeriv w (r, y) =
          heatFlow f₁ (r - a) y + heatDuhamelSpatialDerivative g a r y ∧
        |absorptionSpaceDeriv w (r, y)| ≤ D + 2 * N * Real.sqrt 2 * Real.sqrt (T - a) := by
  have hc := (continuousOn_closed_heat_slice hf hM).add (continuousOn_heatDuhamel_closed hg hN₀ hN)
  have hc₁ := (continuousOn_closed_heat_slice hf₁ hD).add
    (continuousOn_heatDuhamelSpatialDerivative_closed hg hN₀ hN)
  have hd (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) :
      HasDerivAt (fun x => w (r, x)) (heatFlow f₁ (r - a) y + heatDuhamelSpatialDerivative g a r y) y := by
    simp_rw [hw r hr]
    exact (hasDerivAt_heatFlow_move_to_data hf hf₁.measurable hdf hM hD (r - a) y).add
      (hasDerivAt_heatDuhamel hg hr.1
        (fun s hs => hN s ⟨hs.1.le, hs.2.le.trans hr.2⟩) y)
  have hval (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) :
      absorptionSpaceDeriv w (r, y) =
        heatFlow f₁ (r - a) y + heatDuhamelSpatialDerivative g a r y := (hd r hr y).deriv
  refine ⟨hc.congr (fun p hp => hw p.1 hp.1 p.2),
    hc₁.congr (fun p hp => hval p.1 hp.1 p.2), fun r hr y => ?_⟩
  refine ⟨(hval r hr y).symm ▸ hd r hr y, hval r hr y, ?_⟩
  rw [hval r hr y]
  refine (abs_add_le _ _).trans (add_le_add (abs_heatFlow_le hf₁.measurable hD _ _) ?_)
  exact (abs_heatDuhamelSpatialDerivative_le hg hr.1
    (fun s hs => hN s ⟨hs.1.le, hs.2.le.trans hr.2⟩) y).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hr.2 _)) (by positivity))

/-- Spatial regularity of a bounded absorption test on the complete
time slab, including its initial values and both spatial derivatives. -/
structure AbsorptionTestSpatialC2 (u : ℝ × ℝ → ℝ) (a T : ℝ) : Prop where
  value_continuous : ContinuousOn u (Icc a T ×ˢ (univ : Set ℝ))
  first_continuous : ContinuousOn (absorptionSpaceDeriv u) (Icc a T ×ˢ (univ : Set ℝ))
  second_continuous :
    ContinuousOn (absorptionSpaceDeriv (absorptionSpaceDeriv u)) (Icc a T ×ˢ (univ : Set ℝ))
  slices : ∀ s ∈ Icc a T, ContDiff ℝ 2 (fun x => u (s, x))
  first_bound : ∃ D ≥ (0 : ℝ), ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), |absorptionSpaceDeriv u p| ≤ D
  second_bound : ∃ E ≥ (0 : ℝ), ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ),
    |absorptionSpaceDeriv (absorptionSpaceDeriv u) p| ≤ E

/-- Bounded twice continuously differentiable data with bounded spatial
derivatives give a bounded mild absorption test with continuous first
and second spatial derivatives up to the initial slice. -/
theorem quadraticAbsorption_spatialC2_closed {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M D E R a T : ℝ} (hM : ∀ x, |f x| ≤ M) (hD : ∀ x, |deriv f x| ≤ D)
    (hE : ∀ x, |deriv (deriv f) x| ≤ E)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) (hR₀ : 0 ≤ R)
    (hR : ∀ s ∈ Icc a T, ∀ x, |u (s, x)| ≤ R)
    (hmild : ∀ s ∈ Icc a T, ∀ x, u (s, x) = quadraticAbsorptionMap f u a s x) :
    AbsorptionTestSpatialC2 u a T := by
  classical
  let S := Icc a T ×ˢ (univ : Set ℝ)
  let g (p : ℝ × ℝ) := -(1 / 2 : ℝ) * u p ^ 2
  have hg : Measurable g := (hu.pow_const 2).const_mul _
  let N := R ^ 2 / 2
  have hN₀ : 0 ≤ N := by dsimp [N]; positivity
  have hN (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) : |g (r, y)| ≤ N := by
    rw [show |g (r, y)| = |u (r, y)| ^ 2 / 2 by
      simp [g, abs_mul, abs_pow]
      ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hR r hr y) 2) (by norm_num)
  have hw (s : ℝ) (hs : s ∈ Icc a T) (x : ℝ) :
      u (s, x) = heatFlow f (s - a) x + heatDuhamel g a s x := by
    rw [hmild s hs x, quadraticAbsorptionMap, show heatDuhamel g a s x =
      -(1 / 2 : ℝ) * heatDuhamel (fun p => u p ^ 2) a s x from heatDuhamel_const_mul _ _ _ _ _]
    ring
  have hf₁ : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf₂ : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp hf₁).2
  obtain ⟨hc, hc₁, h₁⟩ := closed_mild_firstDerivative hf.continuous hf₁.continuous
    (fun x => (hf.differentiable (by norm_num) x).hasDerivAt) hM hD hg hN₀ hN hw
  let D₁ := D + 2 * N * Real.sqrt 2 * Real.sqrt (T - a)
  have hD₀ : 0 ≤ D := (abs_nonneg (deriv f 0)).trans (hD 0)
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  let g₁ := S.piecewise (fun p => -(u p * absorptionSpaceDeriv u p)) (fun _ => 0)
  have hg₁ : Measurable g₁ :=
    (hc.mul hc₁).neg.measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Icc.prod MeasurableSet.univ)
  have he (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) :
      g₁ (r, y) = -(u (r, y) * absorptionSpaceDeriv u (r, y)) :=
    piecewise_eq_of_mem S (fun p => -(u p * absorptionSpaceDeriv u p)) _ ⟨hr, mem_univ _⟩
  let N₁ := R * D₁
  have hN₁₀ : 0 ≤ N₁ := by dsimp [N₁]; positivity
  have hN₁ (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) : |g₁ (r, y)| ≤ N₁ := by
    rw [he r hr y, abs_neg, abs_mul]
    exact mul_le_mul (hR r hr y) (h₁ r hr y).2.2 (abs_nonneg _) hR₀
  have hdg (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) :
      HasDerivAt (fun x => g (r, x)) (g₁ (r, y)) y := by
    rw [he r hr y]
    convert ((h₁ r hr y).1.pow 2).const_mul (-(1 / 2 : ℝ)) using 1
    ring
  have hw₁ (s : ℝ) (hs : s ∈ Icc a T) (x : ℝ) :
      absorptionSpaceDeriv u (s, x) = heatFlow (deriv f) (s - a) x + heatDuhamel g₁ a s x := by
    rw [(h₁ s hs x).2.1, heatDuhamelSpatialDerivative_eq_of_data hg hg₁
      (fun r hr => hN r ⟨hr.1.le, hr.2.le.trans hs.2⟩)
      (fun r hr => hN₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩)
      (fun r hr => hdg r ⟨hr.1.le, hr.2.le.trans hs.2⟩)]
  obtain ⟨_, hc₂, h₂⟩ := closed_mild_firstDerivative hf₁.continuous hf₂
    (fun x => (hf₁.differentiable (by norm_num) x).hasDerivAt) hD hE hg₁ hN₁₀ hN₁ hw₁
  refine ⟨hc, hc₁, hc₂, ?_, ⟨D₁, hD₁, fun p hp => (h₁ p.1 hp.1 p.2).2.2⟩, ?_⟩
  · intro s hs
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (h₁ s hs x).1.differentiableAt, by norm_num, ?_⟩
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (h₂ s hs x).1.differentiableAt, ?_⟩
    exact hc₂.comp_continuous
      (show Continuous (fun x : ℝ => (s, x)) by fun_prop) (fun _ => ⟨hs, mem_univ _⟩)
  · have hE₀ : 0 ≤ E := (abs_nonneg (deriv (deriv f) 0)).trans (hE 0)
    exact ⟨E + 2 * N₁ * Real.sqrt 2 * Real.sqrt (T - a), by positivity,
      fun p hp => (h₂ p.1 hp.1 p.2).2.2⟩

end SBM

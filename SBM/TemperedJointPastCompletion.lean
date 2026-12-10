import SBM.TemperedJointRawPast

open Filter Set Topology MeasureTheory

namespace SBM

private theorem exists_stronglyMeasurable_version {Ω : Type*} (m : MeasurableSpace Ω)
    (l : Filter Ω) [CountableInterFilter l] {g : Ω → ℝ}
    (hg : StronglyMeasurable[eventuallyMeasurableSpace m l] g) :
    ∃ f : Ω → ℝ, StronglyMeasurable[m] f ∧ g =ᶠ[l] f := by
  letI : MeasurableSpace Ω := eventuallyMeasurableSpace m l
  induction g, hg using StronglyMeasurable.induction' with
  | const a =>
      exact ⟨fun _ ↦ a, stronglyMeasurable_const, EventuallyEq.refl _ _⟩
  | @pcw f g S hf hg hS ihf ihg =>
      classical
      obtain ⟨U, hU, hSU⟩ := hS
      obtain ⟨f', hf', hff'⟩ := ihf
      obtain ⟨g', hg', hgg'⟩ := ihg
      refine ⟨U.piecewise f' g', hf'.piecewise hU hg', ?_⟩
      filter_upwards [hSU, hff', hgg'] with x hset hfx hgx
      have hm : x ∈ S ↔ x ∈ U := Iff.of_eq hset
      by_cases hx : x ∈ S
      · rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ (hm.mp hx), hfx]
      · rw [piecewise_eq_of_notMem _ _ _ hx, piecewise_eq_of_notMem _ _ _ (fun h ↦ hx (hm.mpr h)), hgx]
  | @lim f g hf hg ih hlim =>
      choose f' hf' hff' using ih
      have hmeas : StronglyMeasurable[m] (fun x ↦ limUnder atTop (fun n ↦ f' n x)) := by
        letI : MeasurableSpace Ω := m
        exact StronglyMeasurable.limUnder hf'
      refine ⟨fun x ↦ limUnder atTop (fun n ↦ f' n x), hmeas, ?_⟩
      filter_upwards [eventually_countable_forall.mpr hff'] with x hx
      have hlim' : Tendsto (fun n ↦ f' n x) atTop (𝓝 (g x)) :=
        (hlim x).congr fun n ↦ hx n
      exact (Tendsto.limUnder_eq hlim').symm

section Augmentation

variable [m : MeasurableSpace TemperedJointLawSpace]

/-- Completion by all ambient null events, represented by raw events
modulo the ambient almost-everywhere filter. -/
def jointCompletedPast (μ : Measure TemperedJointLawSpace) (s : ℝ) :
    MeasurableSpace TemperedJointLawSpace :=
  eventuallyMeasurableSpace (jointRawPast s) (ae μ)

theorem monotone_jointCompletedPast (μ : Measure TemperedJointLawSpace) :
    Monotone (jointCompletedPast μ) := by
  intro s t hst A hA
  obtain ⟨B, hB, hAB⟩ := hA
  exact ⟨B, monotone_jointRawPast hst B hB, hAB⟩

/-- All ambient null events belong to the completed past at every time. -/
theorem jointCompletedPast_of_null {μ : Measure TemperedJointLawSpace} (s : ℝ)
    {A : Set TemperedJointLawSpace} (hA : μ A = 0) :
    MeasurableSet[jointCompletedPast μ s] A :=
  ⟨∅, @MeasurableSet.empty TemperedJointLawSpace (jointRawPast s), ae_eq_empty.mpr hA⟩

/-- Every completed event has a raw representative modulo a null event. -/
theorem jointCompletedPast_event_approx {μ : Measure TemperedJointLawSpace} {s : ℝ}
    {A : Set TemperedJointLawSpace} (hA : MeasurableSet[jointCompletedPast μ s] A) :
    ∃ B : Set TemperedJointLawSpace, MeasurableSet[jointRawPast s] B ∧ A =ᵐ[μ] B :=
  hA

/-- Every real completed-past test has a raw measurable version. -/
theorem jointCompletedPast_test_version {μ : Measure TemperedJointLawSpace} {s : ℝ}
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointCompletedPast μ s] g) :
    ∃ f : TemperedJointLawSpace → ℝ, Measurable[jointRawPast s] f ∧ g =ᵐ[μ] f := by
  obtain ⟨f, hf, hgf⟩ := exists_stronglyMeasurable_version (jointRawPast s) (ae μ)
    hg.stronglyMeasurable
  exact ⟨f, hf.measurable, hgf⟩

/-- The right-continuous past is the intersection of the completed pasts
at all strictly later deterministic horizons. -/
def jointRightPast (μ : Measure TemperedJointLawSpace) (s : ℝ) :
    MeasurableSpace TemperedJointLawSpace :=
  ⨅ t : Ioi s, jointCompletedPast μ t

/-- A countable family of later horizons cofinal from above computes the
same right-continuous past. -/
theorem jointRightPast_eq_iInf_of_cofinal (μ : Measure TemperedJointLawSpace)
    {s : ℝ} {r : ℕ → ℝ} (hr : ∀ n, s < r n)
    (hcofinal : ∀ t > s, ∃ n, r n ≤ t) :
    jointRightPast μ s = ⨅ n, jointCompletedPast μ (r n) := by
  unfold jointRightPast
  refine le_antisymm (le_iInf fun n ↦ ?_) (le_iInf fun t ↦ ?_)
  · exact iInf_le (fun v : Ioi s ↦ jointCompletedPast μ v) ⟨r n, hr n⟩
  · obtain ⟨n, hn⟩ := hcofinal t t.property
    exact (iInf_le (fun k ↦ jointCompletedPast μ (r k)) n).trans
      (monotone_jointCompletedPast μ hn)

/-- Taking the intersection over later times again yields the same past. -/
theorem jointRightPast_rightContinuous (μ : Measure TemperedJointLawSpace) (s : ℝ) :
    jointRightPast μ s = ⨅ t : Ioi s, jointRightPast μ t := by
  unfold jointRightPast
  apply le_antisymm
  · refine le_iInf fun t ↦ le_iInf fun v ↦ ?_
    exact iInf_le (fun w : Ioi s ↦ jointCompletedPast μ w) ⟨v, mem_Ioi.mpr ((mem_Ioi.mp t.property).trans (mem_Ioi.mp v.property))⟩
  · refine le_iInf fun v ↦ ?_
    obtain ⟨t, hst, htv⟩ := exists_between (mem_Ioi.mp v.property)
    exact (iInf_le (fun w : Ioi s ↦ ⨅ y : Ioi (w : ℝ), jointCompletedPast μ y)
      ⟨t, mem_Ioi.mpr hst⟩).trans (iInf_le (fun y : Ioi t ↦ jointCompletedPast μ y) ⟨v, mem_Ioi.mpr htv⟩)

theorem jointRightPast_of_null {μ : Measure TemperedJointLawSpace} (s : ℝ)
    {A : Set TemperedJointLawSpace} (hA : μ A = 0) :
    MeasurableSet[jointRightPast μ s] A :=
  MeasurableSpace.measurableSet_iInf.mpr fun t ↦ jointCompletedPast_of_null t hA

/-- A right-past event has a raw representative at each strictly later time. -/
theorem jointRightPast_event_approx {μ : Measure TemperedJointLawSpace} {s t : ℝ}
    (hst : s < t) {A : Set TemperedJointLawSpace} (hA : MeasurableSet[jointRightPast μ s] A) :
    ∃ B : Set TemperedJointLawSpace, MeasurableSet[jointRawPast t] B ∧ A =ᵐ[μ] B :=
  jointCompletedPast_event_approx (iInf_le (fun r : Ioi s ↦ jointCompletedPast μ r)
    (⟨t, hst⟩ : Ioi s) A hA)

/-- Cylinder annihilation extends through completion, with the same
essential bound on the test. -/
theorem integral_mul_eq_zero_of_jointCompletedPast_cylinders
    [OpensMeasurableSpace TemperedJointLawSpace] {μ : Measure TemperedJointLawSpace}
    {D : TemperedJointLawSpace → ℝ} (hD : Integrable D μ) (s : ℝ)
    (h : ∀ (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ u, G (J.restrict (jointPastObservations s u)) * D u ∂μ = 0)
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointCompletedPast μ s] g)
    {C : ℝ} (hC : ∀ᵐ u ∂μ, ‖g u‖ ≤ C) : ∫ u, g u * D u ∂μ = 0 := by
  obtain ⟨f, hf, hgf⟩ := jointCompletedPast_test_version hg
  have hCf : ∀ᵐ u ∂μ, ‖f u‖ ≤ C := by
    filter_upwards [hC, hgf] with u hu hfu
    rwa [← hfu]
  calc
    _ = ∫ u, f u * D u ∂μ := integral_congr_ae (hgf.mul (EventuallyEq.refl _ _))
    _ = 0 := integral_mul_eq_zero_of_jointRawPast_cylinders hD s h hf hCf

/-- Cylinder identities at later horizons pass to bounded tests in the
right-continuous past when the signed weights converge in `L¹`. -/
theorem integral_mul_eq_zero_of_jointRightPast_cylinders
    [OpensMeasurableSpace TemperedJointLawSpace] {μ : Measure TemperedJointLawSpace}
    {s : ℝ} {r : ℕ → ℝ} (hr : ∀ n, s < r n)
    {D : TemperedJointLawSpace → ℝ} {Dn : ℕ → TemperedJointLawSpace → ℝ}
    (hD : Integrable D μ) (hDn : ∀ n, Integrable (Dn n) μ)
    (hlim : Tendsto (fun n ↦ ∫ u, ‖Dn n u - D u‖ ∂μ) atTop (𝓝 0))
    (h : ∀ (n : ℕ) (J : Finset (JointPastIndex (r n))) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ u, G (J.restrict (jointPastObservations (r n) u)) * Dn n u ∂μ = 0)
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointRightPast μ s] g)
    {C : ℝ} (hC : ∀ᵐ u ∂μ, ‖g u‖ ≤ C) : ∫ u, g u * D u ∂μ = 0 := by
  have hgn (n : ℕ) : Measurable[jointCompletedPast μ (r n)] g :=
    hg.le (iInf_le (fun t : Ioi s ↦ jointCompletedPast μ t) ⟨r n, hr n⟩)
  obtain ⟨f, hf, hgf⟩ := jointCompletedPast_test_version (hgn 0)
  have hgm : AEStronglyMeasurable g μ :=
    (hf.le (jointRawPast_le_ambient (r 0))).aestronglyMeasurable.congr hgf.symm
  have hzero (n : ℕ) : ∫ u, g u * Dn n u ∂μ = 0 :=
    integral_mul_eq_zero_of_jointCompletedPast_cylinders (hDn n) (r n) (h n) (hgn n) hC
  have hest (n : ℕ) : ‖∫ u, g u * D u ∂μ‖ ≤ C * ∫ u, ‖Dn n u - D u‖ ∂μ := by
    have hsub : (∫ u, g u * D u ∂μ) =
        ∫ u, g u * D u - g u * Dn n u ∂μ := by
      rw [integral_sub (hD.bdd_mul' hgm hC) ((hDn n).bdd_mul' hgm hC), hzero n, sub_zero]
    rw [hsub, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hDn n).sub hD).norm.const_mul C) ?_
    filter_upwards [hC] with u hu
    rw [← mul_sub, norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have ht : Tendsto (fun n ↦ C * ∫ u, ‖Dn n u - D u‖ ∂μ) atTop (𝓝 0) := by
    simpa using hlim.const_mul C
  have hn : ‖∫ u, g u * D u ∂μ‖ ≤ 0 := ge_of_tendsto' ht hest
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

end Augmentation

end SBM

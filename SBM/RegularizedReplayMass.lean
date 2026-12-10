import SBM.RegularizedReplayState
import SBM.RegularizedSpatialMass
import SBM.RegularizedInitialData

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- A predictable observation at a nonnegative time is jointly measurable
in the past and the spatial coordinate. -/
theorem StochasticBasis.measurable_predictable_section {u : Field Ω}
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (t : ℝ) :
    Measurable[(F.filtration t).prod (borel ℝ)] (fun p : Ω × ℝ => u p.1 t p.2) := by
  have hmono (r : ℝ) (hr : r ≤ t) := F.filtration.mono hr
  let i (p : Ω × ℝ) : Ω × SpaceTime := (p.1, t, p.2)
  have hi : Measurable[(F.filtration t).prod (borel ℝ), F.predictable] i := by
    letI : MeasurableSpace Ω := F.filtration t
    refine measurable_generateFrom ?_
    intro E hE
    rcases hE with ⟨r, A, hA, rfl⟩ | ⟨A, B, hA, hB, rfl⟩
    · by_cases h : t ∈ Ioc r.start r.stop
      · have hpre : i ⁻¹' (A ×ˢ r.region) = A ×ˢ r.spatial := by
          ext p
          simp [i, Rectangle.region, h]
        rw [hpre]
        exact (hmono _ h.1.le _ hA).prod r.measurable_spatial
      · have hpre : i ⁻¹' (A ×ˢ r.region) = ∅ := by
          ext p
          simp [i, Rectangle.region, h]
        rw [hpre]
        exact MeasurableSet.empty
    · by_cases h : t = 0
      · subst t
        have hpre : i ⁻¹' (A ×ˢ ({0} ×ˢ B)) = A ×ˢ B := by
          ext p
          simp [i]
        rw [hpre]
        exact hA.prod hB
      · have hpre : i ⁻¹' (A ×ˢ ({0} ×ˢ B)) = ∅ := by
          ext p
          simp [i, h]
        rw [hpre]
        exact MeasurableSet.empty
  exact hu.comp hi

variable {W : WhiteNoise F} {η : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
variable {B : ℝ} (hB : ∀ x, |f x| ≤ B)
variable (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hB))

include U in
private theorem RegularizedReplayState.unforced_mild
    (hU : U.control = fun _ _ _ => 0) (t : ℝ) (ht : 0 < t) (x : ℝ) :
    ∃ g : PredictableL2 F, g.val = regularizedConvolutionIntegrand η U.field t x ∧
      ∀ᵐ ω ∂P, U.field ω t x = heatFlow f t x + W.walshIntegral.integral g ω := by
  obtain ⟨g, hg, he⟩ := U.mild t ht x
  refine ⟨g, hg, he.mono fun ω hω => ?_⟩
  rw [hU] at hω
  simpa [BoundedPredictableField.freeHeat, ht.le, driftConvolution, regularizedDriftSource] using hω

/-- At a deterministic positive time the unforced prelimit field has
exact pointwise expected value given by the initial heat flow. -/
theorem RegularizedReplayState.integral_unforced_field
    (hU : U.control = fun _ _ _ => 0) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ ω, U.field ω t x ∂P) = heatFlow f t x := by
  obtain ⟨g, _, he⟩ := U.unforced_mild hf hB hU t ht x
  rw [integral_congr_ae he, integral_add (integrable_const _)
    ((Lp.memLp _).integrable (by norm_num)), W.integral_walshIntegral_eq_zero,
    integral_const, measureReal_univ_eq_one, one_smul, add_zero]

/-- Nonnegative unforced prelimit fields started from bounded integrable
data have integrable total mass at every deterministic positive time. -/
theorem RegularizedReplayState.integrable_unforced_spatial_field
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f)
    {t : ℝ} (ht : 0 < t) (hpos : ∀ ω x, 0 ≤ U.field ω t x) :
    Integrable (fun p : Ω × ℝ => U.field p.1 t p.2) (P.prod volume) := by
  let v (p : Ω × ℝ) := U.field p.1 t p.2
  have hv : Measurable v := (U.field_predictable.mono F.predictable_le le_rfl).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  refine integrable_spatialField_of_nonneg_mean hv (fun p => hpos p.1 p.2) (fun x => ?_)
    (integrable_heatFlow_L1 hfi t) (U.integral_unforced_field hf hB hU ht)
  obtain ⟨g, _, he⟩ := U.unforced_mild hf hB hU t ht x
  have hi : Integrable (W.walshIntegral.integral g : Ω → ℝ) P :=
    (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
  have he' : (fun ω => U.field ω t x) =ᵐ[P]
      (fun _ => heatFlow f t x) + (W.walshIntegral.integral g : Ω → ℝ) := he
  exact ((integrable_const _).add hi).congr he'.symm

/-- Conditional tested heat transport for the nonnegative unforced prelimit
field on its original stochastic basis. -/
theorem RegularizedReplayState.condExp_unforced_spatial_test
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f) (hη : 0 ≤ η)
    {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hpos : ∀ ω r x, 0 ≤ U.field ω r x)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    P[(fun ω => ∫ x, φ x * U.field ω t x) | F.filtration s] =ᵐ[P]
      fun ω => ∫ x, heatFlow φ (t - s) x * U.field ω s x := by
  obtain ⟨M, hM, hm⟩ := U.moments t
  apply condExp_spatialTest_of_heat F.filtration s
    (U.integrable_unforced_spatial_field hf hB hU hfi (hs.trans hst) (fun ω x => hpos ω t x))
    (U.integrable_unforced_spatial_field hf hB hU hfi hs (fun ω x => hpos ω s x))
    (F.measurable_predictable_section U.field_predictable s)
    (fun p => hpos p.1 s p.2) (sub_pos.mpr hst) _ hφ hC
  intro x
  exact W.condExp_regularized_mild_heatFlow hη hf hB U.field
    (U.field_predictable.mono F.predictable_le le_rfl) hs hst hM hm
    (fun r hr _ => U.unforced_mild hf hB hU r hr) x

/-- Conditional mass conservation for the nonnegative unforced prelimit
field on its original stochastic basis. -/
theorem RegularizedReplayState.condExp_unforced_spatial_mass
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f) (hη : 0 ≤ η)
    {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hpos : ∀ ω r x, 0 ≤ U.field ω r x) :
    P[(fun ω => ∫ x, U.field ω t x) | F.filtration s] =ᵐ[P]
      fun ω => ∫ x, U.field ω s x := by
  have hone (x : ℝ) : heatFlow (fun _ => (1 : ℝ)) (t - s) x = 1 := by
    simp [heatFlow, sub_pos.mpr hst, integral_heatKernel_sub (sub_pos.mpr hst)]
  simpa only [one_mul, hone] using U.condExp_unforced_spatial_test hf hB hU hfi hη hs hst hpos
    measurable_const (fun _ => abs_one.le)

/-- Before time zero, a Walsh integral on positive time has zero
conditional expectation, including at time zero itself. -/
theorem WhiteNoise.condExp_walshIntegral_nonpos
    (W : WhiteNoise F) (g : PredictableL2 F) {s : ℝ} (hs : s ≤ 0) :
    P[(W.walshIntegral.integral g : Ω → ℝ) | F.filtration s] =ᵐ[P] 0 := by
  have hcut : timeCut Ω s = ∅ := by
    simp [timeCut, Ioc_eq_empty (not_lt_of_ge hs)]
  have hzero : W.walshIntegral.integral (g.restrictTime s) = 0 := by
    simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 g g (g.restrictTime s)
      (ae_of_all _ fun z => by
        change (timeCut Ω s).indicator g.val z = _
        simp [hcut])
  exact ((W.condExp_integral_eq_restrictTime g s).trans
    (hzero ▸ Lp.coeFn_zero ℝ 2 P))

private theorem RegularizedReplayState.condExp_unforced_mass_nonpos
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f)
    {s t : ℝ} (hs : s ≤ 0) (ht : 0 < t)
    (hpos : ∀ ω x, 0 ≤ U.field ω t x) :
    P[(fun ω => ∫ x, U.field ω t x) | F.filtration s] =ᵐ[P] fun _ => ∫ x, f x := by
  let v (p : Ω × ℝ) := heatFlow f t p.2
  have htm : Measurable (heatFlow f t) :=
    (measurable_heatFlow_pair hf).comp (measurable_const.prodMk measurable_id)
  have hvm : Measurable[(F.filtration s).prod (borel ℝ)] v := by
    letI : MeasurableSpace Ω := F.filtration s
    exact htm.comp measurable_snd
  have hv : Integrable v (P.prod volume) := by
    simpa only [v, one_mul] using
      (integrable_const (1 : ℝ)).mul_prod (integrable_heatFlow_L1 hfi t)
  have hcond (x : ℝ) :
      P[(fun ω => U.field ω t x) | F.filtration s] =ᵐ[P] fun ω => v (ω, x) := by
    obtain ⟨g, _, he⟩ := U.unforced_mild hf hB hU t ht x
    have hi : Integrable (W.walshIntegral.integral g : Ω → ℝ) P :=
      (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
    have he' : (fun ω => U.field ω t x) =ᵐ[P]
        (fun _ => heatFlow f t x) + (W.walshIntegral.integral g : Ω → ℝ) := he
    have hsum := (condExp_congr_ae he').trans
      (condExp_add (integrable_const (heatFlow f t x)) hi (F.filtration s))
    filter_upwards [hsum, W.condExp_walshIntegral_nonpos g hs] with ω hω hz
    simpa only [Pi.add_apply, Pi.zero_apply, condExp_const (F.filtration.le s), hz, add_zero, v]
      using hω
  have h := condExp_spatialIntegral_of_pointwise F.filtration s
    (U.integrable_unforced_spatial_field hf hB hU hfi ht hpos) hv hvm
    (ae_of_all _ hcond)
  simpa only [v, integral_heatFlow_eq hfi t] using h

/-- The mass process of a nonnegative unforced regularized field is a
martingale. At nonpositive times its value is the initial mass. -/
theorem RegularizedReplayState.unforced_mass_martingale
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f) (hη : 0 ≤ η)
    (hpos : ∀ ω t x, 0 ≤ U.field ω t x) :
    Martingale (fun t ω => if 0 < t then ∫ x, U.field ω t x else ∫ x, f x)
      F.filtration P := by
  let mass (t : ℝ) (ω : Ω) := if 0 < t then ∫ x, U.field ω t x else ∫ x, f x
  have hAdapt (t : ℝ) : StronglyMeasurable[F.filtration t] (mass t) := by
    by_cases ht : 0 < t
    · have hsec := F.measurable_predictable_section U.field_predictable t
      have hint : StronglyMeasurable[F.filtration t] (fun ω => ∫ x, U.field ω t x) := by
        letI : MeasurableSpace Ω := F.filtration t
        exact hsec.stronglyMeasurable.integral_prod_right'
      simpa only [mass, if_pos ht] using hint
    · simp only [mass, if_neg ht]
      exact stronglyMeasurable_const
  have hInt (t : ℝ) : Integrable (mass t) P := by
    by_cases ht : 0 < t
    · simpa only [mass, if_pos ht] using
        (U.integrable_unforced_spatial_field hf hB hU hfi ht (fun ω x => hpos ω t x)).integral_prod_left
    · simpa only [mass, if_neg ht] using integrable_const (∫ x, f x)
  refine ⟨hAdapt, ?_⟩
  intro s t hst
  by_cases ht : 0 < t
  · by_cases hs : 0 < s
    · rcases hst.eq_or_lt with rfl | hlt
      · exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.filtration.le s) (hAdapt s) (hInt s))
      · simpa only [mass, if_pos ht, if_pos hs] using
          U.condExp_unforced_spatial_mass hf hB hU hfi hη hs hlt hpos
    · simpa only [mass, if_pos ht, if_neg hs] using
        U.condExp_unforced_mass_nonpos hf hB hU hfi (not_lt.mp hs) ht (fun ω x => hpos ω t x)
  · have hs : ¬ 0 < s := fun hs => ht (hs.trans_le hst)
    simp only [if_neg hs, if_neg ht, condExp_const (F.filtration.le s)]
    exact EventuallyEq.rfl

end SBM

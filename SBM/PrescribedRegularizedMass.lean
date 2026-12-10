import SBM.RegularizedReplayMassWalsh
import SBM.RegularizedMovingHeatTest

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open private testedDriftConvolution_integrable_eq_kernel from SBM.TestedDriftConvolution
open private ae_time_ne from SBM.RegularizedWeakMartingale
open private regularized_coeff_uniform_sq from SBM.RegularizedLatticeStability

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1500000 in
/-- Nonnegative fields with prescribed integrable forcing have finite
expected spatial mass, including the upper comparison envelopes. -/
theorem PrescribedRegularizedMildOn.integrable_and_integral_spatial_field
    {η t T : ℝ} (ht : 0 < t) (htT : t ≤ T) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hSrc : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hPos : ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x) :
    Integrable (fun p : Ω × ℝ => u p.1 t p.2) (P.prod volume) ∧
      (∫ p : Ω × ℝ, u p.1 t p.2 ∂P.prod volume) ≤
        (∫ x, f x) + ∫ z : Ω × SpaceTime, |b z.1 z.2.1 z.2.2| ∂noiseProductMeasure P := by
  let d := driftConvolution b
  have hbM := hb.mono F.predictable_le le_rfl
  have hu : Measurable (fun p : Ω × ℝ => u p.1 t p.2) :=
    (U.predictable.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  obtain ⟨hDi, hBound⟩ := integrable_and_norm_driftConvolution_spatial hbM hSrc (t := t)
  have hDen : Integrable (fun x => heatFlow f t x + ∫ ω, d ω t x ∂P) :=
    (integrable_heatFlow_L1 hfI t).add hDi.integral_prod_right
  obtain ⟨_, _, hU⟩ := U.moments
  have hUi (x : ℝ) : Integrable (fun ω => u ω t x) P := by
    have hm := hu.comp ((measurable_id).prodMk (measurable_const (a := x)))
    exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (hU t ⟨ht.le, htT⟩ x).1).integrable
      (by norm_num)
  have hMean : ∀ᵐ x ∂(volume : Measure ℝ), (∫ ω, u ω t x ∂P) =
      heatFlow f t x + ∫ ω, d ω t x ∂P := by
    filter_upwards [hDi.prod_left_ae] with x hdx
    obtain ⟨g, _, he⟩ := U.mild t ⟨ht, htT⟩ x
    have he' : (fun ω => u ω t x) =ᵐ[P] fun ω =>
        heatFlow f t x + W.walshIntegral.integral g ω + d ω t x := by
      exact he
    have hi := (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
    have hConst : Integrable (fun _ : Ω => heatFlow f t x) P := integrable_const _
    have hPlus : Integrable (fun ω => heatFlow f t x + W.walshIntegral.integral g ω) P := hConst.add hi
    rw [integral_congr_ae he', integral_add hPlus hdx, integral_add hConst hi,
      W.integral_walshIntegral_eq_zero,
      integral_const, measureReal_univ_eq_one, one_smul, add_zero]
  have hUiProd : Integrable (fun p : Ω × ℝ => u p.1 t p.2) (P.prod volume) := by
    refine (integrable_prod_iff' hu.aestronglyMeasurable).2 ⟨ae_of_all _ hUi, ?_⟩
    refine hDen.congr (hMean.mono fun x hx => hx.symm.trans ?_)
    exact integral_congr_ae ((hPos x).mono fun ω hω => (Real.norm_of_nonneg hω).symm)
  refine ⟨hUiProd, ?_⟩
  rw [integral_prod_symm _ hUiProd, integral_congr_ae hMean,
    integral_add (integrable_heatFlow_L1 hfI t) hDi.integral_prod_right, integral_heatFlow_eq hfI t,
    ← integral_prod_symm _ hDi]
  exact add_le_add_left ((integral_mono hDi hDi.abs fun _ => le_abs_self _).trans hBound) _

/-- The source bound also controls mass integrability over every
finite interval. -/
theorem PrescribedRegularizedMildOn.integrable_mass_slab
    {η T : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hSrc : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hPos : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x) :
    Integrable ((timeCut Ω T).indicator (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
      (noiseProductMeasure P) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let c := (∫ x, f x) + ∫ z : Ω × SpaceTime, |b z.1 z.2.1 z.2.2| ∂noiseProductMeasure P
  let Y (p : ℝ × (ℝ × Ω)) := u p.2.2 p.1 p.2.1
  have hu := U.predictable.mono F.predictable_le le_rfl
  have hYm : Measurable Y :=
    hu.comp (measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst))
  have hY : Integrable Y (μ.prod ((volume : Measure ℝ).prod P)) := by
    have hTime : ∀ᵐ t ∂μ, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
    have hSection (t : ℝ) (ht : t ∈ Ioc 0 T) :=
      U.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI hb hSrc (hPos t ht)
    have hBnd : ∀ᵐ t ∂μ, ‖∫ p, ‖Y (t, p)‖ ∂(volume : Measure ℝ).prod P‖ ≤ c := by
      filter_upwards [hTime] with t ht
      have hInt := (hSection t ht).1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hMe : MeasurableSet {p : ℝ × Ω | 0 ≤ Y (t, p)} :=
        measurableSet_le measurable_const (hYm.comp (measurable_const.prodMk measurable_id))
      have he : ∀ᵐ p ∂(volume : Measure ℝ).prod P, ‖Y (t, p)‖ = Y (t, p) :=
        ((Measure.ae_prod_iff_ae_ae hMe).mpr (ae_of_all _ (hPos t ht))).mono
          fun p hp => Real.norm_of_nonneg hp
      rw [integral_congr_ae he, ← integral_prod_swap]
      exact (hSection t ht).2
    letI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    refine (integrable_prod_iff hYm.aestronglyMeasurable).2
      ⟨hTime.mono fun t ht => (hSection t ht).1.swap, ?_⟩
    exact (integrable_const c).mono' hYm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable hBnd
  have hAssoc := (measurePreserving_prodAssoc μ (volume : Measure ℝ) P).integrable_comp_of_integrable hY
  have hProduct : Integrable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)
      (P.prod (μ.prod volume)) := hAssoc.swap
  let A' := Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)
  have hA' : MeasurableSet A' := measurableSet_Ioc.prod MeasurableSet.univ
  have hμ : intensity.restrict A' = μ.prod (volume : Measure ℝ) := by
    rw [intensity, Measure.restrict_restrict_of_subset
      (show A' ⊆ Ioi (0 : ℝ) ×ˢ univ from fun p hp => ⟨hp.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable ((univ ×ˢ A').indicator _) (P.prod intensity)
  rw [integrable_indicator_iff (MeasurableSet.univ.prod hA')]
  change Integrable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)
    ((P.prod intensity).restrict (univ ×ˢ A'))
  rw [← Measure.prod_restrict, Measure.restrict_univ, hμ]
  exact hProduct

/-- The prescribed upper envelope has an unweighted predictable
Walsh mass integrand. -/
theorem PrescribedRegularizedMildOn.exists_mass_integrand
    {η T : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hSrc : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hPos : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x) :
    ∃ G : PredictableL2 F, G.val = (timeCut Ω T).indicator
      (fun z => regularizedCoeff η (u z.1 z.2.1 z.2.2)) := by
  let σ (z : Ω × SpaceTime) := regularizedCoeff η (u z.1 z.2.1 z.2.2)
  let c := (timeCut Ω T).indicator σ
  have hσ : Measurable[F.predictable] σ := by
    unfold σ regularizedCoeff
    exact (Real.continuous_sqrt.measurable.comp
      ((U.predictable.max measurable_const).add_const η)).sub_const _
  have hc := hσ.indicator (F.predictable_timeCut T)
  have hI := U.integrable_mass_slab hf hfI hb hSrc hPos
  have hSq : Integrable (fun z => c z ^ 2) (noiseProductMeasure P) := by
    refine hI.abs.mono' ((hc.mono F.predictable_le le_rfl).pow_const 2).aestronglyMeasurable ?_
    apply ae_of_all
    intro r
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hr : r ∈ timeCut Ω T
    · simpa only [c, σ, indicator_of_mem hr]
        using regularizedCoeff_sq_le_abs hη (u r.1 r.2.1 r.2.2)
    · simp [c, hr]
  exact ⟨⟨c, hc, (memLp_two_iff_integrable_sq
    (hc.mono F.predictable_le le_rfl).aestronglyMeasurable).2 hSq⟩, rfl⟩

/-- The total mass equation retains the exact prescribed source. -/
theorem PrescribedRegularizedMildOn.mass_eq_walsh_add_source
    {η t T : ℝ} (hη : 0 ≤ η) (ht : 0 < t) (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hSrcI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hPos : ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x)
    (G : PredictableL2 F) (hG : G.val = (timeCut Ω t).indicator
      (fun z => regularizedCoeff η (u z.1 z.2.1 z.2.2))) :
    ∀ᵐ ω ∂P, (∫ x, u ω t x) =
      (∫ x, f x) + W.walshIntegral.integral G ω +
        ∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), b ω p.1 p.2 ∂intensity := by
  obtain ⟨M, _, hMom⟩ := U.moments
  have hu := U.predictable.mono F.predictable_le le_rfl
  have hCutB (p : SpaceTime) :
      Integrable (fun ω => G.val (ω, p) ^ 2) P ∧ (∫ ω, G.val (ω, p) ^ 2 ∂P) ≤ 1 + M := by
    by_cases hp : p.1 ∈ Ioc 0 t
    · have he (ω : Ω) : G.val (ω, p) = regularizedCoeff η (u ω p.1 p.2) :=
        by rw [hG, indicator_of_mem (show (ω, p) ∈ timeCut Ω t from ⟨mem_univ _, hp, mem_univ _⟩)]
      simpa only [he] using regularized_coeff_uniform_sq hη
        (hu.comp (measurable_id.prodMk (measurable_const (a := p)))) (hMom p.1 ⟨hp.1.le, hp.2.trans htT⟩ p.2).1 (hMom p.1 ⟨hp.1.le, hp.2.trans htT⟩ p.2).2
    · have hz (ω : Ω) : G.val (ω, p) = 0 := by
        rw [hG, indicator_of_notMem (show (ω, p) ∉ timeCut Ω t from fun h => hp h.2.1)]
      simp only [hz, zero_pow (by decide : 2 ≠ 0), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, (integral_nonneg fun _ => sq_nonneg _).trans
        ((hMom t ⟨ht.le, htT⟩ 0).2.trans (le_add_of_nonneg_left zero_le_one))⟩
  have hbM := hb.mono F.predictable_le le_rfl
  let d := driftConvolution b
  have hd := F.predictable_driftConvolution b hb
  have hdM : Measurable (fun p : Ω × ℝ => d p.1 t p.2) :=
    (hd.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk ((measurable_const (a := t)).prodMk measurable_snd))
  let S (ω : Ω) (x : ℝ) := u ω t x - heatFlow f t x - d ω t x
  have hS : Measurable (Function.uncurry S) :=
    ((hu.comp (measurable_fst.prodMk ((measurable_const (a := t)).prodMk measurable_snd))).sub
      ((measurable_heatFlow_pair hf).comp ((measurable_const (a := t)).prodMk measurable_snd))).sub hdM
  have hUi := (U.integrable_and_integral_spatial_field ht htT hf hfI hb hSrcI hPos).1
  have hDi := integrable_driftConvolution_spatial hbM hSrcI (t := t)
  have hSi : ∀ᵐ ω ∂P, Integrable (S ω) := by
    filter_upwards [hUi.prod_right_ae, hDi.prod_right_ae] with ω hu hd
    exact (hu.sub (integrable_heatFlow_L1 hfI t)).sub hd
  choose g hg he using U.mild t ⟨ht, htT⟩
  have hg' (x : ℝ) (p : Ω × SpaceTime) : (g x).val p = convolutionKernel t x p.2 * G.val p := by
    rw [hg]
    change convolutionKernel t x p.2 * regularizedCoeff η (u p.1 p.2.1 p.2.2) = _
    by_cases hp : 0 < p.2.1 ∧ p.2.1 < t
    · rw [hG, indicator_of_mem (show p ∈ timeCut Ω t from
        ⟨mem_univ _, ⟨hp.1, hp.2.le⟩, mem_univ _⟩)]
    · simp [convolutionKernel, hp]
  have hRep (x : ℝ) : (W.walshIntegral.integral (g x) : Ω → ℝ) =ᵐ[P] fun ω => S ω x := by
    filter_upwards [he x] with ω h
    have h' : u ω t x = heatFlow f t x + W.walshIntegral.integral (g x) ω + d ω t x := by
      exact h
    change _ = u ω t x - heatFlow f t x - d ω t x
    linarith only [h']
  have hMass := W.massIntegral_eq_walsh ht G (fun p hp => by rw [hG, indicator_of_notMem hp])
    hCutB S hS hSi g hg' hRep
  filter_upwards [hMass, hUi.prod_right_ae, hDi.prod_right_ae, hSrcI.prod_right_ae] with ω hm hu hd hbI
  have hbω := hbM.comp ((measurable_const (a := ω)).prodMk measurable_id)
  obtain ⟨_, hDmass⟩ := testedDriftConvolution_integrable_eq_kernel
    (φ := fun _ => 1) measurable_const (fun _ => abs_one.le) t hbω hbI
  have hD : (∫ x, d ω t x) =
      ∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), b ω p.1 p.2 ∂intensity := by
    have hEq : (fun p : SpaceTime => testedHeatKernel (fun _ => 1) t p * b ω p.1 p.2) =ᵐ[intensity]
        (Ioc 0 t ×ˢ (univ : Set ℝ)).indicator (fun p => b ω p.1 p.2) := by
      have hNe : ∀ᵐ p ∂intensity, p.1 ≠ t := ae_time_ne t
      filter_upwards [hNe] with p he
      by_cases hp : p.1 ∈ Ioc 0 t
      · have h' : 0 < p.1 ∧ p.1 < t := ⟨hp.1, lt_of_le_of_ne hp.2 he⟩
        simp [testedHeatKernel, h', heatFlow, sub_pos.mpr h'.2,
          integral_heatKernel_sub (sub_pos.mpr h'.2), hp]
      · have h' : ¬(0 < p.1 ∧ p.1 < t) := fun h => hp ⟨h.1, h.2.le⟩
        simp [testedHeatKernel, hp, h']
    have he : (∫ x, d ω t x) = ∫ p, testedHeatKernel (fun _ => 1) t p * b ω p.1 p.2 ∂intensity := by
      simpa only [one_mul] using hDmass
    rw [he, integral_congr_ae hEq, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  have hM : (W.walshIntegral.integral G : Ω → ℝ) ω =
      (∫ x, u ω t x) - (∫ x, f x) - ∫ x, d ω t x := by
    rw [hm]
    change (∫ x, u ω t x - heatFlow f t x - d ω t x) = _
    have hDiff : Integrable (fun x => u ω t x - heatFlow f t x) :=
      hu.sub (integrable_heatFlow_L1 hfI t)
    have hd' : Integrable (d ω t) := hd
    rw [integral_sub hDiff hd', integral_sub hu (integrable_heatFlow_L1 hfI t), integral_heatFlow_eq hfI t]
  rw [← hD]
  linarith only [hM]



end SBM

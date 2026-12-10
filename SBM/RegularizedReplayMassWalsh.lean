import SBM.RegularizedFrozenReplayMass
import SBM.RegularizedMassWalsh
import SBM.RegularizedLatticeStability

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open private regularized_coeff_uniform_sq from SBM.RegularizedLatticeStability

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Nonnegative replays with compactly supported control have integrable
field mass on a finite slab, including the earlier forcing. -/
theorem RegularizedReplayState.integrable_mass_slab
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {T A T₀ : ℝ}
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T₀ ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x) :
    Integrable ((timeCut Ω T).indicator (fun z : Ω × SpaceTime => U.field z.1 z.2.1 z.2.2))
      (noiseProductMeasure P) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let c := (∫ x, f x) + ∫ z : Ω × SpaceTime, |U.source z.1 z.2.1 z.2.2| ∂noiseProductMeasure P
  let Y (p : ℝ × (ℝ × Ω)) := U.field p.2.2 p.1 p.2.1
  have hu := U.field_predictable.mono F.predictable_le le_rfl
  have hYm : Measurable Y :=
    hu.comp (measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst))
  have hY : Integrable Y (μ.prod ((volume : Measure ℝ).prod P)) := by
    have hTime : ∀ᵐ t ∂μ, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
    have hSection (t : ℝ) (ht : t ∈ Ioc 0 T) :=
      U.integrable_and_integral_spatial_field hη hf hfI hBf ht.1 hSupp (fun ω x => hPos ω t x ht)
    have hBnd : ∀ᵐ t ∂μ, ‖∫ p, ‖Y (t, p)‖ ∂(volume : Measure ℝ).prod P‖ ≤ c := by
      filter_upwards [hTime] with t ht
      have hInt := (hSection t ht).1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Y, Real.norm_of_nonneg (hPos _ _ _ ht)]
      rw [← integral_prod_swap]
      exact (hSection t ht).2
    letI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    refine (integrable_prod_iff hYm.aestronglyMeasurable).2
      ⟨hTime.mono fun t ht => (hSection t ht).1.swap, ?_⟩
    exact (integrable_const c).mono' hYm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable hBnd
  have hAssoc := (measurePreserving_prodAssoc μ (volume : Measure ℝ) P).integrable_comp_of_integrable hY
  have hProduct : Integrable (fun z : Ω × SpaceTime => U.field z.1 z.2.1 z.2.2)
      (P.prod (μ.prod volume)) := hAssoc.swap
  let A' := Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)
  have hA' : MeasurableSet A' := measurableSet_Ioc.prod MeasurableSet.univ
  have hμ : intensity.restrict A' = μ.prod (volume : Measure ℝ) := by
    rw [intensity, Measure.restrict_restrict_of_subset
      (show A' ⊆ Ioi (0 : ℝ) ×ˢ univ from fun p hp => ⟨hp.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable ((univ ×ˢ A').indicator _) (P.prod intensity)
  rw [integrable_indicator_iff (MeasurableSet.univ.prod hA')]
  change Integrable (fun z : Ω × SpaceTime => U.field z.1 z.2.1 z.2.2)
    ((P.prod intensity).restrict (univ ×ˢ A'))
  rw [← Measure.prod_restrict, Measure.restrict_univ, hμ]
  exact hProduct

/-- The actual prescribed-source replay has a spatially unweighted Walsh
mass integrand. -/
theorem RegularizedReplayState.exists_mass_integrand
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {T A T₀ : ℝ}
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T₀ ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x) :
    ∃ G : PredictableL2 F, G.val = (timeCut Ω T).indicator
      (fun z => regularizedCoeff η (U.field z.1 z.2.1 z.2.2)) := by
  let σ (z : Ω × SpaceTime) := regularizedCoeff η (U.field z.1 z.2.1 z.2.2)
  let c := (timeCut Ω T).indicator σ
  have hσ : Measurable[F.predictable] σ := by
    unfold σ regularizedCoeff
    exact (Real.continuous_sqrt.measurable.comp
      ((U.field_predictable.max measurable_const).add_const η)).sub_const _
  have hc := hσ.indicator (F.predictable_timeCut T)
  have hI := U.integrable_mass_slab hη hf hfI hBf hSupp hPos
  have hSq : Integrable (fun z => c z ^ 2) (noiseProductMeasure P) := by
    refine hI.mono' ((hc.mono F.predictable_le le_rfl).pow_const 2).aestronglyMeasurable ?_
    apply ae_of_all
    intro r
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hr : r ∈ timeCut Ω T
    · simpa only [c, σ, indicator_of_mem hr, abs_of_nonneg (hPos _ _ _ hr.2.1)]
        using regularizedCoeff_sq_le_abs hη (U.field r.1 r.2.1 r.2.2)
    · simp [c, hr]
  exact ⟨⟨c, hc, (memLp_two_iff_integrable_sq
    (hc.mono F.predictable_le le_rfl).aestronglyMeasurable).2 hSq⟩, rfl⟩

open private testedDriftConvolution_integrable_eq_kernel from SBM.TestedDriftConvolution
open private ae_time_ne from SBM.RegularizedWeakMartingale

/-- The total mass of the actual forced field is its initial mass,
the original unweighted Walsh integral and the cumulative source mass. -/
theorem RegularizedReplayState.mass_eq_walsh_add_source
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {t T A : ℝ} (ht : 0 < t)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω x, 0 ≤ U.field ω t x)
    (G : PredictableL2 F) (hG : G.val = (timeCut Ω t).indicator
      (fun z => regularizedCoeff η (U.field z.1 z.2.1 z.2.2))) :
    ∀ᵐ ω ∂P, (∫ x, U.field ω t x) =
      (∫ x, f x) + W.walshIntegral.integral G ω +
        ∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), U.source ω p.1 p.2 ∂intensity := by
  obtain ⟨M, _, hMom⟩ := U.moments t
  have hu := U.field_predictable.mono F.predictable_le le_rfl
  have hCutB (p : SpaceTime) :
      Integrable (fun ω => G.val (ω, p) ^ 2) P ∧ (∫ ω, G.val (ω, p) ^ 2 ∂P) ≤ 1 + M := by
    by_cases hp : p.1 ∈ Ioc 0 t
    · have he (ω : Ω) : G.val (ω, p) = regularizedCoeff η (U.field ω p.1 p.2) :=
        by rw [hG, indicator_of_mem (show (ω, p) ∈ timeCut Ω t from ⟨mem_univ _, hp, mem_univ _⟩)]
      simpa only [he] using regularized_coeff_uniform_sq hη
        (hu.comp (measurable_id.prodMk (measurable_const (a := p)))) (hMom p hp.2).1 (hMom p hp.2).2
    · have hz (ω : Ω) : G.val (ω, p) = 0 := by
        rw [hG, indicator_of_notMem (show (ω, p) ∉ timeCut Ω t from fun h => hp h.2.1)]
      simp only [hz, zero_pow (by decide : 2 ≠ 0), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, (integral_nonneg fun _ => sq_nonneg _).trans
        ((hMom (t, 0) le_rfl).2.trans (le_add_of_nonneg_left zero_le_one))⟩
  let b := U.source
  have hb := predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable
  have hbM := hb.mono F.predictable_le le_rfl
  let d := driftConvolution b
  have hd := F.predictable_driftConvolution b hb
  have hdM : Measurable (fun p : Ω × ℝ => d p.1 t p.2) :=
    (hd.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk ((measurable_const (a := t)).prodMk measurable_snd))
  let S (ω : Ω) (x : ℝ) := U.field ω t x - heatFlow f t x - d ω t x
  have hS : Measurable (Function.uncurry S) :=
    ((hu.comp (measurable_fst.prodMk ((measurable_const (a := t)).prodMk measurable_snd))).sub
      ((measurable_heatFlow_pair hf).comp ((measurable_const (a := t)).prodMk measurable_snd))).sub hdM
  obtain ⟨hSrcI, hSrc⟩ := U.integrableSource_of_support hη hSupp
  have hUi := U.integrable_spatial_field hη hf hfI hBf ht hSupp hPos
  have hDi := integrable_driftConvolution_spatial hbM hSrcI (t := t)
  have hSi : ∀ᵐ ω ∂P, Integrable (S ω) := by
    filter_upwards [hUi.prod_right_ae, hDi.prod_right_ae] with ω hu hd
    exact (hu.sub (integrable_heatFlow_L1 hfI t)).sub hd
  choose g hg he using U.mild t ht
  have hg' (x : ℝ) (p : Ω × SpaceTime) : (g x).val p = convolutionKernel t x p.2 * G.val p := by
    rw [hg]
    change convolutionKernel t x p.2 * regularizedCoeff η (U.field p.1 p.2.1 p.2.2) = _
    by_cases hp : 0 < p.2.1 ∧ p.2.1 < t
    · rw [hG, indicator_of_mem (show p ∈ timeCut Ω t from
        ⟨mem_univ _, ⟨hp.1, hp.2.le⟩, mem_univ _⟩)]
    · simp [convolutionKernel, hp]
  have hRep (x : ℝ) : (W.walshIntegral.integral (g x) : Ω → ℝ) =ᵐ[P] fun ω => S ω x := by
    filter_upwards [he x] with ω h
    have h' : U.field ω t x = heatFlow f t x + W.walshIntegral.integral (g x) ω + d ω t x := by
      simpa [BoundedPredictableField.freeHeat, ht.le, d, b] using h
    change _ = U.field ω t x - heatFlow f t x - d ω t x
    linarith only [h']
  have hMass := W.massIntegral_eq_walsh ht G (fun p hp => by rw [hG, indicator_of_notMem hp])
    hCutB S hS hSi g hg' hRep
  filter_upwards [hMass, hUi.prod_right_ae, hDi.prod_right_ae, hSrc] with ω hm hu hd hbI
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
      (∫ x, U.field ω t x) - (∫ x, f x) - ∫ x, d ω t x := by
    rw [hm]
    change (∫ x, U.field ω t x - heatFlow f t x - d ω t x) = _
    have hDiff : Integrable (fun x => U.field ω t x - heatFlow f t x) :=
      hu.sub (integrable_heatFlow_L1 hfI t)
    have hd' : Integrable (d ω t) := hd
    rw [integral_sub hDiff hd', integral_sub hu (integrable_heatFlow_L1 hfI t), integral_heatFlow_eq hfI t]
  rw [← hD]
  linarith only [hM]


/-- Beyond its freeze, actual replay mass is the random mass at the
freeze plus a continuous increment of the original mass Walsh process. -/
theorem RegularizedReplayState.exists_continuous_mass_after_freeze
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a T A : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x) :
    ∃ G : PredictableL2 F,
      G.val = (timeCut Ω T).indicator (fun z => regularizedCoeff η (U.field z.1 z.2.1 z.2.2)) ∧
      ∃ M : ℝ → Ω → ℝ,
        (∀ ω, Continuous fun t => M t ω) ∧
        (∀ t ≥ a, Measurable[F.filtration t] (M t)) ∧
        (∀ t, M t =ᵐ[P] fun ω =>
          (∫ x, U.field ω a x) + (W.walshProcess G t ω - W.walshProcess G a ω)) ∧
        ∀ t ∈ Icc a T, M t =ᵐ[P] fun ω => ∫ x, U.field ω t x := by
  obtain ⟨G, hG⟩ := U.exists_mass_integrand hη hf hfI hBf hSupp hPos
  obtain ⟨Y, hYm, hYe, hYc⟩ := W.exists_continuous_walshProcess G
  let I₀ (ω : Ω) := ∫ x, U.field ω a x
  have hI₀ : Measurable[F.filtration a] I₀ := by
    have hu := F.measurable_predictable_section U.field_predictable a
    letI : MeasurableSpace Ω := F.filtration a
    exact hu.stronglyMeasurable.integral_prod_right'.measurable
  let M (t : ℝ) (ω : Ω) := I₀ ω + (Y t ω - Y a ω)
  refine ⟨G, hG, M, fun ω => continuous_const.add ((hYc ω).sub continuous_const), ?_, ?_, ?_⟩
  · intro t ht
    exact (hI₀.mono (F.filtration.mono ht) le_rfl).add
      ((hYm t (ha.le.trans ht)).sub ((hYm a ha.le).mono (F.filtration.mono ht) le_rfl))
  · intro t
    filter_upwards [hYe t, hYe a] with ω ht' ha'
    simp only [M, I₀, ht', ha']
  · have hCut (r : ℝ) (hr : r ≤ T) :
        (G.restrictTime r).val = (timeCut Ω r).indicator
          (fun p => regularizedCoeff η (U.field p.1 p.2.1 p.2.2)) := by
      funext p
      change (timeCut Ω r).indicator G.val p = _
      rw [hG]
      by_cases hp : p ∈ timeCut Ω r
      · have hp' : p ∈ timeCut Ω T := ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.trans hr⟩, hp.2.2⟩
        rw [indicator_of_mem hp, indicator_of_mem hp', indicator_of_mem hp]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    have hEnd r (hr : 0 < r) (hrT : r ≤ T) :=
      U.mass_eq_walsh_add_source hη hf hfI hBf hr hSupp (fun ω x => hPos ω r x ⟨hr, hrT⟩)
        (G.restrictTime r) (hCut r hrT)
    intro t ht
    have ht₀ := ha.trans_le ht.1
    filter_upwards [hEnd a ha haT, hEnd t ht₀ ht.2, hYe a, hYe t,
      W.walshProcess_ae_eq G a, W.walshProcess_ae_eq G t] with ω hEa hEt hYa hYt hWa hWt
    have hSrc :
        (∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), U.source ω p.1 p.2 ∂intensity) =
          ∫ p in Ioc 0 a ×ˢ (univ : Set ℝ), U.source ω p.1 p.2 ∂intensity := by
      rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
        ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        by_cases hpa : p.1 ∈ Ioc 0 a
        · have hpt : p.1 ∈ Ioc 0 t := ⟨hpa.1, hpa.2.trans ht.1⟩
          simp [hpa, hpt]
        · by_cases hpt : p.1 ∈ Ioc 0 t
          · have h := hSupp ω p.1 p.2 hpt.1 (fun h => hpa h.1)
            simp [hpa, hpt, RegularizedReplayState.source, regularizedDriftSource, h]
          · simp [hpa, hpt]
    change (∫ x, U.field ω a x) + (Y t ω - Y a ω) = _
    rw [hYa, hYt, hWa, hWt, hEa, hEt, hSrc]
    ring

end SBM

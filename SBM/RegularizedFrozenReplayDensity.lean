import SBM.RegularizedFrozenGapWalsh
import SBM.FrozenGapContinuousLikelihood
import SBM.FrozenLikelihoodExtend

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1400000 in
/-- One continuous gap mass of the actual frozen pair supplies a
terminal size-bias density on the original filtration. A measurable
selected event may be restricted to paths with the required initial
positive gap, without changing it almost surely when that bound holds. -/
theorem RegularizedReplayState.exists_frozen_replay_density
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a T A : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (hSupportU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupportV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x)
    (hOrder : ∀ t ∈ Icc a T, ∀ ω x, V.field ω t x ≤ U.field ω t x)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) {δ B₀ : ℝ} (hδ : 0 < δ)
    (hStart : ∀ᵐ ω ∂P, ω ∈ E → (∫ x, U.field ω a x - V.field ω a x) ∈ Icc δ B₀) :
    ∃ (E₀ : Set Ω) (M D : ℝ → Ω → ℝ) (d : Ω → ℝ),
      E₀ ⊆ E ∧ E₀ =ᵐ[P] E ∧ MeasurableSet[F.filtration a] E₀ ∧
      (∀ ω, Continuous (fun t => M t ω)) ∧
      (∀ t ∈ Icc a T, M t =ᵐ[P] fun ω => ∫ x, U.field ω t x - V.field ω t x) ∧
      (∀ t ω, 0 ≤ D t ω) ∧ Martingale D F.filtration P ∧
      (∫ ω, D T ω ∂P) = 1 ∧ (∀ ω, ContinuousOn (fun t => D t ω) (Icc a T)) ∧
      (∀ ω, D a ω = 1) ∧
      (∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
        (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0)) ∧
      StronglyMeasurable[F.filtration a] d ∧ (∀ ω, ‖d ω‖ ≤ δ⁻¹) ∧ (∀ ω ∈ E₀, 0 < d ω) ∧
      (∀ t ∈ Icc a T, ∀ ω ∈ E₀, D t ω = d ω * M t ω) ∧
      (∀ ω, d ω = 0 ∨ ω ∈ E₀) ∧
      (∀ t ∈ Icc a T, Measurable[F.filtration t] (M t)) ∧
      Measurable (fun z : Ω × ℝ => M z.2 z.1) ∧
      d = E₀.indicator (fun ω => (M a ω)⁻¹) ∧
      (∀ ω ∈ E₀, M a ω ∈ Icc δ B₀) ∧
      MemLp (D T) 2 P ∧
      ∃ K : PredictableL2 F,
        K.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
          regularizedCoeff η (U.field p.1 p.2.1 p.2.2) -
            regularizedCoeff η (V.field p.1 p.2.1 p.2.2))) ∧
        ∀ t ∈ Icc a T, D t =ᵐ[P] fun ω => 1 + d ω * W.walshProcess K t ω := by
  obtain ⟨K, hK, M', hMc', hM₀', hMm', hMw', hMass', _⟩ :=
    U.exists_frozen_gap_walsh hη hf hf hfI hfI hBf hBf V ha haT
      hSupportU hSupportV hPosU hPosV hOrder
  let M (r : ℝ) := M' (max a r)
  have hMc (ω : Ω) : Continuous (fun r => M r ω) := (hMc' ω).comp (continuous_const.max continuous_id)
  have hM₀ (r : ℝ) (ω : Ω) : 0 ≤ M r ω := hM₀' _ _
  have hMm (r : ℝ) (hr : a ≤ r) : Measurable[F.filtration r] (M r) := by
    simpa only [M, max_eq_right hr] using hMm' r hr
  have hMass (r : ℝ) (hr : r ∈ Icc a T) : M r =ᵐ[P] fun ω => ∫ x, U.field ω r x - V.field ω r x := by
    simpa only [M, max_eq_right hr.1] using hMass' r hr
  have hMw (r : ℝ) (hr : r ∈ Icc a T) : M r =ᵐ[P] fun ω =>
      ((∫ x, U.field ω a x) - ∫ x, V.field ω a x) + W.walshProcess K r ω := by
    simpa only [M, max_eq_right hr.1] using hMw' r hr
  let E₀ := E ∩ {ω | M a ω ∈ Icc δ B₀}
  have hE₀ : MeasurableSet[F.filtration a] E₀ :=
    hE.inter (hMm a le_rfl measurableSet_Icc)
  have hEa : E₀ =ᵐ[P] E := by
    filter_upwards [hMass a ⟨le_rfl, haT⟩, hStart] with ω hm hs
    exact propext ⟨fun he => he.1, fun he => ⟨he, by
      change M a ω ∈ Icc δ B₀
      rw [hm]
      exact hs he⟩⟩
  have hMw' (t : ℝ) (ht : t ∈ Icc a T) :
      M t =ᵐ[P] fun ω => M a ω + W.walshProcess K t ω := by
    have hU := U.integrable_spatial_field hη hf hfI hBf ha hSupportU
      (fun ω x => hPosU ω a x ⟨ha, haT⟩)
    have hV := V.integrable_spatial_field hη hf hfI hBf ha hSupportV
      (fun ω x => hPosV ω a x ⟨ha, haT⟩)
    filter_upwards [hMw t ht, hMass a ⟨le_rfl, haT⟩, hU.prod_right_ae, hV.prod_right_ae]
      with ω ht' ha' hu hv
    rw [ht', ha', integral_sub hu hv]
  obtain ⟨L, hL₀, hLInit, hLc, hLgap, hLnoise, hLpred, hLm, hMean⟩ :=
    W.exists_frozen_gap_density ha.le haT K hMc hM₀ hMm hMw' hE₀ hδ (fun _ he => he.2.1)
  let D (r : ℝ) := if a ≤ r then L (min r T) else fun _ => 1
  have hD (r : ℝ) (hr : r ∈ Icc a T) : D r = L r := by
    simp only [D, if_pos hr.1, min_eq_left hr.2]
  have hDmart : Martingale D F.filtration P := by
    have hExt := martingale_extend_const_at_interval F.filtration haT hLm
      (ae_of_all _ (hLInit a le_rfl))
    exact hExt
  let d := E₀.indicator (fun ω => (M a ω)⁻¹)
  have hdm : StronglyMeasurable[F.filtration a] d :=
    ((hMm a le_rfl).inv.indicator hE₀).stronglyMeasurable
  have hdb (ω : Ω) : ‖d ω‖ ≤ δ⁻¹ := by
    by_cases hω : ω ∈ E₀
    · rw [show d ω = (M a ω)⁻¹ from indicator_of_mem hω _, Real.norm_of_nonneg (inv_nonneg.mpr (hM₀ a ω))]
      exact inv_anti₀ hδ hω.2.1
    · simp [d, hω, inv_nonneg.mpr hδ.le]
  refine ⟨E₀, M, D, d, inter_subset_left, hEa, hE₀, hMc, hMass, ?_, hDmart, ?_, ?_, ?_, ?_, hdm,
    hdb, ?_, ?_, ?_, fun t ht => hMm t ht.1, ?_, rfl, fun _ h => h.2, ?_, ?_⟩
  · intro r ω
    by_cases hr : a ≤ r
    · simp only [D, if_pos hr]
      exact hL₀ _ _
    · simp [D, hr]
  · rw [hD T ⟨haT, le_rfl⟩]
    exact hMean T ⟨haT, le_rfl⟩
  · intro ω
    exact (hLc ω).congr (fun r hr => congrFun (hD r hr) ω)
  · intro ω
    rw [hD a ⟨le_rfl, haT⟩]
    exact hLInit a le_rfl ω
  · intro t ht
    have hH := F.measurable_history (ha.le.trans ht.1) (fun ω r _ => L r ω) hLpred
    letI : MeasurableSpace Ω := F.filtration t
    have hMap : Measurable (fun z : Ω × ℝ => (z.1, z.2, (0 : ℝ))) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    convert hH.comp hMap using 1
    funext z
    by_cases hz : z.2 ≤ t
    · simp only [Function.comp_apply, if_pos hz]
      by_cases hza : a ≤ z.2
      · exact congrFun (hD z.2 ⟨hza, hz.trans ht.2⟩) z.1
      · simpa only [D, if_neg hza] using (hLInit z.2 (le_of_not_ge hza) z.1).symm
    · simp [hz]
  · intro ω hω
    rw [show d ω = (M a ω)⁻¹ from indicator_of_mem hω _]
    exact inv_pos.mpr (hδ.trans_le hω.2.1)
  · intro r hr ω hω
    rw [hD r hr, hLgap r hr ω hω, show d ω = (M a ω)⁻¹ from indicator_of_mem hω _, div_eq_inv_mul]

  · intro ω
    by_cases he : ω ∈ E₀
    · exact Or.inr he
    · exact Or.inl (indicator_of_notMem he _)
  · exact (measurable_uncurry_of_continuous_of_measurable hMc
      (fun t => (hMm' (max a t) (le_max_left _ _)).mono (F.filtration.le _) le_rfl)).comp measurable_swap
  · have hdMe := hdm.measurable.mono (F.filtration.le a) le_rfl
    have hKT := W.memLp_walshProcess K T
    have hProd : MemLp (fun ω => d ω * W.walshProcess K T ω) 2 P := by
      apply hKT.of_le_mul (c := δ⁻¹) (hdMe.aestronglyMeasurable.mul hKT.aestronglyMeasurable)
      exact ae_of_all _ fun ω => by
        change ‖d ω * W.walshProcess K T ω‖ ≤ δ⁻¹ * ‖W.walshProcess K T ω‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hdb ω) (norm_nonneg _)
    have hel := (memLp_const (1 : ℝ)).add hProd
    rw [hD T ⟨haT, le_rfl⟩]
    exact hel.ae_eq (hLnoise T ⟨haT, le_rfl⟩).symm
  · refine ⟨K, hK, fun r hr => ?_⟩
    rw [hD r hr]
    exact hLnoise r hr

end SBM

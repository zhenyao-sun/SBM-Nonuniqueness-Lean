import SBM.RegularizedReplayInitialMassL2
import SBM.FrozenShiftedScalarTest

open MeasureTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

private theorem WhiteNoise.integral_sq_walshProcess_le_full (W : WhiteNoise F)
    (G : PredictableL2 F) (t : ℝ) :
    (∫ ω, W.walshProcess G t ω ^ 2 ∂P) ≤ ∫ z, G.val z ^ 2 ∂noiseProductMeasure P := by
  have he : (∫ ω, W.walshProcess G t ω ^ 2 ∂P) =
      ∫ ω, W.walshIntegral.integral (G.restrictTime t) ω ^ 2 ∂P :=
    integral_congr_ae ((W.walshProcess_ae_eq G t).mono fun ω h => by simp only [h])
  rw [he, W.integral_sq_walshIntegral]
  have hi (g : PredictableL2 F) : Integrable (fun z => g.val z ^ 2) (noiseProductMeasure P) :=
    g.squareIntegrable.integrable_sq
  apply integral_mono (hi (G.restrictTime t)) (hi G)
  intro z
  change ((timeCut Ω t).indicator G.val z) ^ 2 ≤ G.val z ^ 2
  by_cases hz : z ∈ timeCut Ω t <;> simp [hz, sq_nonneg]

/-- The actual continuous frozen upper mass supplies all square moments
needed by the weighted test on the shifted slab. -/
theorem RegularizedReplayState.exists_frozen_shifted_mass_moments_unbounded
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a T A : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x) :
    let S := T - a
    ∃ L : ℝ → Ω → ℝ,
      Martingale L (reindexFiltration F.filtration (frozenSlabTime a S) (monotone_frozenSlabTime a S)) P ∧
      (∀ ω, Continuous (fun t => L t ω)) ∧
      (∀ t ∈ Icc 0 S, L t =ᵐ[P] fun ω => ∫ x, U.field ω (a + t) x) ∧
      (∀ t, MemLp (L t) 2 P) ∧
      MemLp (uncurry L) 2 ((volume.restrict (Ioc 0 S)).prod P) := by
  intro S
  have hS : 0 ≤ S := sub_nonneg.mpr haT
  have hEnd : a + S = T := by unfold S; ring
  obtain ⟨G, _, M, hMc, hMm, hM, hMass⟩ :=
    U.exists_continuous_mass_after_freeze hη hf hfI hBf ha haT hSupp hPos
  let σ := frozenSlabTime a S
  let L (r : ℝ) := M (σ r)
  have hAfter (r : ℝ) : a ≤ σ r :=
    le_add_of_nonneg_right (le_min hS (le_max_left _ _))
  have hL : Adapted (reindexFiltration F.filtration σ (monotone_frozenSlabTime a S)) L :=
    fun r => (hMm (σ r) (hAfter r)).stronglyMeasurable
  have hLc (ω : Ω) : Continuous (fun r => L r ω) :=
    (hMc ω).comp (continuous_const.add (continuous_const.min (continuous_const.max continuous_id)))
  have hLm : Measurable (uncurry L) :=
    measurable_uncurry_of_continuous_of_measurable hLc (fun r => (hL r).measurable.mono (F.filtration.le _) le_rfl)
  let J (ω : Ω) := ∫ x, U.field ω a x
  have hJma : Measurable[F.filtration a] J := by
    have hV := F.measurable_predictable_section U.field_predictable a
    letI : MeasurableSpace Ω := F.filtration a
    exact (hV.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hJp : MemLp J 2 P :=
    U.mass_memLp_two hη hf hfI hBf ha hSupp
      (fun ω r x hr => hPos ω r x ⟨hr.1, hr.2.trans haT⟩)
  have hJi : Integrable (fun ω => J ω ^ 2) P := hJp.integrable_sq
  let J₂ := ∫ ω, J ω ^ 2 ∂P
  have hp (r : ℝ) : MemLp (L r) 2 P := by
    exact (memLp_congr_ae (hM (σ r))).mpr
      (hJp.add ((W.memLp_walshProcess G (σ r)).sub (W.memLp_walshProcess G a)))
  let E := ∫ z, G.val z ^ 2 ∂noiseProductMeasure P
  have hB (r : ℝ) : (∫ ω, L r ω ^ 2 ∂P) ≤ 3 * (J₂ + 2 * E) := by
    let R (ω : Ω) := 3 * (J ω ^ 2 + W.walshProcess G (σ r) ω ^ 2 + W.walshProcess G a ω ^ 2)
    have hi₁ := (W.memLp_walshProcess G (σ r)).integrable_sq
    have hi₂ := (W.memLp_walshProcess G a).integrable_sq
    have hiR : Integrable R P := ((hJi.add hi₁).add hi₂).const_mul 3
    have hI : (∫ ω, L r ω ^ 2 ∂P) ≤ ∫ ω, R ω ∂P := by
      apply integral_mono_ae (hp r).integrable_sq hiR
      filter_upwards [hM (σ r)] with ω he
      change L r ω = J ω + (W.walshProcess G (σ r) ω - W.walshProcess G a ω) at he
      unfold R
      rw [he]
      nlinarith only [sq_nonneg (J ω - W.walshProcess G (σ r) ω),
        sq_nonneg (J ω + W.walshProcess G a ω),
        sq_nonneg (W.walshProcess G (σ r) ω + W.walshProcess G a ω)]
    unfold R at hI
    have hAdd := integral_add (hJi.add hi₁) hi₂
    simp only [Pi.add_apply] at hAdd
    rw [integral_const_mul, hAdd, integral_add hJi hi₁] at hI
    linarith [W.integral_sq_walshProcess_le_full G (σ r), W.integral_sq_walshProcess_le_full G a]
  have hFull : MemLp (uncurry L) 2 ((volume.restrict (Ioc (0 : ℝ) S)).prod P) := by
    let ν := volume.restrict (Ioc (0 : ℝ) S)
    haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
    apply (memLp_two_iff_integrable_sq hLm.aestronglyMeasurable).2
    apply (integrable_prod_iff (hLm.pow_const 2).aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun r => (hp r).integrable_sq, ?_⟩
    apply (integrable_const (3 * (J₂ + 2 * E))).mono'
      (hLm.pow_const 2).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact ae_of_all _ fun r => by
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact hB r
  let F' := reindexFiltration F.filtration σ (monotone_frozenSlabTime a S)
  have hJad (r : ℝ) : StronglyMeasurable[F' r] J :=
    (hJma.mono (F.filtration.mono (hAfter r)) le_rfl).stronglyMeasurable
  have hJmart : Martingale (fun _ : ℝ => J) F' P :=
    ⟨hJad, fun s t _ => (condExp_of_stronglyMeasurable (F'.le s) (hJad s)
      (hJp.integrable (by norm_num))).eventuallyEq⟩
  have hWmart := martingale_increment_reindex (s := a) (W.walshProcess_martingale G)
    (monotone_frozenSlabTime a S) hAfter
  have hLmart : Martingale L F' P := by
    refine ⟨hL, fun s t hst => ?_⟩
    have he (r : ℝ) : L r =ᵐ[P] fun ω => J ω + (W.walshProcess G (σ r) ω - W.walshProcess G a ω) :=
      hM (σ r)
    exact (condExp_congr_ae (he t)).trans (((hJmart.add hWmart).condExp_ae_eq hst).trans (he s).symm)
  refine ⟨L, hLmart, hLc, ?_, hp, hFull⟩
  · intro r hr
    have he : σ r = a + r := by simp [σ, frozenSlabTime, max_eq_right hr.1, min_eq_right hr.2]
    unfold L
    rw [he]
    exact hMass _ ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, hEnd]⟩

/-- The actual continuous frozen upper mass supplies all square moments
needed by the weighted test on the shifted slab. -/
theorem RegularizedReplayState.exists_frozen_shifted_mass_moments
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a T A mass₀ : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x)
    (hBound : ∀ᵐ ω ∂P, (∫ x, U.field ω a x) ≤ mass₀) :
    let S := T - a
    ∃ L : ℝ → Ω → ℝ,
      Martingale L (reindexFiltration F.filtration (frozenSlabTime a S) (monotone_frozenSlabTime a S)) P ∧
      (∀ ω, Continuous (fun t => L t ω)) ∧
      (∀ t ∈ Icc 0 S, L t =ᵐ[P] fun ω => ∫ x, U.field ω (a + t) x) ∧
      (∀ t, MemLp (L t) 2 P) ∧
      MemLp (uncurry L) 2 ((volume.restrict (Ioc 0 S)).prod P) ∧
      ∀ᵐ ω ∂P, L 0 ω ≤ mass₀ := by
  intro S
  obtain ⟨L, hL, hLc, hMass, hLi, hLi₂⟩ :=
    U.exists_frozen_shifted_mass_moments_unbounded hη hf hfI hBf ha haT hSupp hPos
  refine ⟨L, hL, hLc, hMass, hLi, hLi₂, ?_⟩
  filter_upwards [hMass 0 ⟨le_rfl, sub_nonneg.mpr haT⟩, hBound] with ω he hb
  exact he.trans_le (by simpa only [add_zero] using hb)

end SBM

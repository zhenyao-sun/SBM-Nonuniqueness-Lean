import SBM.RegularizedFrozenPairLaplace
import SBM.WeightedCriticalRateMoments
import SBM.FrozenConditionalWeightedMoments

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1600000 in
/-- The weighted product identity for the actual frozen ordered pair,
with a bounded initial multiplier and conditioning on an initial event. -/
theorem PrescribedRegularizedMildOn.frozen_pair_weighted_product_initial_event
    {η a H T M : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H) (hHT : H ≤ T)
    {f ρ : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {p q u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f p u) (V : PrescribedRegularizedMildOn W η T f q v)
    (hp : Measurable[F.predictable] (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2))
    (hq : Measurable[F.predictable] (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2))
    (hpI : Integrable (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2) (P.prod intensity))
    (hqI : Integrable (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreezeP : ∀ ω r x, a < r → p ω r x = 0)
    (hFreezeQ : ∀ ω r x, a < r → q ω r x = 0)
    {G : ℝ × ℝ → ℝ} (h : BackwardAbsorptionLogLaplaceTest ρ G H M)
    {D₀ : ℝ → ℝ} (hD : Integrable D₀) (hGD : ∀ s ∈ Icc 0 H, ∀ x, G (s, x) ≤ D₀ x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (hOrder : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a (H - a))
      (monotone_frozenSlabTime a (H - a))) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 (H - a), L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    (hLi : ∀ t ∈ Icc 0 (H - a), Integrable (L t) P)
    (hL₂ : MemLp (uncurry L) 2 ((volume.restrict (Ioc 0 (H - a))).prod P))
    {E₀ : Set Ω} (hE₀ : MeasurableSet[F.filtration a] E₀) (hE₀P : P E₀ ≠ 0)
    {mass₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P[|E₀], L 0 ω ≤ mass₀)
    {w : Ω → ℝ} {R : ℝ} (hwm : StronglyMeasurable[F.filtration a] w) (hR : 0 ≤ R)
    (hw₀ : ∀ ω, 0 ≤ w ω) (hwB : ∀ ω, w ω ≤ R) :
    let S := H - a
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    let X (r : ℝ) (ω : Ω) := ∫ x, G (clampTime H (a + r), x) * v ω (a + r) x
    let Y (r : ℝ) (ω : Ω) := ∫ x, ψ (a + r) x * (u ω (a + r) x - v ω (a + r) x)
    let b (r : ℝ) (ω : Ω) := ∫ x, ((1 / 2 : ℝ) * G (clampTime H (a + r), x) ^ 2) * v ω (a + r) x
    let g (ω : Ω) (r x : ℝ) := G (clampTime H (a + r), x) * regularizedCoeff η (v ω (a + r) x)
    let k (ω : Ω) (r x : ℝ) := ψ (a + r) x *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x))
    let D (r : ℝ) (ω : Ω) := (∫ x, (g ω r x) ^ 2) / 2 - b r ω
    let C (r : ℝ) (ω : Ω) := ∫ x, g ω r x * k ω r x
    ∀ t ∈ Icc 0 S,
      (∫ ω, Real.exp (-X t ω) * (w ω * Y t ω) ∂P[|E₀]) =
        (∫ ω, Real.exp (-X 0 ω) * (w ω * Y 0 ω) ∂P[|E₀]) +
          ∫ r in Ioo 0 t, ∫ ω, Real.exp (-X r ω) * (w ω * (Y r ω * D r ω - C r ω)) ∂P[|E₀] := by
  intro S ψ X Y b g k D C t ht
  have hH₀ := ha.le.trans haH
  have hAdd (r : ℝ) (hr : r ∈ Icc 0 S) : a + r ∈ Icc a H :=
    ⟨le_add_of_nonneg_right hr.1, by have hh := hr.2; unfold S at hh; linarith⟩
  have hGC : Continuous (fun z : ℝ × ℝ => G (clampTime H z.1, z.2)) :=
    h.spatial.value_continuous.comp_continuous
      (((continuous_clampTime H).comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨clampTime_mem_Icc hH₀ z.1, mem_univ _⟩)
  have hG₀ (s x : ℝ) : 0 ≤ G (clampTime H s, x) :=
    (h.nonneg_bounded _ ⟨clampTime_mem_Icc hH₀ _, mem_univ _⟩).1
  have hGB (s x : ℝ) : |G (clampTime H s, x)| ≤ M :=
    (abs_of_nonneg (hG₀ s x)).trans_le (h.nonneg_bounded _ ⟨clampTime_mem_Icc hH₀ _, mem_univ _⟩).2
  have hψ₀ (s x : ℝ) : 0 ≤ ψ s x := heatFlow_nonneg_of_nonneg hφ₀ _ _
  have hψB (s x : ℝ) : |ψ s x| ≤ B := abs_heatFlow_le hφ.measurable hB _ _
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let A := 4 * (M ^ 2 + B ^ 2)
  have hA : 0 ≤ A := by unfold A; positivity
  let Q (r : ℝ) (ω : Ω) := (∫ x, (k ω r x) ^ 2) / 2
  let G' (z : (ℝ × Ω) × ℝ) := G (clampTime H (a + z.1.1), z.2)
  let ψ' (z : (ℝ × Ω) × ℝ) := ψ (a + z.1.1) z.2
  let u' (z : (ℝ × Ω) × ℝ) := u z.1.2 (a + z.1.1) z.2
  let v' (z : (ℝ × Ω) × ℝ) := v z.1.2 (a + z.1.1) z.2
  have hTime : Measurable (fun z : (ℝ × Ω) × ℝ => (a + z.1.1, z.2)) :=
    (measurable_const.add measurable_fst.fst).prodMk measurable_snd
  have hGm : Measurable G' := hGC.measurable.comp hTime
  have hψm : Measurable ψ' := (measurable_heatFlow_pair hφ.measurable).comp
    ((measurable_const.sub (measurable_const.add measurable_fst.fst)).prodMk measurable_snd)
  have hum : Measurable u' := (U.predictable.mono F.predictable_le le_rfl).comp (measurable_fst.snd.prodMk hTime)
  have hvm : Measurable v' := (V.predictable.mono F.predictable_le le_rfl).comp (measurable_fst.snd.prodMk hTime)
  have hXm : Measurable (uncurry X) := ((hGm.mul hvm).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hYm : Measurable (uncurry Y) := ((hψm.mul (hum.sub hvm)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have hgm : Measurable (fun z : (ℝ × Ω) × ℝ => g z.1.2 z.1.1 z.2) := hGm.mul (hσ.comp hvm)
  have hkm : Measurable (fun z : (ℝ × Ω) × ℝ => k z.1.2 z.1.1 z.2) :=
    hψm.mul ((hσ.comp hum).sub (hσ.comp hvm))
  have hDm : Measurable (uncurry D) :=
    (((hgm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _).sub
      ((((hGm.pow_const 2).const_mul (1 / 2 : ℝ)).mul hvm).stronglyMeasurable.integral_prod_right'
        (ν := volume)).measurable
  have hCm : Measurable (uncurry C) := (((hgm.mul hkm).stronglyMeasurable.integral_prod_right'
    (ν := volume))).measurable
  have hQm : Measurable (uncurry Q) :=
    ((hkm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _
  have hLm := measurable_uncurry_of_continuous_of_measurable hLc
    (fun r => (hL r).measurable.mono (F.filtration.le _) le_rfl)
  have hX₀ (r : ℝ) (hr : r ∈ Icc 0 t) : ∀ᵐ ω ∂P, 0 ≤ X r ω := by
    filter_upwards [hOrder _ (hAdd r ⟨hr.1, hr.2.trans ht.2⟩)] with ω ho
    exact integral_nonneg fun x => mul_nonneg (hG₀ _ _) (ho x).1
  have hY₀ (r : ℝ) (hr : r ∈ Icc 0 t) : ∀ᵐ ω ∂P, 0 ≤ Y r ω := by
    filter_upwards [hOrder _ (hAdd r ⟨hr.1, hr.2.trans ht.2⟩)] with ω ho
    exact integral_nonneg fun x => mul_nonneg (hψ₀ _ _) (sub_nonneg.mpr (ho x).2)
  have hYB (r : ℝ) (hr : r ∈ Icc 0 t) : ∀ᵐ ω ∂P, |Y r ω| ≤ B * L r ω := by
    have hr' : r ∈ Icc 0 S := ⟨hr.1, hr.2.trans ht.2⟩
    filter_upwards [hOrder _ (hAdd r hr'), hSpatial _ (hAdd r hr'), hMass r hr'] with ω ho hi hL'
    have hψp : Measurable (ψ (a + r)) := (measurable_heatFlow_pair hφ.measurable).comp
      (measurable_const.prodMk measurable_id)
    have hYI : Integrable (fun x => ψ (a + r) x * (u ω (a + r) x - v ω (a + r) x)) :=
      (hi.1.sub hi.2).bdd_mul hψp.aestronglyMeasurable ⟨B, fun x => (Real.norm_eq_abs _).trans_le (hψB _ _)⟩
    rw [abs_of_nonneg (integral_nonneg fun x => mul_nonneg (hψ₀ _ _) (sub_nonneg.mpr (ho x).2)),
      hL', ← integral_const_mul]
    exact integral_mono hYI (hi.1.const_mul _) fun x => mul_le_mul
      ((le_abs_self _).trans (hψB _ _)) (sub_le_self _ (ho x).1) (sub_nonneg.mpr (ho x).2) hB₀
  have hRates (r : ℝ) (hr : r ∈ Icc 0 t) : ∀ᵐ ω ∂P,
      |D r ω| ≤ A * L r ω ∧ |C r ω| ≤ A * L r ω ∧ |Q r ω| ≤ A * L r ω := by
    have hr' : r ∈ Icc 0 S := ⟨hr.1, hr.2.trans ht.2⟩
    filter_upwards [hOrder _ (hAdd r hr'), hSpatial _ (hAdd r hr'), hMass r hr'] with ω ho hi hL'
    have hmap : Measurable (fun x : ℝ => (ω, a + r, x)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hmu := (U.predictable.mono F.predictable_le le_rfl).comp hmap
    have hmv := (V.predictable.mono F.predictable_le le_rfl).comp hmap
    have hGG : Measurable (fun x => G (clampTime H (a + r), x)) :=
      hGC.measurable.comp (measurable_const.prodMk measurable_id)
    have hψp : Measurable (ψ (a + r)) := (measurable_heatFlow_pair hφ.measurable).comp
      (measurable_const.prodMk measurable_id)
    rw [hL']
    exact critical_weighted_component_rate_bounds hη hmu hmv hGG hψp hi.1 hi.2
      (fun x => (ho x).1) (fun x => (ho x).2) (hG₀ _) (hψ₀ _) (hGB _) (hψB _)
  have hMY : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) t)).prod P, |Y z.1 z.2| ≤ B * L z.1 z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hYm.abs (hLm.const_mul B))).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with r hr
    exact hYB r (Ioc_subset_Icc_self hr)
  have hMR : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) t)).prod P,
      |D z.1 z.2| ≤ A * L z.1 z.2 ∧ |C z.1 z.2| ≤ A * L z.1 z.2 ∧ |Q z.1 z.2| ≤ A * L z.1 z.2 := by
    have hSet : MeasurableSet {z : ℝ × Ω | |D z.1 z.2| ≤ A * L z.1 z.2 ∧
        |C z.1 z.2| ≤ A * L z.1 z.2 ∧ |Q z.1 z.2| ≤ A * L z.1 z.2} :=
      (measurableSet_le hDm.abs (hLm.const_mul A)).inter
        ((measurableSet_le hCm.abs (hLm.const_mul A)).inter (measurableSet_le hQm.abs (hLm.const_mul A)))
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with r hr
    exact hRates r (Ioc_subset_Icc_self hr)
  have htS : a + t - a = t := by ring
  have hLaplace (θ : ℝ) (hθ : 0 ≤ θ) :
      (∫ ω, Real.exp (-(X t ω + (θ * w ω) * Y t ω)) ∂P[|E₀]) =
        (∫ ω, Real.exp (-(X 0 ω + (θ * w ω) * Y 0 ω)) ∂P[|E₀]) +
        ∫ r in Ioc 0 t, ∫ ω, Real.exp (-(X r ω + (θ * w ω) * Y r ω)) *
          (D r ω + (θ * w ω) * C r ω + (θ * w ω) ^ 2 * Q r ω) ∂P[|E₀] := by
    have hθm : StronglyMeasurable[F.filtration a] (fun ω => θ * w ω) := hwm.const_mul θ
    have hL := U.frozen_pair_laplace_initial_event hη ha (hAdd t ht).1 (hAdd t ht).2 hHT hf hfI V hp hq hpI hqI
      hFreezeP hFreezeQ h hD hGD hφ hφI hφ₀ hB hOrder hSpatial L hL hLc hMass hE₀ hE₀P hmass₀ hL₀ hθm (mul_nonneg hθ hR)
      (fun ω => mul_nonneg hθ (hw₀ ω)) (fun ω => mul_le_mul_of_nonneg_left (hwB ω) hθ)
    dsimp only at hL
    rw [htS] at hL
    have hSame (r : ℝ) (hr : r ∈ Icc 0 t) : clampTime H (a + r) = a + r := by
      have hh := hAdd r ⟨hr.1, hr.2.trans ht.2⟩
      exact clampTime_eq_self ⟨ha.le.trans hh.1, hh.2⟩
    have hI : (∫ r in Ioc 0 t, ∫ ω, Real.exp (-(X r ω + (θ * w ω) * Y r ω)) *
        (D r ω + (θ * w ω) * C r ω + (θ * w ω) ^ 2 * Q r ω) ∂P[|E₀]) =
        ∫ r in Ioc 0 t, ∫ ω,
          Real.exp (-((∫ x, G (a + r, x) * v ω (a + r) x) + (θ * w ω) * Y r ω)) *
          (((∫ x, (G (a + r, x) * regularizedCoeff η (v ω (a + r) x)) ^ 2) / 2 -
            (∫ x, ((1 / 2 : ℝ) * G (a + r, x) ^ 2) * v ω (a + r) x)) +
            (θ * w ω) * (∫ x, (G (a + r, x) * regularizedCoeff η (v ω (a + r) x)) * k ω r x) +
            (θ * w ω) ^ 2 * Q r ω) ∂P[|E₀] := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with r hr
      simp only [X, D, C, b, g, hSame r (Ioc_subset_Icc_self hr)]
    rw [hI]
    simpa only [X, Y, Q, k, ψ, hSame t ⟨ht.1, le_rfl⟩, hSame 0 ⟨le_rfl, ht.1⟩] using hL
  have hProject : ((volume.restrict (Ioc (0 : ℝ) t)).prod P) ≤
      (volume.restrict (Ioc (0 : ℝ) S)).prod P := by
    have he : ((volume.restrict (Ioc (0 : ℝ) S)).prod P).restrict (Ioc (0 : ℝ) t ×ˢ (univ : Set Ω)) =
        ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2)]
    rw [← he]
    exact Measure.restrict_le_self
  rw [← integral_Ioc_eq_integral_Ioo]
  exact weighted_exponential_identity_of_initial_event ht.1 hA hB₀ hE₀P w
    (hwm.measurable.mono (F.filtration.le a) le_rfl) hw₀ hwB X Y D C Q L hXm hYm hDm hCm hQm
    hX₀ hY₀ (hL₂.mono_measure hProject)
    (fun r hr => hLi r ⟨hr.1, hr.2.trans ht.2⟩) hYB hMY hMR hLaplace


set_option maxHeartbeats 1600000 in
/-- The actual expected weighted product identity for the frozen
ordered pair, at every cutoff of the fixed backward test. -/
theorem PrescribedRegularizedMildOn.frozen_pair_weighted_product
    {η a H T M : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H) (hHT : H ≤ T)
    {f ρ : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {p q u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f p u) (V : PrescribedRegularizedMildOn W η T f q v)
    (hp : Measurable[F.predictable] (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2))
    (hq : Measurable[F.predictable] (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2))
    (hpI : Integrable (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2) (P.prod intensity))
    (hqI : Integrable (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreezeP : ∀ ω r x, a < r → p ω r x = 0)
    (hFreezeQ : ∀ ω r x, a < r → q ω r x = 0)
    {G : ℝ × ℝ → ℝ} (h : BackwardAbsorptionLogLaplaceTest ρ G H M)
    {D₀ : ℝ → ℝ} (hD : Integrable D₀) (hGD : ∀ s ∈ Icc 0 H, ∀ x, G (s, x) ≤ D₀ x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (hOrder : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a (H - a))
      (monotone_frozenSlabTime a (H - a))) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 (H - a), L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    (hLi : ∀ t ∈ Icc 0 (H - a), Integrable (L t) P)
    (hL₂ : MemLp (uncurry L) 2 ((volume.restrict (Ioc 0 (H - a))).prod P))
    {mass₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P, L 0 ω ≤ mass₀) :
    let S := H - a
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    let X (r : ℝ) (ω : Ω) := ∫ x, G (clampTime H (a + r), x) * v ω (a + r) x
    let Y (r : ℝ) (ω : Ω) := ∫ x, ψ (a + r) x * (u ω (a + r) x - v ω (a + r) x)
    let b (r : ℝ) (ω : Ω) := ∫ x, ((1 / 2 : ℝ) * G (clampTime H (a + r), x) ^ 2) * v ω (a + r) x
    let g (ω : Ω) (r x : ℝ) := G (clampTime H (a + r), x) * regularizedCoeff η (v ω (a + r) x)
    let k (ω : Ω) (r x : ℝ) := ψ (a + r) x *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x))
    let D (r : ℝ) (ω : Ω) := (∫ x, (g ω r x) ^ 2) / 2 - b r ω
    let C (r : ℝ) (ω : Ω) := ∫ x, g ω r x * k ω r x
    ∀ t ∈ Icc 0 S,
      (∫ ω, Real.exp (-X t ω) * Y t ω ∂P) =
        (∫ ω, Real.exp (-X 0 ω) * Y 0 ω ∂P) +
          ∫ r in Ioo 0 t, ∫ ω, Real.exp (-X r ω) * (Y r ω * D r ω - C r ω) ∂P := by
  intro S ψ X Y b g k D C t ht
  have h₁ := U.frozen_pair_weighted_product_initial_event hη ha haH hHT hf hfI V hp hq hpI hqI
    hFreezeP hFreezeQ h hD hGD hφ hφI hφ₀ hB hOrder hSpatial L hL hLc hMass hLi hL₂
    (E₀ := univ) MeasurableSet.univ (by simp) hmass₀ (by simpa only [cond_univ] using hL₀) (w := fun _ => 1) stronglyMeasurable_const
    zero_le_one (fun _ => zero_le_one) (fun _ => le_rfl) t ht
  simpa only [cond_univ, one_mul] using h₁


end SBM

import SBM.RegularizedFrozenConditionalEntropy
import SBM.FrozenTimeProductRescale
import SBM.CriticalBracketFromMartingale
import SBM.CriticalRandomNormalizationRates

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2400000 in
/-- The normalized bracket entropy bound on the unit clock of an
actual frozen replay, under a positive-probability start event.
The spatial test is already written in physical coordinates. -/
theorem PrescribedRegularizedMildOn.frozen_conditional_bracket_unit
    {η a m : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hm : 0 < m)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η (a + m) f b u) (V : PrescribedRegularizedMildOn W η (a + m) f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hSrcB : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hSrcC : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => c ω p.1 p.2) intensity)
    (hFreezeB : ∀ ω r x, a < r → b ω r x = 0)
    (hFreezeC : ∀ ω r x, a < r → c ω r x = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ))) {B C D : ℝ}
    (hB : ∀ x, |φ x| ≤ B) (hC : ∀ x, |deriv φ x| ≤ C)
    (hD : ∀ x, |deriv (deriv φ) x| ≤ D)
    (hOrder : ∀ t ∈ Icc a (a + m), ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a (a + m), ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a m)
      (monotone_frozenSlabTime a m)) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 m, L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    (hLi : Integrable (uncurry L) ((volume.restrict (Ioc 0 m)).prod P))
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {mass₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P[|E], L 0 ω ≤ mass₀)
    {w : Ω → ℝ} {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (hw : StronglyMeasurable[F.filtration a] w) (hw₀ : ∀ ω, 0 ≤ w ω) (hwB : ∀ ω, w ω ≤ D₀)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1)
    {J K : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hCurv : ∀ x, |deriv (deriv φ) x| ≤ (J / m) * Real.sqrt (φ x))
    (M : ℝ → Ω → ℝ)
    (hM : Martingale M (reindexFiltration F.filtration (frozenSlabTime a m)
      (monotone_frozenSlabTime a m)) (P[|E]))
    (hMc : ∀ ω, Continuous (fun r => M r ω))
    (hM₀ : M 0 =ᵐ[P[|E]] fun _ => 1)
    (hMe : ∀ r ∈ Icc 0 m, M r =ᵐ[P[|E]] fun ω => w ω * ∫ x, u ω (a + r) x - v ω (a + r) x) :
    let p (r : ℝ) (ω : Ω) := w ω * ∫ x, φ x * (u ω (a + m * r) x - v ω (a + m * r) x)
    let α (r : ℝ) (ω : Ω) := m * (w ω ^ 2 * ∫ x, φ x ^ 2 *
      (regularizedCoeff η (u ω (a + m * r) x) - regularizedCoeff η (v ω (a + m * r) x)) ^ 2)
    let B₀ := ∫ ω, M m ω * min K (Real.log (max 1 (M m ω))) ∂P[|E]
    (∫⁻ r, ENNReal.ofReal (if 0 < p r.1 r.2 ∧ p r.1 r.2 < Real.exp K then α r.1 r.2 / p r.1 r.2 else 0)
      ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (P[|E])) ≤
        ENNReal.ofReal (2 * (4 + B₀ + (J / 2) * (10 + B₀))) ∧
    0 ≤ B₀ ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      (∫ ω, M (m * r) ω * min K (Real.log (max 1 (M (m * r) ω))) ∂P[|E]) ≤ B₀ + 4 := by
  intro p α B₀
  let Q := P[|E]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  let μ := volume.restrict (Ioc (0 : ℝ) m)
  let μ₁ := volume.restrict (Ioc (0 : ℝ) 1)
  have haT : a ≤ a + m := le_add_of_nonneg_right hm.le
  have hClock : a + m - a = m := by ring
  let X (r : ℝ) (ω : Ω) := ∫ x, φ x * (u ω (a + r) x - v ω (a + r) x)
  let ψ := deriv (deriv φ)
  let d (r : ℝ) (ω : Ω) := (1 / 2 : ℝ) * ∫ x, ψ x * (u ω (a + r) x - v ω (a + r) x)
  let γ (r : ℝ) (ω : Ω) := ∫ x, φ x ^ 2 *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x)) ^ 2
  let d₁ (r : ℝ) (ω : Ω) := m * (w ω * d (m * r) ω)
  let M₁ (r : ℝ) (ω : Ω) := M (m * r) ω
  let F' := reindexFiltration F.filtration (frozenSlabTime a m) (monotone_frozenSlabTime a m)
  have hσ : Monotone (fun r : ℝ => m * r) := fun _ _ h => mul_le_mul_of_nonneg_left h hm.le
  let F₁ := reindexFiltration F' (fun r : ℝ => m * r) hσ
  have hM₁ : Martingale M₁ F₁ Q := martingale_reindex hM hσ
  have hM₁₀ : M₁ 0 =ᵐ[Q] fun _ => 1 := by simpa only [M₁, mul_zero] using hM₀
  have hM₁m : Measurable (uncurry M₁) := measurable_uncurry_of_continuous_of_measurable
    (fun ω => (hMc ω).comp (continuous_const.mul continuous_id))
    (fun t => (hM₁.adapted t).measurable.mono (F₁.le t) le_rfl)
  have hwm := hw.measurable.mono (F.filtration.le a) le_rfl
  have hφm := hφ.continuous.measurable
  have hψm : Measurable ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
  have ht : Measurable (fun z : (ℝ × Ω) × ℝ => (z.1.2, a + z.1.1, z.2)) :=
    measurable_fst.snd.prodMk ((measurable_const.add measurable_fst.fst).prodMk measurable_snd)
  have hu := (U.predictable.mono F.predictable_le le_rfl).comp ht
  have hv := (V.predictable.mono F.predictable_le le_rfl).comp ht
  have hXm : Measurable (uncurry X) :=
    (((hφm.comp measurable_snd).mul (hu.sub hv)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have hσm : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have hγm : Measurable (uncurry γ) :=
    (((hφm.comp measurable_snd).pow_const 2).mul (((hσm.comp hu).sub (hσm.comp hv)).pow_const 2))
      |>.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  have hScale : Measurable (fun z : ℝ × Ω => (m * z.1, z.2)) :=
    (measurable_fst.const_mul m).prodMk measurable_snd
  have hp : Measurable (uncurry p) := (hwm.comp measurable_snd).mul (hXm.comp hScale)
  have hαm : Measurable (uncurry α) :=
    (((hwm.pow_const 2).comp measurable_snd).mul (hγm.comp hScale)).const_mul _
  have hLc' : Adapted (reindexFiltration F.filtration (frozenSlabTime a (a + m - a))
      (monotone_frozenSlabTime a (a + m - a))) L := by simpa only [hClock] using hL
  have hMass' : ∀ r ∈ Icc 0 (a + m - a), L r =ᵐ[P] fun ω => ∫ x, u ω (a + r) x := by
    simpa only [hClock] using hMass
  have hLi' : Integrable (uncurry L) ((volume.restrict (Ioc 0 (a + m - a))).prod P) := by
    simpa only [hClock] using hLi
  obtain ⟨N, Env, γ', K₀, _, _, _, _, _, hdm, hγ'm, hdi, hγi, _, _, _, hγeq⟩ :=
    U.exists_frozen_entropy_inputs hη ha haT hf hfI hBf V hb hc hSrcB hSrcC hFreezeB hFreezeC
      hφ hφ₁ hφ₂ hΔ hB hC hD hOrder hSpatial L hLc' hLc hMass' hLi'
  simp only [hClock] at hdi hγi hγeq
  have hdm' : Measurable (uncurry d) := hdm
  have hd₁m : Measurable (uncurry d₁) := ((hwm.comp measurable_snd).mul (hdm'.comp hScale)).const_mul _
  have hγI (ν : Measure Ω) [SFinite ν] (h : Integrable (fun z : Ω × ℝ => γ' z.2 z.1) (ν.prod μ)) :
      Integrable (fun z : Ω × ℝ => γ z.2 z.1) (ν.prod μ) := by
    refine h.congr ?_
    have hf : ∀ᵐ r ∂μ, r ∈ Ioo 0 m := by
      dsimp only [μ]
      rw [Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    have he : uncurry γ' =ᵐ[μ.prod ν] uncurry γ :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hγ'm hγm)).mpr
        (hf.mono fun r hr => ae_of_all _ fun ω => hγeq r hr ω)
    have hSwap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
    exact hSwap.quasiMeasurePreserving.ae he
  have hSwap : MeasurePreserving Prod.swap (μ.prod Q) (Q.prod μ) := Measure.measurePreserving_swap
  have hdQ : Integrable (uncurry d) (μ.prod Q) :=
    hSwap.integrable_comp_of_integrable (integrable_cond_initial_event_prod μ hEP hdi)
  have hγQ : Integrable (uncurry γ) (μ.prod Q) :=
    hSwap.integrable_comp_of_integrable (hγI Q (integrable_cond_initial_event_prod μ hEP hγi))
  have hdi₁ : Integrable (uncurry d₁) (μ₁.prod Q) :=
    ((integrable_time_unit_slab hm hdm' hdQ).bdd_mul'
      (hwm.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hw₀ z.2)).trans_le (hwB z.2))).const_mul _
  have hαi : Integrable (uncurry α) (μ₁.prod Q) :=
    ((integrable_time_unit_slab hm hγm hγQ).bdd_mul'
      ((hwm.pow_const 2).comp measurable_snd).aestronglyMeasurable (c := D₀ ^ 2)
      (ae_of_all _ fun z => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (hw₀ z.2) (hwB z.2) 2))).const_mul _
  have hSlice (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ∀ᵐ ω ∂Q,
      (0 ≤ p r ω ∧ p r ω ≤ M₁ r ω) ∧
      (0 ≤ α r ω ∧ |d₁ r ω| ≤ (J / 2) * Real.sqrt (p r ω * M₁ r ω)) := by
    have hlag : m * r ∈ Icc 0 m := ⟨mul_nonneg hm.le hr.1, mul_le_of_le_one_right hm.le hr.2⟩
    have ht' : a + m * r ∈ Icc a (a + m) :=
      ⟨le_add_of_nonneg_right hlag.1, add_le_add_left hlag.2 _⟩
    filter_upwards [hQP.ae_le (hOrder _ ht'), hQP.ae_le (hSpatial _ ht'), hMe _ hlag] with ω ho hi he
    have hx : Measurable (fun x : ℝ => ((m * r, ω), x)) := measurable_const.prodMk measurable_id
    have hb := critical_weighted_normalization_rates hi.1 hi.2 (hu.comp hx) (hv.comp hx)
      hφm hψm ho hφ₀ hφB hη (hw₀ ω) hm hJ hCurv
    change M₁ r ω = _ at he
    rw [he]
    exact ⟨⟨hb.1, hb.2.1⟩, hb.2.2.1, hb.2.2.2.2⟩
  have hRate : ∀ᵐ z ∂μ₁.prod Q, 0 ≤ α z.1 z.2 ∧
      |d₁ z.1 z.2| ≤ (J / 2) * Real.sqrt (p z.1 z.2 * M₁ z.1 z.2) := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const hαm).inter
      (measurableSet_le hd₁m.abs (((hp.mul hM₁m).sqrt).const_mul _)))).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    exact (hSlice r (Ioc_subset_Icc_self hr)).mono fun _ h => h.2
  have hIt (ν : ℝ) (hν : 0 < ν) (_ : ν ≤ 1) :
      (∫ ω, criticalEntropyTest ν (Real.exp K) (p 1 ω) ∂Q) =
      (∫ ω, criticalEntropyTest ν (Real.exp K) (p 0 ω) ∂Q) +
      ∫ r in Ioc (0 : ℝ) 1, ∫ ω, criticalEntropySlope ν (Real.exp K) (p r ω) * d₁ r ω +
        criticalEntropyCurvature ν (Real.exp K) (p r ω) * α r ω / 2 ∂Q := by
    have h := U.frozen_test_gap_conditional_entropy hη ha haT hf hfI hBf V hb hc hSrcB hSrcC hFreezeB hFreezeC
      hφ hφ₁ hφ₂ hΔ hB hC hD hOrder hSpatial L hLc' hLc hMass' hLi' hE hEP hmass₀ hL₀ hD₀ hw
      (fun ω => (abs_of_nonneg (hw₀ ω)).trans_le (hwB ω)) (H := Real.exp K) hν
    dsimp only at h
    rw [hClock] at h
    exact critical_entropy_identity_unit_time hm (fun r ω => w ω * X r ω)
      (fun r ω => w ω * d r ω) (fun r ω => w ω ^ 2 * γ r ω) h
  have h := critical_bracket_entropy_of_martingale F₁ p M₁ d₁ α hp hM₁m hαm hM₁ hM₁₀ hK
    (div_nonneg hJ (by norm_num)) (fun t ht => (hSlice t ht).mono fun _ h => h.1)
    hdi₁ hαi hRate hIt
  simpa only [M₁, mul_one] using h

end SBM

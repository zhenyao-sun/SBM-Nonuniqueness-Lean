import SBM.FrozenScalarEntropy
import SBM.RegularizedFrozenTestGap
import SBM.FrozenWalshCombination

open MeasureTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

private theorem frozen_budget_integral {w g : ℝ → ℝ} {C : ℝ}
    (hw : Integrable w) (hg : Measurable g) (h : ∀ x, |g x| ≤ C * w x) :
    Integrable g ∧ |∫ x, g x| ≤ C * ∫ x, w x := by
  have hgI := (hw.const_mul C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h x))
  refine ⟨hgI, ?_⟩
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono hgI.abs (hw.const_mul C) h)

set_option maxHeartbeats 1700000 in
/-- The tested frozen gap supplies the deterministic-time observations,
drift, exact bracket and a continuous adapted envelope used by entropy. -/
theorem PrescribedRegularizedMildOn.exists_frozen_entropy_inputs
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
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
    (hOrder : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a (T - a))
      (monotone_frozenSlabTime a (T - a))) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 (T - a), L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    (hLi : Integrable (uncurry L) ((volume.restrict (Ioc 0 (T - a))).prod P))
    :
    let S := T - a
    let X (r : ℝ) (ω : Ω) := ∫ x, φ x * (u ω (a + r) x - v ω (a + r) x)
    let d (r : ℝ) (ω : Ω) := (1 / 2 : ℝ) * ∫ x, deriv (deriv φ) x *
      (u ω (a + r) x - v ω (a + r) x)
    let α (r : ℝ) (ω : Ω) := ∫ x, φ x ^ 2 *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x)) ^ 2
    let F' := reindexFiltration F.filtration (frozenSlabTime a S) (monotone_frozenSlabTime a S)
    ∃ (N : PredictableL2 F) (E β : ℝ → Ω → ℝ) (K₀ : ℝ),
      0 ≤ K₀ ∧ (∀ t ∈ Icc 0 S, Measurable[F.filtration (a + t)] (X t)) ∧
      Adapted F' E ∧ (∀ ω, Continuous (fun t => E t ω)) ∧
      (∀ᵐ ω ∂P, |X 0 ω| ≤ K₀ * L 0 ω ∧ E 0 ω = K₀ * L 0 ω) ∧
      Measurable (uncurry d) ∧ Measurable (uncurry β) ∧
      Integrable (fun z : Ω × ℝ => d z.2 z.1) (P.prod (volume.restrict (Ioc 0 S))) ∧
      Integrable (fun z : Ω × ℝ => β z.2 z.1) (P.prod (volume.restrict (Ioc 0 S))) ∧
      (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 S), |d r ω| ≤ E r ω ∧ β r ω ∈ Icc 0 (E r ω)) ∧
      (∀ t ∈ Icc 0 S, ∀ᵐ ω ∂P,
        X t ω = X 0 ω + (W.walshProcess N (a + t) ω - W.walshProcess N a ω) +
          ∫ r in Ioc 0 t, d r ω) ∧
      (∀ t ∈ Icc 0 S,
        (fun ω => N.crossEnergy N (a + t) ω - N.crossEnergy N a ω) =ᵐ[P]
          fun ω => ∫ r in Ioc 0 t, β r ω) ∧
      ∀ r ∈ Ioo 0 S, ∀ ω, β r ω = α r ω := by
  intro S X d α F'
  have hS : 0 ≤ S := sub_nonneg.mpr haT
  have hEnd : a + S = T := by unfold S; ring
  have hAdd (r : ℝ) (hr : r ∈ Icc 0 S) : a + r ∈ Icc a T :=
    ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, hEnd]⟩
  have hOpen (r : ℝ) (hr : r ∈ Ioo 0 S) : a < a + r ∧ a + r < T :=
    ⟨lt_add_of_pos_right _ hr.1, by linarith [hr.2, hEnd]⟩
  let ψ := deriv (deriv φ)
  have hψ : Measurable ψ := (contDiff_one_iff_deriv.mp
    (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hD₀ := (abs_nonneg _).trans (hD 0)
  obtain ⟨N, hN, _, hTest⟩ := U.exists_frozen_test_gap hη ha haT hf hfI hBf V hb hc hSrcB hSrcC
    hFreezeB hFreezeC hφ hφ₁ hφ₂ hΔ hB hC hD
  let β (r : ℝ) (ω : Ω) := N.crossRate N ω (a + r)
  have hβm : Measurable (uncurry β) :=
    (N.measurable_crossRate N).comp
      (measurable_snd.prodMk (measurable_const.add measurable_fst))
  have hβα (r : ℝ) (hr : r ∈ Ioo 0 S) (ω : Ω) : β r ω = α r ω := by
    have hv (x : ℝ) := hN (ω, a + r, x)
    have hv' (x : ℝ) : N.val (ω, a + r, x) = φ x *
        (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x)) :=
      (hv x).trans (if_pos (hOpen r hr))
    simp only [β, α, PredictableL2.crossRate, hv', ← pow_two, mul_pow]
  have hXm (r : ℝ) (_ : r ∈ Icc 0 S) : Measurable[F.filtration (a + r)] (X r) := by
    have hu := F.measurable_predictable_section U.predictable (a + r)
    have hv := F.measurable_predictable_section V.predictable (a + r)
    letI : MeasurableSpace Ω := F.filtration (a + r)
    exact (((hφ.continuous.measurable.comp measurable_snd).mul (hu.sub hv)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hμ := U.predictable.mono F.predictable_le le_rfl
  have hμ' := V.predictable.mono F.predictable_le le_rfl
  have ht : Measurable (fun z : (ℝ × Ω) × ℝ => (z.1.2, a + z.1.1, z.2)) :=
    measurable_fst.snd.prodMk ((measurable_const.add measurable_fst.fst).prodMk measurable_snd)
  have hdm : Measurable (uncurry d) :=
    (((hψ.comp measurable_snd).mul ((hμ.comp ht).sub (hμ'.comp ht))).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _
  have hXb (r : ℝ) (hr : r ∈ Icc 0 S) : ∀ᵐ ω ∂P, |X r ω| ≤ B * L r ω := by
    filter_upwards [hOrder _ (hAdd r hr), hSpatial _ (hAdd r hr), hMass r hr] with ω ho hi hm
    have hmG : Measurable (fun x => u ω (a + r) x - v ω (a + r) x) :=
      (hμ.sub hμ').comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [hm]
    exact (frozen_budget_integral hi.1 (hφ.continuous.measurable.mul hmG) (fun x => by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ho x).2)]
        exact mul_le_mul (hB x) (sub_le_self _ (ho x).1) (sub_nonneg.mpr (ho x).2) hB₀)).2
  let K := 1 + B + D / 2 + B ^ 2
  let E (r : ℝ) (ω : Ω) := K * L r ω
  have hK₁ : B ≤ K := by unfold K; nlinarith
  have hK₂ : D / 2 ≤ K := by unfold K; nlinarith
  have hK₃ : B ^ 2 ≤ K := by unfold K; nlinarith
  have hK : 0 ≤ K := hB₀.trans hK₁
  have hEm : Measurable (uncurry E) :=
    (measurable_uncurry_of_continuous_of_measurable hLc
      (fun s => (hL s).measurable.mono (F.filtration.le _) le_rfl)).const_mul _
  have hSet : MeasurableSet {z : ℝ × Ω | |d z.1 z.2| ≤ E z.1 z.2 ∧
      β z.1 z.2 ∈ Icc 0 (E z.1 z.2)} :=
    (measurableSet_le hdm.abs hEm).inter
      ((measurableSet_le measurable_const hβm).inter (measurableSet_le hβm hEm))
  have hCap : ∀ᵐ w ∂(volume.restrict (Ioc 0 S)).prod P,
      |d w.1 w.2| ≤ E w.1 w.2 ∧ β w.1 w.2 ∈ Icc 0 (E w.1 w.2) := by
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    rw [Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) S) measurableSet_Ioo] with r hr
    have hi := Ioo_subset_Icc_self hr
    filter_upwards [hOrder _ (hAdd r hi), hSpatial _ (hAdd r hi), hMass r hi] with ω ho hu hm
    have hu₀ (x : ℝ) := (ho x).1.trans (ho x).2
    have hmU : Measurable (u ω (a + r)) := hμ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hmV : Measurable (v ω (a + r)) := hμ'.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hσ : Measurable (regularizedCoeff η) :=
      (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
    have hDrift := (frozen_budget_integral hu.1 (hψ.mul (hmU.sub hmV))
      (fun x => by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ho x).2)]
        exact mul_le_mul (hD x) (sub_le_self _ (ho x).1) (sub_nonneg.mpr (ho x).2) hD₀)).2
    have hBracket := (frozen_budget_integral hu.1
      ((hφ.continuous.measurable.pow_const 2).mul (((hσ.comp hmU).sub (hσ.comp hmV)).pow_const 2))
      (fun x => by
        rw [abs_of_nonneg (by positivity)]
        have hSquare : φ x ^ 2 ≤ B ^ 2 :=
          sq_le_sq.mpr ((hB x).trans_eq (abs_of_nonneg hB₀).symm)
        have hDiff := regularizedCoeff_sq_sub_le hη (hu₀ x) (ho x).1
        rw [abs_of_nonneg (sub_nonneg.mpr (ho x).2)] at hDiff
        exact mul_le_mul hSquare
          (hDiff.trans (sub_le_self _ (ho x).1))
          (sq_nonneg _) (sq_nonneg _))).2
    have hMass₀ : 0 ≤ ∫ x, u ω (a + r) x := integral_nonneg hu₀
    simp only [d, E, hm, hβα r hr]
    refine ⟨?_, integral_nonneg (fun x => by positivity), ?_⟩
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul_of_nonneg_left hDrift (by norm_num)).trans
        (by rw [← mul_assoc, one_div_mul_eq_div]; exact mul_le_mul_of_nonneg_right hK₂ hMass₀)
    · exact (le_abs_self _).trans (hBracket.trans (mul_le_mul_of_nonneg_right hK₃ hMass₀))
  have hdi : Integrable (uncurry d) ((volume.restrict (Ioc 0 S)).prod P) :=
    (hLi.const_mul K).mono' hdm.aestronglyMeasurable (hCap.mono fun z hz =>
      (Real.norm_eq_abs _).trans_le hz.1)
  have hSwap : MeasurePreserving Prod.swap (P.prod (volume.restrict (Ioc 0 S)))
      ((volume.restrict (Ioc 0 S)).prod P) := Measure.measurePreserving_swap
  have hN₀ : W.walshProcess N a =ᵐ[P] 0 := by
    filter_upwards [hTest a ⟨le_rfl, haT⟩] with ω hω
    simpa only [intervalIntegral.integral_same, mul_zero, add_zero, Pi.zero_apply,
      add_eq_left] using hω.symm
  have hEq (r : ℝ) (hr : r ∈ Icc 0 S) : ∀ᵐ ω ∂P,
      X r ω = X 0 ω + (W.walshProcess N (a + r) ω - W.walshProcess N a ω) +
        ∫ s in Ioc 0 r, d s ω := by
    filter_upwards [hTest _ (hAdd r hr), hN₀] with ω he h₀
    rw [h₀, Pi.zero_apply, sub_zero]
    have hShift := frozen_shift_test_primitive (a := a) hr.1
      (fun s => ∫ x, ψ x * (u ω s x - v ω s x))
    simp only [d, integral_const_mul, X, add_zero]
    rw [show (∫ s in Ioc (0 : ℝ) r, ∫ x, ψ x * (u ω (a + s) x - v ω (a + s) x)) = _ from hShift]
    exact he
  have hInit : ∀ᵐ ω ∂P, |X 0 ω| ≤ K * L 0 ω ∧ E 0 ω = K * L 0 ω := by
    filter_upwards [hXb 0 ⟨le_rfl, hS⟩, hMass 0 ⟨le_rfl, hS⟩,
      hOrder _ (hAdd 0 ⟨le_rfl, hS⟩)] with ω hx hm ho
    have hp : 0 ≤ L 0 ω := by rw [hm]; exact integral_nonneg (fun x => (ho x).1.trans (ho x).2)
    exact ⟨hx.trans (mul_le_mul_of_nonneg_right hK₁ hp), rfl⟩
  exact ⟨N, E, β, K, hK, hXm, (fun s => (hL s).const_mul K),
    (fun ω => continuous_const.mul (hLc ω)), hInit, hdm, hβm,
    hSwap.integrable_comp_of_integrable hdi, N.integrable_frozen_shift_crossRate N ha.le,
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hCap),
    hEq, (fun r hr => N.frozen_shift_crossEnergy N ha.le hr.1), hβα⟩

set_option maxHeartbeats 1700000 in
/-- The exact entropy identity for an actual frozen regularized gap.
Using a scaled spatial test scales both the observation and its Walsh
integrand, so the bracket has the corresponding squared normalization. -/
theorem PrescribedRegularizedMildOn.frozen_test_gap_entropy
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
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
    (hOrder : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a (T - a))
      (monotone_frozenSlabTime a (T - a))) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 (T - a), L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    (hLi : Integrable (uncurry L) ((volume.restrict (Ioc 0 (T - a))).prod P))
    {mass₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P, L 0 ω ≤ mass₀)
    {ν H : ℝ} (hν : 0 < ν) :
    let S := T - a
    let X (r : ℝ) (ω : Ω) := ∫ x, φ x * (u ω (a + r) x - v ω (a + r) x)
    let d (r : ℝ) (ω : Ω) := (1 / 2 : ℝ) * ∫ x, deriv (deriv φ) x *
      (u ω (a + r) x - v ω (a + r) x)
    let α (r : ℝ) (ω : Ω) := ∫ x, φ x ^ 2 *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x)) ^ 2
    (∫ ω, criticalEntropyTest ν H (X S ω) ∂P) =
      (∫ ω, criticalEntropyTest ν H (X 0 ω) ∂P) +
        ∫ r in Ioc 0 S, ∫ ω, criticalEntropySlope ν H (X r ω) * d r ω +
          criticalEntropyCurvature ν H (X r ω) * α r ω / 2 ∂P := by
  intro S X d α
  obtain ⟨N, E, β, K₀, hK, hXm, hEa, hEc, hInit, hdm, hβm, hdi, hβi, hCap, hEq, hBracket, hβα⟩ :=
    U.exists_frozen_entropy_inputs hη ha haT hf hfI hBf V hb hc hSrcB hSrcC hFreezeB hFreezeC
      hφ hφ₁ hφ₂ hΔ hB hC hD hOrder hSpatial L hL hLc hMass hLi
  have hS : 0 ≤ S := sub_nonneg.mpr haT
  have hB₀ : ∀ᵐ ω ∂P, |X 0 ω| ≤ K₀ * mass₀ ∧ E 0 ω ≤ K₀ * mass₀ := by
    filter_upwards [hInit, hL₀] with ω hi hl
    have hb := mul_le_mul_of_nonneg_left hl hK
    exact ⟨hi.1.trans hb, hi.2.trans_le hb⟩
  have hIt := W.expected_frozen_critical_entropy (H := H) ha.le hS (mul_nonneg hK hmass₀) hν
    N X E d β hXm hEa hEc hB₀ hdm hβm hdi hβi hCap hEq hBracket
  rw [hIt, Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc.symm]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) S) measurableSet_Ioo] with r hr
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hβα r hr ω, α])

end SBM

import SBM.RegularizedReplayWeakDifference
import SBM.WalshMovingHeatTest
import SBM.WalshTestedField
import SBM.WalshFubini

open MeasureTheory Set Filter Function
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The stochastic remainder of an actual regularized mild field has a
single predictable coefficient on its whole observation horizon. -/
theorem PrescribedRegularizedMildOn.exists_centered_convolution_inputs
    {η T : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) {b u : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2)) :
    let S : Field Ω := fun ω t x => u ω t x - heatFlow f t x - driftConvolution b ω t x
    ∃ c : Ω × SpaceTime → ℝ, ∃ K : ℝ,
      Measurable[F.predictable] c ∧ 0 ≤ K ∧
      (∀ p : SpaceTime, Integrable (fun ω => c (ω, p) ^ 2) P ∧
        (∫ ω, c (ω, p) ^ 2 ∂P) ≤ K) ∧
      Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) ∧
      (∀ z, c z = (timeCut Ω T).indicator
        (fun p : Ω × SpaceTime => regularizedCoeff η (u p.1 p.2.1 p.2.2)) z) ∧
      ∀ s ∈ Ioc 0 T, ∀ x, ∃ k : PredictableL2 F,
        (∀ z, k.val z = convolutionKernel s x z.2 * c z) ∧
        (W.walshIntegral.integral k : Ω → ℝ) =ᵐ[P] fun ω => S ω s x := by
  intro S
  obtain ⟨M, hM, hU⟩ := U.moments
  let σ (z : Ω × SpaceTime) := regularizedCoeff η (u z.1 z.2.1 z.2.2)
  let c := (timeCut Ω T).indicator σ
  have hσ : Measurable[F.predictable] σ := by
    unfold σ regularizedCoeff
    exact (Real.continuous_sqrt.measurable.comp ((U.predictable.max measurable_const).add_const η)).sub_const _
  have hc : Measurable[F.predictable] c := hσ.indicator (F.predictable_timeCut T)
  have hcm := hc.mono F.predictable_le le_rfl
  have hcover (p : SpaceTime) :
      Integrable (fun ω => c (ω, p) ^ 2) P ∧ (∫ ω, c (ω, p) ^ 2 ∂P) ≤ 1 + M := by
    by_cases hp : p.1 ∈ Ioc 0 T
    · have he (ω : Ω) : c (ω, p) = σ (ω, p) :=
        indicator_of_mem (show (ω, p) ∈ timeCut Ω T from ⟨mem_univ _, hp, mem_univ _⟩) _
      have hle (ω : Ω) : c (ω, p) ^ 2 ≤ 1 + u ω p.1 p.2 ^ 2 := by
        rw [he]
        refine (regularizedCoeff_sq_le_abs hη _).trans ?_
        nlinarith [sq_abs (u ω p.1 p.2), sq_nonneg (|u ω p.1 p.2| - 1 / 2)]
      have hUi := (hU p.1 ⟨hp.1.le, hp.2⟩ p.2).1
      have hBi : Integrable (fun ω => 1 + u ω p.1 p.2 ^ 2) P := (integrable_const _).add hUi
      have hm : Measurable (fun ω => c (ω, p)) := hcm.comp (measurable_id.prodMk (measurable_const (a := p)))
      have hci := hBi.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle ω)
      refine ⟨hci, (integral_mono hci hBi hle).trans ?_⟩
      rw [integral_add (integrable_const _) hUi]
      simpa using (hU p.1 ⟨hp.1.le, hp.2⟩ p.2).2
    · have he (ω : Ω) : c (ω, p) = 0 :=
        indicator_of_notMem (show (ω, p) ∉ timeCut Ω T from fun h => hp h.2.1) _
      simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, by positivity⟩
  have hd := (F.predictable_driftConvolution b hb).mono F.predictable_le le_rfl
  have hu := U.predictable.mono F.predictable_le le_rfl
  have hS : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) :=
    (hu.sub ((measurable_heatFlow_pair hf).comp measurable_snd)).sub hd
  refine ⟨c, 1 + M, hc, by positivity, hcover, hS, fun _ => rfl, fun s hs x => ?_⟩
  obtain ⟨k, hk, he⟩ := U.mild s hs x
  refine ⟨k, fun z => ?_, ?_⟩
  · rw [hk]
    change convolutionKernel s x z.2 * σ z = convolutionKernel s x z.2 * c z
    by_cases hz : 0 < z.2.1 ∧ z.2.1 < s
    · have hz' : z ∈ timeCut Ω T := ⟨mem_univ _, ⟨hz.1, hz.2.le.trans hs.2⟩, mem_univ _⟩
      rw [show c z = σ z from indicator_of_mem hz' _]
    · simp [convolutionKernel, hz]
  · filter_upwards [he] with ω hω
    change _ = u ω s x - heatFlow f s x - driftConvolution b ω s x
    rw [hω]
    ring

/-- A moving family of spatial tests of an actual stochastic remainder
is represented by the time-averaged tested Walsh kernel. -/
theorem WhiteNoise.testedField_movingHeat_of_convolution (W : WhiteNoise F)
    {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    (hci : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hcb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ K)
    (S : Field Ω) (hS : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2))
    (hRep : ∀ s ∈ Icc a b, ∀ x, ∃ k : PredictableL2 F,
      (∀ z, k.val z = convolutionKernel s x z.2 * c z) ∧
      (W.walshIntegral.integral k : Ω → ℝ) =ᵐ[P] fun ω => S ω s x)
    (φ : ℝ≥0 → ℝ → ℝ) (hφ : Continuous (fun p : ℝ≥0 × ℝ => φ p.1 p.2))
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ t x, |φ t x| ≤ D x)
    {B : ℝ} (hB : ∀ t x, |φ t x| ≤ B)
    (g : PredictableL2 F)
    (hg : g.val = fun z => (∫ s in a..b, testedHeatKernel (φ s.toNNReal) s.toNNReal z.2) * c z) :
    (W.walshIntegral.integral g : Ω → ℝ) =ᵐ[P]
      fun ω => ∫ s in a..b, ∫ x, φ s.toNNReal x * S ω s x := by
  have hφC (t : ℝ≥0) : Continuous (φ t) := hφ.comp (continuous_const.prodMk continuous_id)
  have hφI (t : ℝ≥0) : Integrable (φ t) := hD.mono'
    (hφC t).aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφD t x))
  let G (s : ℝ) := PredictableL2.ofTestedHeat (φ s.toNNReal) (hφC _).measurable (hφI _) (hB _)
    s.toNNReal c hc hci hcb
  let U (s : ℝ) := W.walshIntegral.integral (G s)
  have hInt : W.walshIntegral.integral g = ∫ s in a..b, U s :=
    W.integral_walshMovingTestedHeat φ hφ hD hφD hB c hc hK hci hcb hab g hg
  have hUC : Continuous U :=
    (W.continuous_walshMovingTestedHeat φ hφ hD hφD hB c hc hK hci hcb).comp continuous_real_toNNReal
  let ν := volume.restrict (Ioc a b)
  have hUI : Integrable U ν := (hUC.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let R (p : ℝ × Ω) := ∫ x, φ p.1.toNNReal x * S p.2 p.1 x
  have hRm : Measurable R := by
    have hs : Measurable (fun z : (ℝ × Ω) × ℝ => z.1.1) := measurable_fst.fst
    have hx : Measurable (fun z : (ℝ × Ω) × ℝ => z.2) := measurable_snd
    have hΦ := hφ.measurable.comp ((continuous_real_toNNReal.measurable.comp hs).prodMk hx)
    have hU := hS.comp (measurable_fst.snd.prodMk (hs.prodMk hx))
    exact ((hΦ.mul hU).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hRep' : ∀ᵐ s ∂ν, (U s : Ω → ℝ) =ᵐ[P] fun ω => R (s, ω) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with s hs
    have hs₀ : 0 ≤ s := ha.le.trans hs.1.le
    choose k hk he using hRep s (Ioc_subset_Icc_self hs)
    have hSm : Measurable (uncurry (fun ω x => S ω s x)) :=
      hS.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have h := W.testedField_ae_eq_walshTestedHeat (hφC s.toNNReal) (hφI s.toNNReal)
      (hB s.toNNReal) hs₀ c hc hci hcb k hk hSm he
    simpa only [G, U, R, Real.coe_toNNReal _ hs₀] using h
  have h := coeFn_lpTwo_integral_of_representatives U hUI R hRm.aestronglyMeasurable hRep'
  rw [hInt, intervalIntegral.integral_of_le hab]
  simpa only [intervalIntegral.integral_of_le hab, ν, R] using h

/-- A deterministic restart relation lifts to the two endpoint pairings
of the actual stochastic convolution after a deterministic start. -/
theorem WhiteNoise.testedField_backward_of_convolution (W : WhiteNoise F)
    {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    (hci : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hcb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ K)
    (S : Field Ω) (hS : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2))
    (hRep : ∀ s ∈ Icc a b, ∀ x, ∃ k : PredictableL2 F,
      (∀ z, k.val z = convolutionKernel s x z.2 * c z) ∧
      (W.walshIntegral.integral k : Ω → ℝ) =ᵐ[P] fun ω => S ω s x)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (huI : Integrable u) (hvI : Integrable v)
    {Bu Bv : ℝ} (hBu : ∀ x, |u x| ≤ Bu) (hBv : ∀ x, |v x| ≤ Bv)
    (φ : ℝ≥0 → ℝ → ℝ) (hφ : Continuous (fun p : ℝ≥0 × ℝ => φ p.1 p.2))
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ t x, |φ t x| ≤ D x)
    {B : ℝ} (hB : ∀ t x, |φ t x| ≤ B)
    (k : PredictableL2 F) (J : SpaceTime → ℝ) (hk : k.val = fun z => J z.2 * c z)
    (hRestart : ∀ z : SpaceTime, testedHeatKernel v b z - testedHeatKernel u a z - J z =
      ∫ s in a..b, testedHeatKernel (φ s.toNNReal) s.toNNReal z) :
    ∀ᵐ ω ∂P, (∫ x, v x * S ω b x) - (∫ x, u x * S ω a x) =
      W.walshIntegral.integral k ω + ∫ s in a..b, ∫ x, φ s.toNNReal x * S ω s x := by
  have hTest (t : ℝ) (ht : t ∈ Icc a b) {q : ℝ → ℝ}
      (hq : Continuous q) (hqI : Integrable q) {Bq : ℝ} (hqB : ∀ x, |q x| ≤ Bq) :
      ∃ g : PredictableL2 F,
        (g.val = fun z => testedHeatKernel q t z.2 * c z) ∧
        (W.walshIntegral.integral g : Ω → ℝ) =ᵐ[P] fun ω => ∫ x, q x * S ω t x := by
    choose g hg he using hRep t ht
    have hSm : Measurable (uncurry (fun ω x => S ω t x)) :=
      hS.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact ⟨_, rfl, W.testedField_ae_eq_walshTestedHeat hq hqI hqB (ha.le.trans ht.1)
      c hc hci hcb g hg hSm he⟩
  obtain ⟨ga, hga, hea⟩ := hTest a ⟨le_rfl, hab⟩ hu huI hBu
  obtain ⟨gb, hgb, heb⟩ := hTest b ⟨hab, le_rfl⟩ hv hvI hBv
  let G : PredictableL2 F :=
    ⟨gb.val - ga.val - k.val, (gb.predictable.sub ga.predictable).sub k.predictable,
      (gb.squareIntegrable.sub ga.squareIntegrable).sub k.squareIntegrable⟩
  have hG : G.val = fun z => (∫ s in a..b, testedHeatKernel (φ s.toNNReal) s.toNNReal z.2) * c z := by
    funext z
    change gb.val z - ga.val z - k.val z = _
    rw [hgb, hga, hk, ← hRestart]
    ring
  let H : PredictableL2 F :=
    ⟨gb.val - ga.val, gb.predictable.sub ga.predictable, gb.squareIntegrable.sub ga.squareIntegrable⟩
  have hH : W.walshIntegral.integral H = W.walshIntegral.integral gb - W.walshIntegral.integral ga := by
    simpa [sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) gb ga H
      (ae_of_all _ fun z => by simp [H, sub_eq_add_neg])
  have hSplit : W.walshIntegral.integral H = W.walshIntegral.integral k + W.walshIntegral.integral G := by
    simpa only [one_smul] using W.walshIntegral.linear 1 1 k G H
      (ae_of_all _ fun z => by change gb.val z - ga.val z = 1 * k.val z + 1 * (gb.val z - ga.val z - k.val z); ring)
  have hEval := Lp.coeFn_sub (W.walshIntegral.integral gb) (W.walshIntegral.integral ga)
  have hAdd := Lp.coeFn_add (W.walshIntegral.integral k) (W.walshIntegral.integral G)
  rw [← hH] at hEval
  rw [← hSplit] at hAdd
  have hTime := W.testedField_movingHeat_of_convolution ha hab hK c hc hci hcb S hS hRep φ hφ hD hφD hB G hG
  filter_upwards [hea, heb, hTime, hEval, hAdd] with ω ha' hb' hG' hEval' hAdd'
  change W.walshIntegral.integral H ω =
    W.walshIntegral.integral gb ω - W.walshIntegral.integral ga ω at hEval'
  change W.walshIntegral.integral H ω = W.walshIntegral.integral k ω + W.walshIntegral.integral G ω at hAdd'
  rw [hb', ha'] at hEval'
  rw [hG'] at hAdd'
  exact hEval'.symm.trans hAdd'

end SBM

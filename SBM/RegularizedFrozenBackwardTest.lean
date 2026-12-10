import SBM.RegularizedMovingHeatTest
import SBM.RegularizedFrozenDeterministicCenter
import SBM.FrozenBackwardDeterministicPairing

open MeasureTheory Set Filter Function
open scoped NNReal

namespace SBM

open private PredictableL2.ofDeterministicWeight from SBM.WalshTestedHeat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Moving tests with a common spatial L¹ envelope can be integrated
against the actual regularized field over each finite observation slab. -/
theorem PrescribedRegularizedMildOn.integrable_moving_pairing_prod
    {η a t T : ℝ} (ha : 0 ≤ a) (htT : t ≤ T)
    {f : ℝ → ℝ} {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ p, |φ p| ≤ D p.2) :
    Integrable (fun z : Ω × (ℝ × ℝ) => φ z.2 * u z.1 z.2.1 z.2.2)
      (P.prod ((volume.restrict (Ioc a t)).prod volume)) := by
  let ν := volume.restrict (Ioc a t)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  obtain ⟨M, hM, hU⟩ := U.moments
  let H (z : Ω × (ℝ × ℝ)) := φ z.2 * u z.1 z.2.1 z.2.2
  have hm : Measurable H := (hφ.comp measurable_snd).mul (U.predictable.mono F.predictable_le le_rfl)
  have hBound (p : ℝ × ℝ) (hp : p.1 ∈ Ioc a t) :
      Integrable (fun ω => H (ω, p)) P ∧ (∫ ω, ‖H (ω, p)‖ ∂P) ≤ (1 + M) * D p.2 := by
    have hu := hU p.1 ⟨ha.trans hp.1.le, hp.2.trans htT⟩ p.2
    have hSup : Integrable (fun ω => D p.2 * (1 + u ω p.1 p.2 ^ 2)) P :=
      ((integrable_const _).add hu.1).const_mul _
    have hP (ω : Ω) : ‖H (ω, p)‖ ≤ D p.2 * (1 + u ω p.1 p.2 ^ 2) := by
      rw [show H (ω, p) = φ p * u ω p.1 p.2 from rfl, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      apply mul_le_mul (hφD p) _ (abs_nonneg _) ((abs_nonneg _).trans (hφD p))
      nlinarith only [sq_nonneg (|u ω p.1 p.2| - 1 / 2), sq_abs (u ω p.1 p.2)]
    have hi := hSup.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ hP)
    refine ⟨hi, (integral_mono hi.norm hSup hP).trans ?_⟩
    rw [integral_const_mul, integral_add (integrable_const _) hu.1, integral_const,
      measureReal_univ_eq_one, one_smul, mul_comm (1 + M)]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hu.2 _) ((abs_nonneg _).trans (hφD p))
  have hTime : ∀ᵐ p : ℝ × ℝ ∂ν.prod volume, p.1 ∈ Ioc a t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hInt : Integrable H (P.prod (ν.prod volume)) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨hTime.mono fun p hp => (hBound p hp).1, ?_⟩
    have hi : Integrable (fun p : ℝ × ℝ => (1 + M) * D p.2) (ν.prod volume) := by
      simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod (hD.const_mul (1 + M))
    apply hi.mono' (hm.comp measurable_swap).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hTime] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hBound p hp).2
  exact hInt

theorem PrescribedRegularizedMildOn.integrable_moving_pairing
    {η a t T : ℝ} (ha : 0 ≤ a) (htT : t ≤ T)
    {f : ℝ → ℝ} {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ p, |φ p| ≤ D p.2) :
    ∀ᵐ ω ∂P, Integrable (fun z : ℝ × ℝ => φ z * u ω z.1 z.2)
      ((volume.restrict (Ioc a t)).prod volume) :=
  (U.integrable_moving_pairing_prod ha htT hφ hD hφD).prod_right_ae

set_option maxHeartbeats 1100000 in
/-- The backward-tested identity for the actual prescribed regularized
field after freezing its forcing. Both the free heat and the retained
Duhamel center contribute their exact deterministic backward pairing. -/
theorem PrescribedRegularizedMildOn.exists_frozen_backward_test
    {η a t T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t) (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreeze : ∀ ω r x, a < r → b ω r x = 0)
    {ψ₀ ψ₁ : ℝ → ℝ} (hψ₀ : Continuous ψ₀) (hψ₁ : Continuous ψ₁)
    (hψ₀I : Integrable ψ₀) (hψ₁I : Integrable ψ₁)
    {B₀ B₁ : ℝ} (hB₀ : ∀ x, |ψ₀ x| ≤ B₀) (hB₁ : ∀ x, |ψ₁ x| ≤ B₁)
    (φ : ℝ≥0 → ℝ → ℝ) (hφ : Continuous (fun p : ℝ≥0 × ℝ => φ p.1 p.2))
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ s x, |φ s x| ≤ D x)
    {B : ℝ} (hB : ∀ s x, |φ s x| ≤ B)
    (J : SpaceTime → ℝ) (hJ : Measurable J)
    (hJ₀ : ∀ p, p.1 ≤ 0 → J p = 0)
    (hJt : ∀ p, J p ≠ 0 → p.1 ≤ T) (hJi : Integrable (fun p => J p ^ 2) intensity)
    (hKernel : ∀ p, testedHeatKernel ψ₁ t p - testedHeatKernel ψ₀ a p - J p =
      ∫ s in a..t, testedHeatKernel (φ s.toNNReal) s.toNNReal p)
    (hRestart : ∀ x, heatFlow ψ₁ (t - a) x - ψ₀ x =
      ∫ s in a..t, heatFlow (φ s.toNNReal) (s - a) x) :
    ∃ k : PredictableL2 F,
      (k.val = fun z => J z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)) ∧
      ∀ᵐ ω ∂P, (∫ x, ψ₁ x * u ω t x) - (∫ x, ψ₀ x * u ω a x) =
        W.walshIntegral.integral k ω + ∫ s in a..t, ∫ x, φ s.toNNReal x * u ω s x := by
  obtain ⟨c, K, hc, hK, hcMom, hSm, hCut, hRep⟩ :=
    U.exists_centered_convolution_inputs hη hf hb
  let d (ω : Ω) (s x : ℝ) := heatFlow f s x + driftConvolution b ω s x
  let S (ω : Ω) (s x : ℝ) := u ω s x - heatFlow f s x - driftConvolution b ω s x
  let k := PredictableL2.ofDeterministicWeight hJ hJ₀ hJi c hc
    (fun p => (hcMom p).1) (fun p => (hcMom p).2)
  have hVal : k.val = fun z => J z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2) := by
    funext z
    change J z.2 * c z = _
    by_cases hz : J z.2 = 0
    · simp [hz]
    · have hpos : 0 < z.2.1 := lt_of_not_ge fun hn => hz (hJ₀ z.2 hn)
      rw [hCut, indicator_of_mem]
      exact ⟨mem_univ _, ⟨hpos, hJt z.2 hz⟩, mem_univ _⟩
  have hS := W.testedField_backward_of_convolution ha hat hK c hc
    (fun p => (hcMom p).1) (fun p => (hcMom p).2) S hSm
    (fun s hs x => hRep s ⟨ha.trans_le hs.1, hs.2.trans htT⟩ x)
    hψ₀ hψ₁ hψ₀I hψ₁I hB₀ hB₁ φ hφ hD hφD hB k J rfl hKernel
  have hd := deterministic_center_after_freeze ha hf hfI b hb hbI hFreeze
  have hdm := (F.predictable_driftConvolution b hb).mono F.predictable_le le_rfl
  have hφm : Measurable (fun p : ℝ × ℝ => φ p.1.toNNReal p.2) :=
    hφ.measurable.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hTime := U.integrable_moving_pairing ha.le htT hφm hD
    (fun p => hφD p.1.toNNReal p.2)
  have hEnd₀ := (U.test_integrable ⟨ha.le, hat.trans htT⟩ hψ₀.measurable hψ₀I).1
  have hEnd₁ := (U.test_integrable ⟨ha.le.trans hat, htT⟩ hψ₁.measurable hψ₁I).1
  refine ⟨k, hVal, ?_⟩
  filter_upwards [hS, hd, hEnd₀, hEnd₁, hTime] with ω hNoise hDet hi₀ hi₁ hUi
  change Integrable (d ω a) ∧ ∀ s ≥ a, ∀ x, d ω s x = heatFlow (d ω a) (s - a) x at hDet
  have hD₀m : Measurable (d ω a) :=
    ((measurable_heatFlow_pair hf).comp (measurable_const.prodMk measurable_id)).add
      (hdm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hDetEq := frozenBackward_pairing_restart hD₀m hDet.1 hψ₀.measurable hψ₁.measurable hB₁ hat
    hφm (fun p => hB p.1.toNNReal p.2) hRestart
  dsimp only at hDetEq
  have hEndD {s : ℝ} (hs : a ≤ s) {ψ : ℝ → ℝ} (hψ : Measurable ψ) {L : ℝ}
      (hL : ∀ x, |ψ x| ≤ L) : Integrable (fun x => ψ x * d ω s x) := by
    simp_rw [hDet.2 s hs]
    exact integrable_testedFreeHeat hDet.1 hψ hL _
  have hSplit {s : ℝ} (hs : a ≤ s) {ψ : ℝ → ℝ} (hψ : Measurable ψ) {L : ℝ}
      (hL : ∀ x, |ψ x| ≤ L) (hi : Integrable (fun x => ψ x * u ω s x)) :
      (∫ x, ψ x * S ω s x) = (∫ x, ψ x * u ω s x) - ∫ x, ψ x * d ω s x := by
    change _ = _
    have hEq : (fun x => ψ x * S ω s x) = fun x => ψ x * u ω s x - ψ x * d ω s x := by
      funext x
      unfold S d
      ring
    rw [hEq, integral_sub hi (hEndD hs hψ hL)]
  let ν := volume.restrict (Ioc a t)
  let H (z : ℝ × ℝ) := φ z.1.toNNReal z.2 * heatFlow (d ω a) (z.1 - a) z.2
  have hm : Measurable H := hφm.mul ((measurable_heatFlow_pair hD₀m).comp
    ((measurable_fst.sub_const a).prodMk measurable_snd))
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hHi : Integrable H (ν.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun s =>
      integrable_testedFreeHeat hDet.1 (hφm.comp (measurable_const.prodMk measurable_id))
        (hB s.toNNReal) (s - a), ?_⟩
    have hB₀' : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
    have hb : ∀ s : ℝ,
        (∫ x, ‖H (s, x)‖) ≤ B * ∫ x, |d ω a x| := by
      intro s
      have hFs := integrable_heatFlow_L1 hDet.1 (s - a)
      have hHs := integrable_testedFreeHeat hDet.1
        (hφm.comp (measurable_const.prodMk measurable_id)) (hB s.toNNReal) (s - a)
      have h₁ := integral_mono hHs.norm (hFs.abs.const_mul B) (fun x => by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB s.toNNReal x) (abs_nonneg _))
      rw [integral_const_mul] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (integral_abs_heatFlow_le hDet.1 (s - a)) hB₀')
    apply (integrable_const (B * ∫ x, |d ω a x|)).mono'
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact ae_of_all _ fun s => (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le (hb s)
  have hDi : Integrable (fun z : ℝ × ℝ => φ z.1.toNNReal z.2 * d ω z.1 z.2) (ν.prod volume) := by
    apply hHi.congr
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono fun z hz => by
      simp only [H, hDet.2 z.1 hz.1.le]
  have hTimeEq : (∫ s in a..t, ∫ x, φ s.toNNReal x * S ω s x) =
      (∫ s in a..t, ∫ x, φ s.toNNReal x * u ω s x) -
      ∫ s in a..t, ∫ x, φ s.toNNReal x * d ω s x := by
    simp only [intervalIntegral.integral_of_le hat]
    rw [← integral_sub hUi.integral_prod_left hDi.integral_prod_left]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a t) measurableSet_Ioc,
      hUi.prod_right_ae] with s hs hi
    exact hSplit hs.1.le (hφm.comp (measurable_const.prodMk measurable_id)) (hB s.toNNReal) hi
  have hDetEq' : (∫ x, ψ₁ x * d ω t x) - (∫ x, ψ₀ x * d ω a x) =
      ∫ s in a..t, ∫ x, φ s.toNNReal x * d ω s x := by
    simp_rw [hDet.2 t hat]
    rw [hDetEq, intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a t) measurableSet_Ioc] with s hs
    simp only [hDet.2 s hs.1.le]
  rw [hSplit hat hψ₁.measurable hB₁ hi₁, hSplit le_rfl hψ₀.measurable hB₀ hi₀, hTimeEq] at hNoise
  linarith

end SBM

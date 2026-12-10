import SBM.RegularizedFrozenBackwardTest
import SBM.MovingTestedDriftConvolution

open MeasureTheory Set Filter Function
open scoped NNReal

namespace SBM

open private PredictableL2.ofDeterministicWeight from SBM.WalshTestedHeat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2400000 in
/-- The actual regularized field tested against a moving backward
family has both the Walsh term and the deterministic source term
with the same test multiplier on space-time. -/
theorem PrescribedRegularizedMildOn.exists_forced_backward_test
    {η a t T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t) (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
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
        W.walshIntegral.integral k ω + (∫ p, J p * b ω p.1 p.2 ∂intensity) +
          ∫ s in a..t, ∫ x, φ s.toNNReal x * u ω s x := by
  obtain ⟨c, K, hc, hK, hcMom, hSm, hCut, hRep⟩ :=
    U.exists_centered_convolution_inputs hη hf hb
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
  have hφm : Measurable (fun p : ℝ × ℝ => φ p.1.toNNReal p.2) :=
    hφ.measurable.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hφs (s : ℝ) : Measurable (φ s.toNNReal) :=
    hφm.comp (measurable_const.prodMk measurable_id)
  have hTime := U.integrable_moving_pairing ha.le htT hφm hD
    (fun p => hφD p.1.toNNReal p.2)
  have hEnd₀ := (U.test_integrable ⟨ha.le, hat.trans htT⟩ hψ₀.measurable hψ₀I).1
  have hEnd₁ := (U.test_integrable ⟨ha.le.trans hat, htT⟩ hψ₁.measurable hψ₁I).1
  let F₀ := heatFlow f a
  have hF₀m : Measurable F₀ :=
    (measurable_heatFlow_pair hf).comp (measurable_const.prodMk measurable_id)
  have hF₀I : Integrable F₀ := integrable_heatFlow_L1 hfI a
  have hFree (s : ℝ) (hs : a ≤ s) : heatFlow F₀ (s - a) = heatFlow f s := by
    rcases hs.eq_or_lt with rfl | hs
    · funext x
      rw [sub_self]
      simp [heatFlow, F₀]
    · funext x
      change heatFlow (heatFlow f a) (s - a) x = _
      rw [heatFlow_semigroup_integrable hfI hf (sub_pos.mpr hs) ha, sub_add_cancel]
  have hFreeEq : (∫ x, ψ₁ x * heatFlow f t x) - (∫ x, ψ₀ x * heatFlow f a x) =
        ∫ s in a..t, ∫ x, φ s.toNNReal x * heatFlow f s x := by
    have he := frozenBackward_pairing_restart hF₀m hF₀I hψ₀.measurable hψ₁.measurable hB₁ hat
      hφm (fun p => hB p.1.toNNReal p.2) hRestart
    rw [hFree t hat] at he
    rw [he, intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a t) measurableSet_Ioc] with s hq
    rw [hFree s hq.1.le]
  let ν := (volume : Measure ℝ).restrict (Ioc a t)
  letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hF (s : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) {L : ℝ}
      (hL : ∀ x, |ψ x| ≤ L) : Integrable (fun x => ψ x * heatFlow f s x) :=
    integrable_testedFreeHeat hfI hψ hL s
  have hFI : Integrable (fun p : ℝ × ℝ => φ p.1.toNNReal p.2 * heatFlow f p.1 p.2) (ν.prod volume) := by
    have hm := hφm.mul (measurable_heatFlow_pair hf)
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun s => hF s (ψ := φ s.toNNReal) (hφs s) (hB s.toNNReal), ?_⟩
    apply (integrable_const (B * ∫ x, |f x|)).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnorm := integral_mono (hF s (ψ := φ s.toNNReal) (hφs s) (hB s.toNNReal)).norm
        ((integrable_heatFlow_L1 hfI s).abs.const_mul B) (fun x => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hB _ x) (abs_nonneg _))
      rw [integral_const_mul] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left (integral_abs_heatFlow_le hfI s)
        ((abs_nonneg _).trans (hB 0 0)))
  refine ⟨k, hVal, ?_⟩
  filter_upwards [hS, hbI.prod_right_ae, hEnd₀, hEnd₁, hTime] with ω hNoise hbi hi₀ hi₁ hUi
  let q (p : SpaceTime) := b ω p.1 p.2
  have hqm : Measurable q :=
    (hb.mono F.predictable_le le_rfl).comp (measurable_const.prodMk measurable_id)
  have hDrift := testedDriftConvolution_moving_identity ha.le hat
    hψ₀.measurable hψ₁.measurable hB₀ hB₁ φ hφ.measurable hB J hKernel hqm hbi
  have hQ (s : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) {L : ℝ}
      (hL : ∀ x, |ψ x| ≤ L) : Integrable (fun x => ψ x * driftConvolution b ω s x) :=
    integrable_testedDriftConvolution hψ hL s hqm hbi
  have hSplit {s : ℝ} {ψ : ℝ → ℝ} (hψ : Measurable ψ) {L : ℝ}
      (hL : ∀ x, |ψ x| ≤ L) (hi : Integrable (fun x => ψ x * u ω s x)) :
      (∫ x, ψ x * S ω s x) = (∫ x, ψ x * u ω s x) -
        (∫ x, ψ x * heatFlow f s x) - ∫ x, ψ x * driftConvolution b ω s x := by
    have he (x : ℝ) : ψ x * S ω s x =
        (ψ x * u ω s x - ψ x * heatFlow f s x) - ψ x * driftConvolution b ω s x := by
      unfold S
      ring
    simp_rw [he]
    have hsub : Integrable (fun x => ψ x * u ω s x - ψ x * heatFlow f s x) :=
      hi.sub (hF s hψ hL)
    calc
      _ = (∫ x, ψ x * u ω s x - ψ x * heatFlow f s x) -
          ∫ x, ψ x * driftConvolution b ω s x := integral_sub hsub (hQ s hψ hL)
      _ = _ := by rw [integral_sub hi (hF s hψ hL)]
  have hTimeEq : (∫ s in a..t, ∫ x, φ s.toNNReal x * S ω s x) =
      ((∫ s in a..t, ∫ x, φ s.toNNReal x * u ω s x) -
      (∫ s in a..t, ∫ x, φ s.toNNReal x * heatFlow f s x)) -
        ∫ s in a..t, ∫ x, φ s.toNNReal x * driftConvolution b ω s x := by
    rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    have hUi' : Integrable (fun s => ∫ x, φ s.toNNReal x * u ω s x) ν := hUi.integral_prod_left
    have hFi' : Integrable (fun s => ∫ x, φ s.toNNReal x * heatFlow f s x) ν := hFI.integral_prod_left
    have hDi' : Integrable (fun s => ∫ x, φ s.toNNReal x * driftConvolution b ω s x) ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hDrift.1
    let U' (s : ℝ) := ∫ x, φ s.toNNReal x * u ω s x
    let F' (s : ℝ) := ∫ x, φ s.toNNReal x * heatFlow f s x
    let D' (s : ℝ) := ∫ x, φ s.toNNReal x * driftConvolution b ω s x
    change _ = ((∫ s, U' s ∂ν) - ∫ s, F' s ∂ν) - ∫ s, D' s ∂ν
    calc
      _ = ∫ s, (U' s - F' s) - D' s ∂ν := by
        apply integral_congr_ae
        filter_upwards [hUi.prod_right_ae] with s hi
        exact hSplit (hφs s) (hB _) hi
      _ = (∫ s, U' s - F' s ∂ν) - ∫ s, D' s ∂ν := integral_sub (hUi'.sub hFi') hDi'
      _ = _ := congrArg (fun q => q - ∫ s, D' s ∂ν) (integral_sub hUi' hFi')
  rw [hSplit hψ₁.measurable hB₁ hi₁, hSplit hψ₀.measurable hB₀ hi₀, hTimeEq] at hNoise
  have hDriftEq := hDrift.2
  change (∫ x, ψ₁ x * driftConvolution b ω t x) - (∫ x, ψ₀ x * driftConvolution b ω a x) =
    (∫ p, J p * b ω p.1 p.2 ∂intensity) + ∫ s in a..t, ∫ x, φ s.toNNReal x * driftConvolution b ω s x at hDriftEq
  linarith only [hNoise, hFreeEq, hDriftEq]

end SBM

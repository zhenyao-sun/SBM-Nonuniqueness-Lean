import SBM.DelayedConvolution
import SBM.RegularizedDrift
import SBM.WalshMartingale

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private theorem ae_prod_of_ae_section {q : Ω × SpaceTime → Prop}
    (hm : MeasurableSet {z | q z}) (h : ∀ p : SpaceTime, ∀ᵐ ω ∂P, q (ω, p)) :
    ∀ᵐ z ∂noiseProductMeasure P, q z :=
  (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr (Eventually.of_forall h))

/-- The regularized Walsh contraction only needs past agreement almost
surely at each deterministic time and point. -/
theorem WhiteNoise.integral_sq_sub_regularizedConvolution_after_ae_le
    (W : WhiteNoise F) {η : ℝ} (hη : 0 < η) (u v : Field Ω) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (x : ℝ) (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (hh : h.val = regularizedConvolutionIntegrand η v t x)
    (hsame : ∀ p : SpaceTime, p.1 ≤ a → (fun ω => u ω p.1 p.2) =ᵐ[P] fun ω => v ω p.1 p.2)
    (hm : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2))
    {M : ℝ} (hi : ∀ p : SpaceTime, Integrable (fun ω => (u ω p.1 p.2 - v ω p.1 p.2) ^ 2) P)
    (hb : ∀ p : SpaceTime, p.1 ≤ t → (∫ ω, (u ω p.1 p.2 - v ω p.1 p.2) ^ 2 ∂P) ≤ M) :
    (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) ≤
      ((2 * Real.sqrt η)⁻¹ ^ 2 * (Real.sqrt (t - a) / Real.sqrt Real.pi)) * M := by
  let E (z : Ω × SpaceTime) := u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2
  have hmE : Measurable E := hm
  have hzero : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≤ a → E z = 0 := by
    apply ae_prod_of_ae_section
    · have heQ : {z : Ω × SpaceTime | z.2.1 ≤ a → E z = 0} =
          {z | z.2.1 ≤ a}ᶜ ∪ {z | E z = 0} := by
        ext z
        simp [imp_iff_not_or]
      rw [heQ]
      exact (measurableSet_le measurable_snd.fst measurable_const).compl.union
        (measurableSet_eq_fun hmE measurable_const)
    · intro p
      by_cases hp : p.1 ≤ a
      · exact (hsame p hp).mono fun ω hω _ => sub_eq_zero.mpr hω
      · exact Eventually.of_forall fun _ h => (hp h).elim
  have heq : (fun z : Ω × SpaceTime => convolutionKernel t x z.2 ^ 2 * E z ^ 2) =ᵐ[noiseProductMeasure P]
      fun z => delayedConvolutionKernel a t x z.2 ^ 2 * E z ^ 2 := by
    filter_upwards [hzero] with z hz
    by_cases htime : a < z.2.1
    · simp [delayedConvolutionKernel, htime]
    · simp [delayedConvolutionKernel, htime, hz (le_of_not_gt htime)]
  let D (z : Ω × SpaceTime) := if z.2.1 ≤ t then E z ^ 2 else 0
  have hmD : Measurable D := Measurable.ite (measurableSet_le measurable_snd.fst measurable_const)
    (hmE.pow_const 2) measurable_const
  have hM : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (hb (0, 0) (ha.trans hat))
  have hcut : (fun z : Ω × SpaceTime => delayedConvolutionKernel a t x z.2 ^ 2 * E z ^ 2) =
      fun z => delayedConvolutionKernel a t x z.2 ^ 2 * D z := by
    funext z
    by_cases hz : z.2.1 ≤ t
    · simp only [D, if_pos hz]
    · have htime : ¬ (0 < z.2.1 ∧ z.2.1 < t) := fun h => hz h.2.le
      simp [D, hz, delayedConvolutionKernel, convolutionKernel, htime]
  obtain ⟨hwi, hwb⟩ := integral_noise_weight_mul_le (P := P) (fun p => delayedConvolutionKernel a t x p ^ 2)
    ((measurable_delayedConvolutionKernel a t x).pow_const 2) (fun _ => sq_nonneg _)
    (integrable_sq_delayedConvolutionKernel (ha.trans hat) a x) D hmD
    (fun z => by dsimp [D]; split <;> positivity) (M := M)
    (fun p => by
      by_cases hp : p.1 ≤ t
      · simpa only [D, E, if_pos hp] using hi p
      · simpa only [D, if_neg hp] using integrable_zero Ω ℝ P)
    (fun p => by
      by_cases hp : p.1 ≤ t
      · simpa only [D, E, if_pos hp] using hb p hp
      · simpa only [D, if_neg hp, integral_zero] using hM)
  rw [← hcut] at hwi hwb
  calc
    _ ≤ (2 * Real.sqrt η)⁻¹ ^ 2 *
        ∫ z, convolutionKernel t x z.2 ^ 2 * E z ^ 2 ∂noiseProductMeasure P :=
      W.integral_sq_sub_regularizedConvolution hη u v t x g h hg hh (hwi.congr heq.symm)
    _ ≤ (2 * Real.sqrt η)⁻¹ ^ 2 *
        (M * ∫ p, delayedConvolutionKernel a t x p ^ 2 ∂intensity) :=
      mul_le_mul_of_nonneg_left ((integral_congr_ae heq).le.trans hwb) (sq_nonneg _)
    _ = _ := by rw [integral_sq_delayedConvolutionKernel ha hat]; ring

/-- A predictable source that vanishes almost surely at every site in
the past contributes only its delayed heat convolution. -/
theorem driftConvolution_eq_after_of_ae_zero (D : Field Ω) {a : ℝ}
    (hD : Measurable (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    (hzero : ∀ p : SpaceTime, p.1 ≤ a → (fun ω => D ω p.1 p.2) =ᵐ[P] 0)
    (t x : ℝ) :
    ∀ᵐ ω ∂P, driftConvolution D ω t x = driftConvolutionAfter D a ω t x := by
  have hvan : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≤ a → D z.1 z.2.1 z.2.2 = 0 := by
    apply ae_prod_of_ae_section
    · have he : {z : Ω × SpaceTime | z.2.1 ≤ a → D z.1 z.2.1 z.2.2 = 0} =
          {z | z.2.1 ≤ a}ᶜ ∪ {z | D z.1 z.2.1 z.2.2 = 0} := by
        ext z
        simp [imp_iff_not_or]
      rw [he]
      exact (measurableSet_le measurable_snd.fst measurable_const).compl.union
        (measurableSet_eq_fun hD measurable_const)
    · intro p
      by_cases hp : p.1 ≤ a
      · exact (hzero p hp).mono fun ω hω _ => hω
      · exact Eventually.of_forall fun _ h => (hp h).elim
  filter_upwards [Measure.ae_ae_of_ae_prod hvan] with ω hω
  apply integral_congr_ae
  filter_upwards [hω] with p hp
  by_cases h : a < p.1
  · simp [delayedConvolutionKernel, h]
  · simp [delayedConvolutionKernel, h, hp (le_of_not_gt h)]

/-- The drift moment bound only needs source moments at times through
the terminal time of its convolution. -/
theorem StochasticBasis.driftConvolutionAfter_sq_bound_of_local (F : StochasticBasis Ω P)
    (D : Field Ω) (hD : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    {a t M : ℝ} (ha : 0 ≤ a) (hat : a < t) (x : ℝ) (hM : 0 ≤ M)
    (hsq : ∀ p : SpaceTime, p.1 ≤ t → Integrable (fun ω => D ω p.1 p.2 ^ 2) P ∧
      (∫ ω, D ω p.1 p.2 ^ 2 ∂P) ≤ M) :
    Integrable (fun ω => driftConvolutionAfter D a ω t x ^ 2) P ∧
      (∫ ω, driftConvolutionAfter D a ω t x ^ 2 ∂P) ≤ (t - a) ^ 2 * M := by
  let D' : Field Ω := fun ω r y => if r ∈ Ioc 0 t then D ω r y else 0
  have hD' : Measurable[F.predictable] (fun z : Ω × SpaceTime => D' z.1 z.2.1 z.2.2) := by
    have hcut : MeasurableSet[F.predictable] {z : Ω × SpaceTime | z.2.1 ∈ Ioc 0 t} := by
      convert F.predictable_timeCut t using 1
      ext z
      simp [timeCut]
    exact Measurable.ite hcut hD measurable_const
  have hsq' (p : SpaceTime) : Integrable (fun ω => D' ω p.1 p.2 ^ 2) P ∧
      (∫ ω, D' ω p.1 p.2 ^ 2 ∂P) ≤ M := by
    by_cases hp : p.1 ∈ Ioc 0 t
    · simpa only [D', if_pos hp] using hsq p hp.2
    · simp only [D', if_neg hp, zero_pow (by decide : 2 ≠ 0), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, hM⟩
  have heq (ω : Ω) : driftConvolutionAfter D' a ω t x = driftConvolutionAfter D a ω t x := by
    apply integral_congr_ae
    apply ae_of_all
    intro p
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · have hp' : p.1 ∈ Ioc 0 t := ⟨hp.1, hp.2.le⟩
      simp only [D', if_pos hp']
    · simp [delayedConvolutionKernel, convolutionKernel, hp]
  simpa only [heq] using F.driftConvolutionAfter_sq_bound D' hD'
    (fun p => (hsq' p).1) (fun p => (hsq' p).2) ha hat x

end SBM

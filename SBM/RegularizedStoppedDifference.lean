import SBM.RegularizedCausalBounds
import SBM.RegularizedStoppedMild

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The regularized field difference before a stop satisfies the same
small-slab mean-square bound as the unrestricted equation. The fields
in this statement have already been set to zero after the stop. -/
theorem WhiteNoise.integral_sq_sub_stoppedControlled_le
    (W : WhiteNoise F) {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F)
    (b : Field Ω) (hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hba : ∀ ω t x, |b ω t x| ≤ B)
    (u v : BoundedPredictableField F) (τ : Ω → ℝ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (x : ℝ)
    (hbefore : ∀ p : SpaceTime, p.1 ≤ a →
      (fun ω => u.val ω p.1 p.2) =ᵐ[P] fun ω => v.val ω p.1 p.2)
    (hafter : ∀ ω, τ ω < t → u.val ω t x = v.val ω t x)
    (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u.val t x)
    (hh : h.val = regularizedConvolutionIntegrand η v.val t x)
    (hu : ∀ᵐ ω ∂P, t ≤ τ ω → u.val ω t x = d.val ω t x + W.walshIntegral.integral g ω +
      driftConvolution (regularizedDriftSource η b u.val) ω t x)
    (hv : ∀ᵐ ω ∂P, t ≤ τ ω → v.val ω t x = d.val ω t x + W.walshIntegral.integral h ω +
      driftConvolution (regularizedDriftSource η b v.val) ω t x)
    {M : ℝ} (hM : ∀ p : SpaceTime, p.1 ≤ t → (∫ ω, (u.val ω p.1 p.2 - v.val ω p.1 p.2) ^ 2 ∂P) ≤ M) :
    (∫ ω, (u.val ω t x - v.val ω t x) ^ 2 ∂P) ≤
      2 * (((2 * Real.sqrt η)⁻¹ ^ 2 * (Real.sqrt (t - a) / Real.sqrt Real.pi)) +
        (t - a) ^ 2 * (B * (2 * Real.sqrt η)⁻¹) ^ 2) * M := by
  let K := (2 * Real.sqrt η)⁻¹
  let C := (B * K) ^ 2
  let D₁ := regularizedDriftSource η b u.val
  let D₂ := regularizedDriftSource η b v.val
  let D : Field Ω := fun ω r y => D₁ ω r y - D₂ ω r y
  have hK : 0 ≤ K := by unfold K; positivity
  have hm₁ := predictable_regularizedDriftSource η b u.val hbm u.predictable
  have hm₂ := predictable_regularizedDriftSource η b v.val hbm v.predictable
  have hm : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2) := hm₁.sub hm₂
  have hi (p : SpaceTime) : Integrable (fun ω => (u.val ω p.1 p.2 - v.val ω p.1 p.2) ^ 2) P :=
    ((u.squareIntegrable p).sub (v.squareIntegrable p)).integrable_sq
  have hd_bound (z : Ω × SpaceTime) :
      D z.1 z.2.1 z.2.2 ^ 2 ≤ C * (u.val z.1 z.2.1 z.2.2 - v.val z.1 z.2.1 z.2.2) ^ 2 := by
    have hpoint := abs_regularizedDriftSource_sub_le hη hB (hba z.1 z.2.1 z.2.2)
      (u := u.val z.1 z.2.1 z.2.2) (v := v.val z.1 z.2.1 z.2.2)
    change (b z.1 z.2.1 z.2.2 * regularizedCoeff η (u.val z.1 z.2.1 z.2.2) -
      b z.1 z.2.1 z.2.2 * regularizedCoeff η (v.val z.1 z.2.1 z.2.2)) ^ 2 ≤ _
    simp only [C, ← mul_pow]
    exact sq_le_sq.mpr (by rwa [abs_mul, abs_of_nonneg (mul_nonneg hB hK)])
  have hDb (p : SpaceTime) (hp : p.1 ≤ t) : Integrable (fun ω => D ω p.1 p.2 ^ 2) P ∧
      (∫ ω, D ω p.1 p.2 ^ 2 ∂P) ≤ C * M := by
    have hmeas : Measurable (fun ω => D ω p.1 p.2) :=
      (hm.mono F.predictable_le le_rfl).comp (measurable_id.prodMk measurable_const)
    have hDint := ((hi p).const_mul C).mono' (hmeas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hd_bound (ω, p))
    refine ⟨hDint, (integral_mono hDint ((hi p).const_mul C) (fun ω => hd_bound (ω, p))).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM p hp) (sq_nonneg _)
  have hMn : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (hM (0, 0) (ha.trans hat.le))
  have hE := F.driftConvolutionAfter_sq_bound_of_local D hm ha hat x (mul_nonneg (sq_nonneg _) hMn) hDb
  have hDrift := driftConvolution_eq_after_of_ae_zero D (hm.mono F.predictable_le le_rfl)
    (fun p hp => (hbefore p hp).mono fun ω hω => by
      change u.val ω p.1 p.2 = v.val ω p.1 p.2 at hω
      simp [D, D₁, D₂, regularizedDriftSource, hω]) t x
  obtain ⟨M₁, hM₁⟩ := regularizedDriftSource_bound hη b u hbm hB hba
  obtain ⟨M₂, hM₂⟩ := regularizedDriftSource_bound hη b v hbm hB hba
  have hDriftSub : ∀ᵐ ω ∂P, driftConvolution D₁ ω t x - driftConvolution D₂ ω t x =
      driftConvolutionAfter D a ω t x := by
    filter_upwards [hDrift,
      ae_integrable_convolutionSource D₁ (hm₁.mono F.predictable_le le_rfl)
        (fun p => (hM₁ p).1) (fun p => (hM₁ p).2) t x,
      ae_integrable_convolutionSource D₂ (hm₂.mono F.predictable_le le_rfl)
        (fun p => (hM₂ p).1) (fun p => (hM₂ p).2) t x] with ω hd hi₁ hi₂
    change driftConvolution D ω t x = _ at hd
    rw [← hd]
    unfold driftConvolution
    rw [← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => (mul_sub (convolutionKernel t x p) _ _).symm
  let N (ω : Ω) := W.walshIntegral.integral g ω - W.walshIntegral.integral h ω
  let A (ω : Ω) := driftConvolutionAfter D a ω t x
  have hNi : Integrable (fun ω => N ω ^ 2) P :=
    ((Lp.memLp (W.walshIntegral.integral g)).sub (Lp.memLp (W.walshIntegral.integral h))).integrable_sq
  have hNb := W.integral_sq_sub_regularizedConvolution_after_ae_le hη u.val v.val ha hat.le x g h hg hh
    hbefore ((u.predictable.sub v.predictable).mono F.predictable_le le_rfl) hi hM
  have hpoint : ∀ᵐ ω ∂P, (u.val ω t x - v.val ω t x) ^ 2 ≤ 2 * N ω ^ 2 + 2 * A ω ^ 2 := by
    filter_upwards [hu, hv, hDriftSub] with ω huω hvω hd
    by_cases hτ : t ≤ τ ω
    · have hdiff : u.val ω t x - v.val ω t x = N ω + A ω := by
        change driftConvolution D₁ ω t x - driftConvolution D₂ ω t x = A ω at hd
        rw [← hd, huω hτ, hvω hτ]
        unfold N D₁ D₂
        ring
      rw [hdiff]
      nlinarith [sq_nonneg (N ω - A ω)]
    · simp only [hafter ω (lt_of_not_ge hτ), sub_self, zero_pow (by decide : 2 ≠ 0)]
      positivity
  calc
    _ ≤ ∫ ω, (2 * N ω ^ 2 + 2 * A ω ^ 2) ∂P :=
      integral_mono_ae (hi (t, x)) ((hNi.const_mul 2).add (hE.1.const_mul 2)) hpoint
    _ = 2 * (∫ ω, N ω ^ 2 ∂P) + 2 * (∫ ω, A ω ^ 2 ∂P) := by
      rw [integral_add (hNi.const_mul 2) (hE.1.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (K ^ 2 * (Real.sqrt (t - a) / Real.sqrt Real.pi) * M) +
        2 * ((t - a) ^ 2 * (C * M)) :=
      add_le_add (mul_le_mul_of_nonneg_left hNb (by norm_num))
        (mul_le_mul_of_nonneg_left hE.2 (by norm_num))
    _ = _ := by unfold C K; ring

end SBM

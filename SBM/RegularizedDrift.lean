import SBM.PredictableDuhamel
import SBM.RegularizedEquation

open MeasureTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The regularized deterministic source with a predictable multiplier. -/
noncomputable def regularizedDriftSource (η : ℝ) (b u : Field Ω) : Field Ω :=
  fun ω t x => b ω t x * regularizedCoeff η (u ω t x)

omit [IsProbabilityMeasure P] in
theorem predictable_regularizedDriftSource (η : ℝ) (b u : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)) :
    Measurable[F.predictable]
      (fun z : Ω × SpaceTime => regularizedDriftSource η b u z.1 z.2.1 z.2.2) := by
  unfold regularizedDriftSource regularizedCoeff
  exact hb.mul ((Real.continuous_sqrt.measurable.comp
    ((hu.max measurable_const).add_const η)).sub_const _)

theorem abs_regularizedDriftSource_sub_le {η : ℝ} (hη : 0 < η)
    {B b u v : ℝ} (hB : 0 ≤ B) (hb : |b| ≤ B) :
    |b * regularizedCoeff η u - b * regularizedCoeff η v| ≤
      (B * (2 * Real.sqrt η)⁻¹) * |u - v| := by
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ B * (|u - v| / (2 * Real.sqrt η)) :=
      mul_le_mul hb (abs_regularizedCoeff_sub_le hη u v) (abs_nonneg _) hB
    _ = _ := by ring

omit [IsProbabilityMeasure P] in
private theorem square_integrable_source_bound (D : Field Ω)
    (hm : Measurable (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    (R : Ω × SpaceTime → ℝ) {M : ℝ}
    (hi : ∀ p : SpaceTime, Integrable (fun ω => R (ω, p)) P)
    (hb : ∀ p : SpaceTime, (∫ ω, R (ω, p) ∂P) ≤ M)
    (hle : ∀ z, D z.1 z.2.1 z.2.2 ^ 2 ≤ R z) :
    ∀ p : SpaceTime, Integrable (fun ω => D ω p.1 p.2 ^ 2) P ∧
      (∫ ω, D ω p.1 p.2 ^ 2 ∂P) ≤ M := by
  intro p
  have hDi : Integrable (fun ω => D ω p.1 p.2 ^ 2) P :=
    (hi p).mono' (((hm.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle (ω, p))
  exact ⟨hDi, (integral_mono hDi (hi p) (fun ω => hle (ω, p))).trans (hb p)⟩

omit [IsProbabilityMeasure P] in
theorem regularizedDriftSource_bound {η : ℝ} (hη : 0 < η)
    (b : Field Ω) (u : BoundedPredictableField F)
    (hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hba : ∀ ω t x, |b ω t x| ≤ B) :
    ∃ M : ℝ, ∀ p : SpaceTime,
      Integrable (fun ω => regularizedDriftSource η b u.val ω p.1 p.2 ^ 2) P ∧
      (∫ ω, regularizedDriftSource η b u.val ω p.1 p.2 ^ 2 ∂P) ≤ M := by
  obtain ⟨M, _, hM⟩ := u.exists_integral_sq_bound
  let C := (B * (2 * Real.sqrt η)⁻¹) ^ 2
  have hpred := predictable_regularizedDriftSource η b u.val hbm u.predictable
  refine ⟨C * M, square_integrable_source_bound _ (hpred.mono F.predictable_le le_rfl)
    (fun z => C * u.val z.1 z.2.1 z.2.2 ^ 2)
    (fun p => (u.squareIntegrable p).integrable_sq.const_mul _) (fun p => ?_) (fun z => ?_)⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM p) (sq_nonneg _)
  · have h := abs_regularizedDriftSource_sub_le hη hB (hba z.1 z.2.1 z.2.2)
        (u := u.val z.1 z.2.1 z.2.2) (v := 0)
    have hzero : regularizedCoeff η 0 = 0 := by simp [regularizedCoeff]
    simp only [hzero, mul_zero, sub_zero] at h
    simp only [regularizedDriftSource, C, ← mul_pow]
    apply sq_le_sq.mpr
    rw [abs_mul (B * (2 * Real.sqrt η)⁻¹), abs_of_nonneg
      (show 0 ≤ B * (2 * Real.sqrt η)⁻¹ from mul_nonneg hB (by positivity))]
    exact h

/-- The difference of two controlled drift convolutions is bounded in
mean square by the history length and the multiplier's Lipschitz bound. -/
theorem integral_sq_sub_regularizedDriftConvolution_after_le
    {η : ℝ} (hη : 0 < η) (b : Field Ω) (u v : BoundedPredictableField F)
    (hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hba : ∀ ω t x, |b ω t x| ≤ B)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (x : ℝ)
    (hsame : ∀ ω r y, r ≤ a → u.val ω r y = v.val ω r y)
    {R : ℝ} (hR : ∀ p, dist (u.atLp p) (v.atLp p) ≤ R) :
    (∫ ω, (driftConvolution (regularizedDriftSource η b u.val) ω t x -
      driftConvolution (regularizedDriftSource η b v.val) ω t x) ^ 2 ∂P) ≤
      (t - a) ^ 2 * ((B * (2 * Real.sqrt η)⁻¹) ^ 2 * R ^ 2) := by
  let D₁ := regularizedDriftSource η b u.val
  let D₂ := regularizedDriftSource η b v.val
  let D : Field Ω := fun ω r y => D₁ ω r y - D₂ ω r y
  let C := (B * (2 * Real.sqrt η)⁻¹) ^ 2
  have hRm : 0 ≤ R := dist_nonneg.trans (hR (0, 0))
  have hm₁ := predictable_regularizedDriftSource η b u.val hbm u.predictable
  have hm₂ := predictable_regularizedDriftSource η b v.val hbm v.predictable
  have hm : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2) := hm₁.sub hm₂
  have hbound (p : SpaceTime) :
      (∫ ω, (u.val ω p.1 p.2 - v.val ω p.1 p.2) ^ 2 ∂P) ≤ R ^ 2 := by
    rw [← BoundedPredictableField.dist_atLp_sq]
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg dist_nonneg, abs_of_nonneg hRm] using hR p)
  have hM₀ := square_integrable_source_bound D (hm.mono F.predictable_le le_rfl)
    (fun z => C * (u.val z.1 z.2.1 z.2.2 - v.val z.1 z.2.1 z.2.2) ^ 2)
    (M := C * R ^ 2)
    (fun p => ((u.squareIntegrable p).sub (v.squareIntegrable p)).integrable_sq.const_mul C)
    (fun p => by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hbound p) (sq_nonneg _))
    (fun z => by
      have h := abs_regularizedDriftSource_sub_le hη hB (hba z.1 z.2.1 z.2.2)
        (u := u.val z.1 z.2.1 z.2.2) (v := v.val z.1 z.2.1 z.2.2)
      change (b z.1 z.2.1 z.2.2 * regularizedCoeff η (u.val z.1 z.2.1 z.2.2) -
          b z.1 z.2.1 z.2.2 * regularizedCoeff η (v.val z.1 z.2.1 z.2.2)) ^ 2 ≤ _
      simp only [C, ← mul_pow]
      exact sq_le_sq.mpr (by rwa [abs_mul, abs_of_nonneg
        (show 0 ≤ B * (2 * Real.sqrt η)⁻¹ from mul_nonneg hB (by positivity))]))
  obtain ⟨M₁, hM₁⟩ := regularizedDriftSource_bound hη b u hbm hB hba
  obtain ⟨M₂, hM₂⟩ := regularizedDriftSource_bound hη b v hbm hB hba
  have hE : ∀ᵐ ω ∂P, driftConvolution D₁ ω t x - driftConvolution D₂ ω t x =
      driftConvolutionAfter D a ω t x := by
    filter_upwards [ae_integrable_convolutionSource D₁ (hm₁.mono F.predictable_le le_rfl)
      (fun p => (hM₁ p).1) (fun p => (hM₁ p).2) t x,
      ae_integrable_convolutionSource D₂ (hm₂.mono F.predictable_le le_rfl)
        (fun p => (hM₂ p).1) (fun p => (hM₂ p).2) t x] with ω hi₁ hi₂
    unfold driftConvolution driftConvolutionAfter
    rw [← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    change convolutionKernel t x p * D₁ ω p.1 p.2 -
      convolutionKernel t x p * D₂ ω p.1 p.2 = delayedConvolutionKernel a t x p * D ω p.1 p.2
    rw [← mul_sub]
    by_cases hp : a < p.1
    · simp [delayedConvolutionKernel, hp, D]
    · simp [delayedConvolutionKernel, hp, D, D₁, D₂, regularizedDriftSource, hsame _ _ _ (le_of_not_gt hp)]
  have hJ := (F.driftConvolutionAfter_sq_bound D hm (fun p => (hM₀ p).1)
    (fun p => (hM₀ p).2) ha hat x).2
  calc
    _ = ∫ ω, driftConvolutionAfter D a ω t x ^ 2 ∂P := by
      apply integral_congr_ae
      exact hE.mono fun _ hω => congrArg (fun a : ℝ => a ^ 2) hω
    _ ≤ _ := hJ

/-- A common positive length for the Walsh and drift contractions at
fixed regularization and multiplier bounds. -/
theorem exists_regularized_controlled_time {η B : ℝ} (_hη : 0 < η) (hB : 0 ≤ B) :
    let K := (2 * Real.sqrt η)⁻¹
    ∃ T > 0, (∀ r ≤ T, K ^ 2 * (Real.sqrt r / Real.sqrt Real.pi) ≤ 1 / 16) ∧
      (∀ r ≤ T, r * (B * K) ≤ 1 / 4) := by
  intro K
  let T₁ := (Real.sqrt Real.pi / (16 * (K ^ 2 + 1))) ^ 2
  let T₂ := (4 * (B * K + 1))⁻¹
  let T := min T₁ T₂
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT₁ : 0 < T₁ := by unfold T₁; positivity
  have hT₂ : 0 < T₂ := by unfold T₂; positivity
  have hT : 0 < T := lt_min hT₁ hT₂
  have hnoise (r : ℝ) (hr : r ≤ T) : K ^ 2 * (Real.sqrt r / Real.sqrt Real.pi) ≤ 1 / 16 := by
    have hden : 0 < Real.sqrt Real.pi := by positivity
    have hconst : 0 < Real.sqrt Real.pi / (16 * (K ^ 2 + 1)) := by positivity
    calc
      _ ≤ K ^ 2 * (Real.sqrt T₁ / Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (hr.trans (min_le_left _ _))) hden.le) (sq_nonneg _)
      _ = K ^ 2 / (16 * (K ^ 2 + 1)) := by
        change K ^ 2 * (Real.sqrt ((Real.sqrt Real.pi / (16 * (K ^ 2 + 1))) ^ 2) /
          Real.sqrt Real.pi) = _
        rw [Real.sqrt_sq hconst.le]
        field_simp [hden.ne', show K ^ 2 + 1 ≠ 0 by positivity]
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 16 * (K ^ 2 + 1))).mpr (by ring_nf; linarith)
  have hdrift (r : ℝ) (hr : r ≤ T) : r * (B * K) ≤ 1 / 4 := by
    have hBK := mul_nonneg hB hK
    calc
      _ ≤ T₂ * (B * K) := mul_le_mul_of_nonneg_right (hr.trans (min_le_right _ _)) hBK
      _ = (B * K) / (4 * (B * K + 1)) := by unfold T₂; ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 4 * (B * K + 1))).mpr (by ring_nf; linarith)
  exact ⟨T, hT, hnoise, hdrift⟩

end SBM

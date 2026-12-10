import SBM.HeatMeasureQuadraticMoments
import SBM.DyadicConditionalCovariance

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

set_option maxHeartbeats 1450000 in
/-- The quadratic normalized gap averages have linear centered prefix
variance on the archived dyadic grid. The uniform variance follows
from the propagated initial quartic moment, and the off-diagonal
decay follows from the exact conditional Gaussian second moment. -/
theorem dyadic_gap_moment_prefix
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (N : ℕ) (ρ : ℕ → Ω → Measure ℝ) (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : ∀ i, ℱ i ≤ mΩ) (hρ : ∀ i, Measurable[ℱ i] (ρ i))
    (hρ₁ : ∀ i ω, ρ i ω univ ≤ 1)
    (hρP : ∀ i ≤ N, ∀ᵐ ω ∂Q, ρ i ω univ = 1)
    (h : ℕ → ℝ) (hPos : ∀ i ≤ N, 0 < h i)
    (hRatio : ∀ i ≤ N, ∀ j ≤ i, h i / h j = (1 / 2 : ℝ) ^ (i - j))
    (hOrd : ∀ i ≤ N, ∀ j ≤ i, h i ≤ h j)
    (hTransport : ∀ i ≤ N, ∀ j ≤ i, ∀ (φ : ℝ → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
      (∃ B : ℝ, ∀ x, |φ x| ≤ B) →
      Q[(fun ω => ∫ x, φ x ∂ρ j ω) | ℱ i] =ᵐ[Q]
        fun ω => ∫ x, heatFlow φ (h j - h i) x ∂ρ i ω)
    (c : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hInit : ∀ᵐ ω ∂Q, Integrable (fun x => (x - c) ^ 4) (ρ N ω) ∧
      (∫ x, (x - c) ^ 4 ∂ρ N ω) ≤ A * h N ^ 2) :
    let R (i : ℕ) (ω : Ω) := (∫ x, (x - c) ^ 2 ∂ρ i ω) / h i
    (∀ i ≤ N, Measurable (R i) ∧ MemLp (R i) 2 Q ∧
      (∀ᵐ ω ∂Q, Integrable (fun x => (x - c) ^ 4) (ρ i ω))) ∧
    (∀ i ≤ N, (∫ ω, R i ω ∂Q) ≤ 4 * A + 7) ∧
    ∀ n ≤ N + 1, (∫ ω, (∑ i ∈ Finset.range n, (R i ω - ∫ υ, R i υ ∂Q)) ^ 2 ∂Q)
      ≤ 5 * (4 * A + 6) * n := by
  intro R
  let J (i : ℕ) (ω : Ω) := ∫ x, (x - c) ^ 4 ∂ρ i ω
  let M (i : ℕ) (ω : Ω) := ∫ x, (x - c) ^ 2 ∂ρ i ω
  have m₀ : 0 < h N := hPos N le_rfl
  have hMe (i p : ℕ) (hp : Even p) : Measurable[ℱ i] (fun ω => ∫ x, (x - c) ^ p ∂ρ i ω) := by
    have he (ω : Ω) : (∫ x, (x - c) ^ p ∂ρ i ω) =
        (∫⁻ x, ENNReal.ofReal ((x - c) ^ p) ∂ρ i ω).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => hp.pow_nonneg _) (by fun_prop)
    simp_rw [he]
    exact ((Measure.measurable_lintegral (by fun_prop)).comp (hρ i)).ennreal_toReal
  have hJ₀ : Integrable (J N) Q :=
    (integrable_const (A * h N ^ 2)).mono' ((hMe N 4 (by decide)).mono (hℱ N) le_rfl).aestronglyMeasurable
      (hInit.mono fun ω hi => (Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)).trans_le hi.2)
  have hAll (j : ℕ) (hj : j ≤ N) :=
    condExp_heat_measure_second_fourth (hℱ N) (hρ N) ((hρ j).mono (hℱ j) le_rfl)
      (hρ₁ N) (hρ₁ j) (sub_nonneg.mpr (hOrd N le_rfl j hj)) c
      (hTransport N le_rfl j hj) (hInit.mono fun _ hi => hi.1) hJ₀
  have hM₀ : Integrable (M N) Q := (hAll N le_rfl).1.integrable (by norm_num)
  have hM₀B : ∀ᵐ ω ∂Q, M N ω ≤ ((A + 1) / 2) * h N := by
    filter_upwards [hInit] with ω hi
    have he := spatial_centered_second_sq_le_fourth (hρ₁ N ω) c hi.1
    have hMnonneg : 0 ≤ M N ω := integral_nonneg fun _ => sq_nonneg _
    have hsq : M N ω ^ 2 ≤ A * h N ^ 2 := he.trans hi.2
    have hAux := sq_nonneg (M N ω - h N)
    exact (le_of_mul_le_mul_right (by nlinarith [hsq, hAux]) m₀)
  have hJmean (j : ℕ) (hj : j ≤ N) : (∫ ω, J j ω ∂Q) ≤ (4 * A + 6) * h j ^ 2 := by
    let s := h j - h N
    have hs : 0 ≤ s := sub_nonneg.mpr (hOrd N le_rfl j hj)
    have hsB : s ≤ h j := sub_le_self _ m₀.le
    have hNj := hOrd N le_rfl j hj
    have hJ₀m : (∫ ω, J N ω ∂Q) ≤ A * h N ^ 2 := by
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
        integral_mono_ae hJ₀ (integrable_const _) (hInit.mono fun _ h => h.2)
    have hM₀m : (∫ ω, M N ω ∂Q) ≤ ((A + 1) / 2) * h N := by
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
        integral_mono_ae hM₀ (integrable_const _) hM₀B
    have he : Q[J j | ℱ N] =ᵐ[Q] fun ω => J N ω + 6 * s * M N ω + 3 * s ^ 2 := by
      filter_upwards [(hAll j hj).2.2.2.2, hρP N le_rfl] with ω ha hm
      simpa only [J, M, s, measureReal_def, hm, ENNReal.toReal_one, mul_one] using ha
    have hi : (∫ ω, J N ω + 6 * s * M N ω + 3 * s ^ 2 ∂Q) =
        (∫ ω, J N ω ∂Q) + 6 * s * (∫ ω, M N ω ∂Q) + 3 * s ^ 2 := by
      have he := integral_add (hJ₀.add (hM₀.const_mul (6 * s))) (integrable_const (3 * s ^ 2))
      simp only [Pi.add_apply] at he
      rw [he, integral_add hJ₀ (hM₀.const_mul (6 * s)), integral_const_mul,
        integral_const, measureReal_univ_eq_one, one_smul]
    rw [← integral_condExp (f := J j) (hℱ N), integral_congr_ae he, hi]
    have hjs := (hPos j hj).le
    have hA₁ : 0 ≤ (A + 1) / 2 := by positivity
    have hB₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m₀.le hNj 2) hA
    have hB₂ : (6 * s) * (((A + 1) / 2) * h N) ≤ 6 * h j * (((A + 1) / 2) * h j) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hNj hA₁)
        (mul_nonneg hA₁ m₀.le) (by positivity)
    have hB₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsB 2) (by norm_num : (0 : ℝ) ≤ 3)
    linarith [mul_le_mul_of_nonneg_left hM₀m (show 0 ≤ 6 * s by positivity), hB₁, hB₂, hB₃]
  have hRp (j : ℕ) (hj : j ≤ N) : MemLp (R j) 2 Q := by
    simpa only [R, div_eq_inv_mul] using ((hAll j hj).1 : MemLp (M j) 2 Q).const_mul (h j)⁻¹
  have hRm (j : ℕ) : StronglyMeasurable[ℱ j] (R j) :=
    ((hMe j 2 (by decide)).div_const (h j)).stronglyMeasurable
  have hSqMean (j : ℕ) (hj : j ≤ N) : (∫ ω, R j ω ^ 2 ∂Q) ≤ 4 * A + 6 := by
    have hjp := hPos j hj
    have hin := (memLp_two_iff_integrable_sq ((hRm j).mono (hℱ j)).aestronglyMeasurable).mp (hRp j hj)
    have hB : ∀ᵐ ω ∂Q, R j ω ^ 2 ≤ J j ω / h j ^ 2 :=
      (hAll j hj).2.2.1.mono fun ω hi => by
        change (M j ω / h j) ^ 2 ≤ J j ω / h j ^ 2
        rw [div_pow]
        exact div_le_div_of_nonneg_right (spatial_centered_second_sq_le_fourth (hρ₁ j ω) c hi) (sq_nonneg _)
    refine (integral_mono_ae hin ((hAll j hj).2.1.div_const _ ) hB).trans ?_
    rw [integral_div]
    exact (div_le_iff₀ (sq_pos_of_pos hjp)).mpr (hJmean j hj)
  have hVar (j : ℕ) (hj : j ≤ N) :
      (∫ ω, (R j ω - ∫ υ, R j υ ∂Q) ^ 2 ∂Q) ≤ 4 * A + 6 := by
    have hev := variance_eq_integral ((hRm j).mono (hℱ j)).aestronglyMeasurable.aemeasurable
      (μ := Q)
    have hVar₀ := variance_le_expectation_sq (hRp j hj).aestronglyMeasurable
    rw [hev] at hVar₀
    exact hVar₀.trans (hSqMean j hj)
  have hCE (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j ≤ i) :
      Q[R j | ℱ i] =ᵐ[Q] fun ω => (1 / 2 : ℝ) ^ (i - j) * R i ω + (1 - (1 / 2 : ℝ) ^ (i - j)) := by
    have hM₄ := hAll i hi
    have he := condExp_heat_measure_second_fourth (hℱ i) (hρ i) ((hρ j).mono (hℱ j) le_rfl)
      (hρ₁ i) (hρ₁ j) (sub_nonneg.mpr (hOrd i hi j hj)) c (hTransport i hi j hj)
      hM₄.2.2.1 hM₄.2.1
    have hSm := condExp_smul (μ := Q) (h j)⁻¹ (M j) (ℱ i)
    have hRW : R j = (h j)⁻¹ • M j := by funext ω; simp only [R, M, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hRW]
    filter_upwards [he.2.2.2.1, hSm, hρP i hi] with ω hc hs hp
    rw [hs, Pi.smul_apply, smul_eq_mul]
    change Q[M j | ℱ i] ω = _ at hc
    rw [hc, measureReal_def, hp, ENNReal.toReal_one, mul_one, ← hRatio i hi j hj]
    change (h j)⁻¹ * (M i ω + (h j - h i)) = (h i / h j) * (M i ω / h i) + (1 - h i / h j)
    field_simp [(hPos j (hj.trans hi)).ne', (hPos i hi).ne']
  refine ⟨fun i hi => ⟨((hRm i).mono (hℱ i)).measurable, hRp i hi, (hAll i hi).2.2.1⟩, ?_, fun n hn => ?_⟩
  · intro j hj
    have hi := (memLp_two_iff_integrable_sq ((hRm j).mono (hℱ j)).aestronglyMeasurable).mp (hRp j hj)
    have hm : (∫ ω, R j ω ∂Q) ≤ ∫ ω, R j ω ^ 2 + 1 ∂Q :=
      integral_mono ((hRp j hj).integrable (by norm_num)) (hi.add (integrable_const _))
        (fun ω => by nlinarith [sq_nonneg (R j ω - 1 / 2)])
    rw [integral_add hi (integrable_const _), integral_const, measureReal_univ_eq_one, one_smul] at hm
    linarith [hSqMean j hj]
  · exact dyadic_centered_moment_prefix n R ℱ hℱ
      (fun i hi => hRp i (by omega)) hRm (by positivity)
      (fun i hi => hVar i (by omega)) (fun i hi j hj => hCE i (by omega) j hj)

end SBM

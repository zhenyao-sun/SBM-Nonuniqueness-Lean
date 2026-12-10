import SBM.SelectionSignedProductPartitions
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Finset Filter

namespace SBM.SelectionSignedMeshEnergy

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}

/-- Sum of squared increments over the first `l` mesh cells. -/
noncomputable def squaredMeshEnergy (M : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range l, M i ω^2

omit m₀ in
theorem squaredMeshEnergy_nonneg (M : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) :
    0 ≤ squaredMeshEnergy M l ω :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem integrable_of_abs_le [IsFiniteMeasure P] {f : Ω → ℝ} (hm : Measurable f)
    {L : ℝ} (hb : ∀ᵐ ω ∂P, |f ω| ≤ L) : Integrable f P :=
  (integrable_const L).mono' hm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)

private theorem integral_mul_eq_of_compensation {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    [SigmaFinite (P.trim hm)] {S Q A : Ω → ℝ} (hS : StronglyMeasurable[m] S)
    (hQ : Integrable Q P) (hA : Integrable A P) (hSQ : Integrable (S*Q) P)
    (hSA : Integrable (S*A) P) (hc : P[(Q-A)|m] =ᵐ[P] 0) :
    (∫ ω, S ω*Q ω ∂P) = ∫ ω, S ω*A ω ∂P := by
  have hEq : S*(Q-A) = S*Q-S*A := mul_sub S Q A
  have hg : Integrable (S*(Q-A)) P := hEq ▸ hSQ.sub hSA
  have hzero : (∫ ω, (P[S*(Q-A)|m]) ω ∂P) = 0 := by
    rw [← integral_zero Ω ℝ]
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hS hg (hQ.sub hA),hc] with ω h₁ h₂
    simp only [h₁,Pi.mul_apply,h₂,Pi.zero_apply,mul_zero]
  rw [integral_condExp hm,hEq,integral_sub' hSQ hSA] at hzero
  exact sub_eq_zero.mp hzero

/-- Bounded martingale increments with conditionally compensated squares
have uniformly bounded squared mesh energy. `b i` can be the bracket-density
cap times the length of cell `i`. No mesh-dependent fourth-moment rate is required. -/
theorem squaredMeshEnergy_second_moment_le [IsProbabilityMeasure P]
    (F : Filtration ℕ m₀) [SigmaFiniteFiltration P F] {M A : ℕ → Ω → ℝ}
    {l : ℕ} {L D : ℝ} {b : ℕ → ℝ}
    (hD : 0 ≤ D) (hb : ∀ i < l, 0 ≤ b i)
    (hbudget : ∑ i ∈ range l, b i ≤ D)
    (hM : ∀ i < l, Measurable[F (i+1)] (M i)) (hA : ∀ i < l, Measurable (A i))
    (hMb : ∀ i < l, ∀ᵐ ω ∂P, |M i ω| ≤ L)
    (hAb : ∀ i < l, ∀ᵐ ω ∂P, A i ω ∈ Set.Icc 0 (b i))
    (hc : ∀ i < l, P[(fun ω => M i ω^2-A i ω)|F i] =ᵐ[P] 0) :
    MemLp (squaredMeshEnergy M l) 2 P ∧
      (∫ ω, (squaredMeshEnergy M l ω)^2 ∂P) ≤ (L^2+2*D)*D := by
  let S := squaredMeshEnergy M
  let Q (i : ℕ) (ω : Ω) := M i ω^2
  have hS0 (j : ℕ) (ω : Ω) : 0 ≤ S j ω := squaredMeshEnergy_nonneg M j ω
  have hQm (i : ℕ) (hi : i < l) : Measurable[F (i+1)] (Q i) := (hM i hi).pow_const 2
  have hQa (i : ℕ) (hi : i < l) : Measurable (Q i) := (hQm i hi).mono (F.le _) le_rfl
  have hQb (i : ℕ) (hi : i < l) : ∀ᵐ ω ∂P, Q i ω ≤ L^2 := (hMb i hi).mono fun ω hω => by
    change M i ω^2 ≤ L^2
    rw [← sq_abs (M i ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hQi (i : ℕ) (hi : i < l) : Integrable (Q i) P :=
    integrable_of_abs_le (hQa i hi) ((hQb i hi).mono fun ω hω => by
      rwa [abs_of_nonneg (sq_nonneg _)])
  have hAi (i : ℕ) (hi : i < l) : Integrable (A i) P :=
    integrable_of_abs_le (hA i hi) ((hAb i hi).mono fun ω hω => by
      rw [abs_of_nonneg hω.1]; exact hω.2)
  have hSm (j : ℕ) (hj : j ≤ l) : Measurable[F j] (S j) := by
    refine Finset.measurable_sum _ fun i hi => ?_
    have hij := mem_range.mp hi
    exact (hQm i (hij.trans_le hj)).mono (F.mono hij) le_rfl
  have hSa (j : ℕ) (hj : j ≤ l) : Measurable (S j) := (hSm j hj).mono (F.le _) le_rfl
  have hSb (j : ℕ) (hj : j ≤ l) : ∀ᵐ ω ∂P, S j ω ≤ (j : ℝ)*L^2 := by
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ range j, Q i ω ≤ L^2 :=
      (ae_ball_iff (range j).finite_toSet.countable).mpr fun i hi => hQb i ((mem_range.mp hi).trans_le hj)
    filter_upwards [hall] with ω hω
    exact (sum_le_sum hω).trans_eq (by simp)
  have hSi (j : ℕ) (hj : j ≤ l) : Integrable (S j) P :=
    integrable_of_abs_le (hSa j hj) ((hSb j hj).mono fun ω hω => by
      rwa [abs_of_nonneg (hS0 j ω)])
  have hSi₂ (j : ℕ) (hj : j ≤ l) : Integrable (fun ω => S j ω^2) P :=
    integrable_of_abs_le ((hSa j hj).pow_const 2) ((hSb j hj).mono fun ω hω => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hS0 j ω) hω 2)
  have hMean (i : ℕ) (hi : i < l) : (∫ ω, Q i ω ∂P) ≤ b i := by
    have hc' : P[(Q i-A i)|F i] =ᵐ[P] 0 := hc i hi
    have h := @integral_mul_eq_of_compensation Ω m₀ P (F i) (F.le i) _
      (fun _ => 1) (Q i) (A i) stronglyMeasurable_const (hQi i hi) (hAi i hi)
      (by simpa only [Pi.mul_def,one_mul] using hQi i hi)
      (by simpa only [Pi.mul_def,one_mul] using hAi i hi) hc'
    simp only [one_mul] at h
    rw [h]
    exact (integral_mono_ae (hAi i hi) (integrable_const (b i))
      ((hAb i hi).mono fun _ hw => hw.2)).trans_eq (by simp)
  have hPrefix (j : ℕ) (hj : j ≤ l) : (∫ ω, S j ω ∂P) ≤ D := by
    change (∫ ω, ∑ i ∈ range j, Q i ω ∂P) ≤ D
    rw [integral_finset_sum _ (fun i hi => hQi i ((mem_range.mp hi).trans_le hj))]
    exact (sum_le_sum fun i hi => hMean i ((mem_range.mp hi).trans_le hj)).trans
      ((sum_le_sum_of_subset_of_nonneg (range_mono hj) fun i hi _ => hb i (mem_range.mp hi)).trans hbudget)
  have hStep (i : ℕ) (hi : i < l) :
      (∫ ω, S (i+1) ω^2 ∂P) - (∫ ω, S i ω^2 ∂P) ≤ (L^2+2*D)*b i := by
    have hiSQ : Integrable (S i*Q i) P := integrable_of_abs_le ((hSa i hi.le).mul (hQa i hi))
      (by
        filter_upwards [hSb i hi.le,hQb i hi] with ω hs hq
        rw [Pi.mul_apply,abs_of_nonneg (mul_nonneg (hS0 i ω) (sq_nonneg _))]
        exact mul_le_mul hs hq (sq_nonneg _) (by positivity))
    have hiSA : Integrable (S i*A i) P := integrable_of_abs_le ((hSa i hi.le).mul (hA i hi))
      (by
        filter_upwards [hSb i hi.le,hAb i hi] with ω hs ha
        rw [Pi.mul_apply,abs_of_nonneg (mul_nonneg (hS0 i ω) ha.1)]
        exact mul_le_mul hs ha.2 ha.1 (by positivity))
    have hiQ₂ : Integrable (fun ω => Q i ω^2) P :=
      integrable_of_abs_le ((hQa i hi).pow_const 2) ((hQb i hi).mono fun ω hω => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (sq_nonneg _) hω 2)
    have hc' : P[(Q i-A i)|F i] =ᵐ[P] 0 := hc i hi
    have hCross := @integral_mul_eq_of_compensation Ω m₀ P (F i) (F.le i) _
      (S i) (Q i) (A i) (hSm i hi.le).stronglyMeasurable (hQi i hi) (hAi i hi) hiSQ hiSA hc'
    have hCrossB : (∫ ω, S i ω*Q i ω ∂P) ≤ b i*D := by
      rw [hCross]
      refine (integral_mono_ae hiSA ((hSi i hi.le).const_mul (b i))
        ((hAb i hi).mono fun ω hω => ?_)).trans ?_
      · simpa only [Pi.mul_apply,mul_comm (S i ω) (A i ω),mul_comm (S i ω) (b i)] using
          mul_le_mul_of_nonneg_left hω.2 (hS0 i ω)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hPrefix i hi.le) (hb i hi)
    have hDiag : (∫ ω, Q i ω^2 ∂P) ≤ L^2*b i := by
      refine (integral_mono_ae hiQ₂ ((hQi i hi).const_mul (L^2))
        ((hQb i hi).mono fun ω hω => ?_)).trans ?_
      · change Q i ω^2 ≤ L^2 * Q i ω
        rw [pow_two (Q i ω)]
        exact mul_le_mul_of_nonneg_right hω (sq_nonneg _)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hMean i hi) (sq_nonneg _)
    have hRec (ω : Ω) : S (i+1) ω^2-S i ω^2 = 2*(S i ω*Q i ω)+Q i ω^2 := by
      have he : S (i+1) ω = S i ω+Q i ω := sum_range_succ _ _
      rw [he]; ring
    rw [← integral_sub (hSi₂ (i+1) hi) (hSi₂ i hi.le)]
    simp_rw [hRec]
    change (∫ ω, (fun a => 2 * (S i*Q i) a) ω + Q i ω^2 ∂P) ≤ _
    rw [integral_add (hiSQ.const_mul 2) hiQ₂,integral_const_mul]
    simp only [Pi.mul_apply]
    nlinarith only [hCrossB,hDiag]
  refine ⟨(memLp_two_iff_integrable_sq (hSa l le_rfl).aestronglyMeasurable).mpr (hSi₂ l le_rfl), ?_⟩
  change (∫ ω, S l ω^2 ∂P) ≤ _
  have h0 : (∫ ω, S 0 ω^2 ∂P) = 0 := by simp [S,squaredMeshEnergy]
  rw [← sub_zero (∫ ω, S l ω^2 ∂P),← h0,← sum_range_sub (fun j => ∫ ω, S j ω^2 ∂P) l]
  refine (sum_le_sum fun i hi => hStep i (mem_range.mp hi)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hbudget (by positivity)

end SBM.SelectionSignedMeshEnergy

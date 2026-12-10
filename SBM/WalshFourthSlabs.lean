import SBM.WalshFourthMoment

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace SBM

private theorem integrable_fourth_iff_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    Integrable (fun ω => f ω ^ 4) P ↔ MemLp f 4 P := by
  have h (x : ℝ) : ‖x‖ ^ (4 : ℝ≥0∞).toReal = x ^ 4 := by
    rw [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (by decide : Even (4 : ℕ)).pow_abs x
  simpa only [h] using integrable_norm_rpow_iff (p := 4) hf (by norm_num) ENNReal.ofNat_ne_top

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- Starting from fourth-integrable coefficients and incoming value,
the stochastic update across a finite future rectangle vector is
fourth-integrable. -/
theorem WhiteNoise.integrable_fourth_add_past_rectangleVector (W : WhiteNoise F)
    {s : ℝ} {n : ℕ} (R : Fin n → Rectangle) (hR : ∀ i, s ≤ (R i).start)
    (X : Ω → ℝ) (C : Ω → Fin n → ℝ)
    (hX : Measurable[F.filtration s] X) (hC : Measurable[F.filtration s] C)
    (hXi : Integrable (fun ω => X ω ^ 4) P)
    (hCi : ∀ i, Integrable (fun ω => C ω i ^ 4) P) :
    Integrable (fun ω => (X ω + ∑ i, C ω i * W.value (R i) ω) ^ 4) P := by
  have hXm := hX.mono (F.filtration.le _) le_rfl
  have hCm (i : Fin n) : Measurable[F.filtration s] (fun ω => C ω i) := (measurable_pi_apply i).comp hC
  have hLp (i : Fin n) : MemLp (fun ω => C ω i * W.value (R i) ω) 4 P := by
    have hCp := (hCm i).mono (F.filtration.mono (hR i)) le_rfl
    have hInd := (W.indepFun_of_past (R i) hCp).comp (measurable_id.pow_const 4) (measurable_id.pow_const 4)
    have hm := ((hCm i).mono (F.filtration.le _) le_rfl).mul (W.measurable_value (R i))
    apply (integrable_fourth_iff_memLp hm.aestronglyMeasurable).mp
    have hi : Integrable (fun ω => C ω i ^ 4 * W.value (R i) ω ^ 4) P :=
      hInd.integrable_mul (hCi i) (W.integrable_value_pow (R i) 4)
    simpa only [mul_pow] using hi
  have hLpX := (integrable_fourth_iff_memLp hXm.aestronglyMeasurable).mp hXi
  have hLpS : MemLp (fun ω => ∑ i, C ω i * W.value (R i) ω) 4 P :=
    memLp_finset_sum Finset.univ fun i _ => hLp i
  exact (integrable_fourth_iff_memLp (hLpX.add hLpS).aestronglyMeasurable).mpr (hLpX.add hLpS)

set_option maxHeartbeats 750000 in
/-- The square root of the fourth moment increases by at most three
times the L² norm of the slab covariance. This bound can be summed
over chronological slabs. -/
theorem WhiteNoise.sqrt_fourth_add_past_rectangleVector_le (W : WhiteNoise F)
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (R : Fin n → Rectangle) (hR : ∀ i, s ≤ (R i).start)
    (X : Ω → ℝ) (C : Ω → Fin n → ℝ)
    (hX : Measurable[F.filtration s] X) (hC : Measurable[F.filtration s] C)
    (hXi : Integrable (fun ω => X ω ^ 4) P) (hCi : ∀ i, Integrable (fun ω => C ω i ^ 4) P)
    (hCov : MemLp (fun ω => rectangleVectorEnergy R (C ω)) 2 P) :
    Real.sqrt (∫ ω, (X ω + ∑ i, C ω i * W.value (R i) ω) ^ 4 ∂P) ≤
      Real.sqrt (∫ ω, X ω ^ 4 ∂P) + 3 * Real.sqrt (∫ ω, rectangleVectorEnergy R (C ω) ^ 2 ∂P) := by
  let E (ω : Ω) := rectangleVectorEnergy R (C ω)
  let a := ∫ ω, X ω ^ 4 ∂P
  let b := ∫ ω, E ω ^ 2 ∂P
  have ha : 0 ≤ a := integral_nonneg fun ω => by positivity
  have hb : 0 ≤ b := integral_nonneg fun ω => sq_nonneg _
  have hE (ω : Ω) : 0 ≤ E ω := rectangleCovariance_quadratic_nonneg n R (C ω)
  have hX₂ : MemLp (fun ω => X ω ^ 2) 2 P := by
    rw [memLp_two_iff_integrable_sq (((hX.mono (F.filtration.le _) le_rfl).pow_const 2).aestronglyMeasurable)]
    simpa only [← pow_mul] using hXi
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hcs : (∫ ω, X ω ^ 2 * E ω ∂P) ≤ Real.sqrt a * Real.sqrt b := by
    have he := integral_mul_le_Lp_mul_Lq_of_nonneg hp (ae_of_all _ fun ω => sq_nonneg (X ω))
      (ae_of_all _ hE) (by simpa using hX₂) (by simpa using hCov)
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two, ← pow_mul, a, b] using he
  have hJi := W.integrable_fourth_add_past_rectangleVector R hR X C hX hC hXi hCi
  rw [W.integral_fourth_add_past_rectangleVector hs R hR X C hX hC hJi]
  change Real.sqrt (∫ ω, X ω ^ 4 + 6 * X ω ^ 2 * E ω + 3 * E ω ^ 2 ∂P) ≤ _
  simp_rw [mul_assoc (6 : ℝ)]
  have h₆ : Integrable (fun ω => 6 * (X ω ^ 2 * E ω)) P := (hX₂.integrable_mul hCov).const_mul 6
  have h₃ : Integrable (fun ω => 3 * E ω ^ 2) P := hCov.integrable_sq.const_mul 3
  have h₁₆ : Integrable (fun ω => X ω ^ 4 + 6 * (X ω ^ 2 * E ω)) P := hXi.add h₆
  rw [integral_add h₁₆ h₃, integral_add hXi h₆, integral_const_mul, integral_const_mul]
  change Real.sqrt (a + 6 * (∫ ω, X ω ^ 2 * E ω ∂P) + 3 * b) ≤ Real.sqrt a + 3 * Real.sqrt b
  have hA : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- The sum of stochastic increments from the first `k` rectangle slabs. -/
noncomputable def WhiteNoise.rectangleSlabSum (W : WhiteNoise F)
    {n : ℕ} (R : ℕ → Fin n → Rectangle) (C : ℕ → Ω → Fin n → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun ω => W.rectangleSlabSum R C k ω + ∑ i, C k ω i * W.value (R k i) ω

set_option maxHeartbeats 750000 in
/-- The fourth-moment estimate for chronological rectangle slabs. The
right-hand side sums the L² norms of the individual slab energies. -/
theorem WhiteNoise.sqrt_fourth_rectangleSlabSum_le (W : WhiteNoise F)
    {n : ℕ} (time : ℕ → ℝ) (htime : Monotone time) (ht₀ : 0 ≤ time 0)
    (R : ℕ → Fin n → Rectangle) (C : ℕ → Ω → Fin n → ℝ)
    (hStart : ∀ k i, time k ≤ (R k i).start) (hStop : ∀ k i, (R k i).stop ≤ time (k + 1))
    (hC : ∀ k, Measurable[F.filtration (time k)] (C k))
    (hCi : ∀ k i, Integrable (fun ω => C k ω i ^ 4) P)
    (hCov : ∀ k, MemLp (fun ω => rectangleVectorEnergy (R k) (C k ω)) 2 P) (k : ℕ) :
    let X := W.rectangleSlabSum R C k
    Measurable[F.filtration (time k)] X ∧ Integrable (fun ω => X ω ^ 4) P ∧
      Real.sqrt (∫ ω, X ω ^ 4 ∂P) ≤ 3 * ∑ j ∈ Finset.range k,
        Real.sqrt (∫ ω, rectangleVectorEnergy (R j) (C j ω) ^ 2 ∂P) := by
  induction k with
  | zero => simp [WhiteNoise.rectangleSlabSum, measurable_const]
  | succ k ih =>
    obtain ⟨hXm, hXi, hXb⟩ := ih
    let X := W.rectangleSlabSum R C k
    have ha : 0 ≤ time k := ht₀.trans (htime (Nat.zero_le k))
    refine ⟨?_, W.integrable_fourth_add_past_rectangleVector (R k) (hStart k)
      X (C k) hXm (hC k) hXi (hCi k), ?_⟩
    · have h := htime (Nat.le_succ k)
      exact (hXm.mono (F.filtration.mono h) le_rfl).add <|
        Finset.measurable_sum _ fun i _ =>
          (((measurable_pi_apply i).comp (hC k)).mono (F.filtration.mono h) le_rfl).mul
            ((W.adapted (R k i)).mono (F.filtration.mono (hStop k i)) le_rfl)
    · have hb := W.sqrt_fourth_add_past_rectangleVector_le ha (R k) (hStart k) X (C k)
        hXm (hC k) hXi (hCi k) (hCov k)
      rw [Finset.sum_range_succ, mul_add]
      exact hb.trans (add_le_add_right hXb _)

end SBM

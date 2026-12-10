import SBM.FrozenConditionalDensityDowncrossing
import SBM.CriticalTiltedLogTail
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

private theorem exists_dyadic_enclosing_cell {N : ℕ} (hN : 0 < N) {t : ℕ → ℝ}
    (ht : Antitone t) {q : ℝ} (hq : q ∈ Icc (t N) (t 0)) :
    ∃ j ∈ Finset.Ioc 0 N, q ∈ Icc (t j) (t (j - 1)) := by
  by_cases h₀ : q = t 0
  · exact ⟨1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
      ⟨h₀ ▸ ht (Nat.zero_le 1), by simpa only [Nat.sub_self] using hq.2⟩⟩
  · have he : ∃ j : ℕ, j ≤ N ∧ t j ≤ q := ⟨N, le_rfl, hq.1⟩
    let j := Nat.find he
    have hj := Nat.find_spec he
    have hj₀ : 0 < j := by
      by_contra! h
      have hzero : j = 0 := by omega
      exact h₀ (le_antisymm hq.2 (hzero ▸ hj.2))
    refine ⟨j, Finset.mem_Ioc.mpr ⟨hj₀, hj.1⟩, hj.2, ?_⟩
    apply le_of_not_gt
    intro hq'
    exact (Nat.find_min he (show j - 1 < j by omega)) ⟨by omega, hq'.le⟩

set_option maxHeartbeats 2200000 in
/-- The selected likelihood's interval downcrossing estimates turn
a dyadic lower log-mass envelope into a simultaneous power-law
lower bound on the entire observation interval. -/
theorem selected_frozen_dyadic_interval_growth
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (F : Filtration ℝ mΩ) {D : ℝ → Ω → ℝ} (hD : Martingale D F P)
    {a T : ℝ} (hD₀ : ∀ r ω, 0 ≤ D r ω)
    (hCont : ∀ ω, ContinuousOn (D · ω) (Icc a T)) (hDT : (∫ ω, D T ω ∂P) = 1)
    {E : Set Ω} (hE : MeasurableSet[F a] E) (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    (M : ℝ → Ω → ℝ) {d : Ω → ℝ}
    (N : ℕ) (hN : 0 < N) (t h : ℕ → ℝ) (ht : Antitone t)
    (hTN : t N = a) (hT₀ : t 0 = T)
    {m κ b β A₀ L : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hβ : 0 < β) (hExp : b + β ≤ κ * Real.log 2)
    (hh : ∀ i ≤ N, 0 < h i)
    (hlog : ∀ i ≤ N, Real.log (h i) = -(i : ℝ) * Real.log 2)
    (hgrid : ∀ i ≤ N, t i = a + h i - m)
    (hMesh : ∀ i ∈ Finset.Ioc 0 N, h (i - 1) = 2 * h i) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    (∀ᵐ ω ∂Q₀, 0 < d ω ∧ ∀ r ∈ Icc a T, M r ω = D r ω / d ω) →
    let c := Real.exp (A₀ - L) / (2 : ℝ) ^ (1 + κ)
    Q₀ {ω | ∃ r ∈ Icc a T, M r ω < c * (m + (r - a)) ^ (1 + κ)} ≤
      Q₀ {ω | ∃ i ≤ N, Real.log (M (t i) ω / h i) < A₀ - b * i} +
        ENNReal.ofReal (Real.exp (-L) / (1 - Real.exp (-β))) := by
  intro Q Q₀ hM c
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  let BadG : Set Ω := {ω | ∃ i ≤ N, Real.log (M (t i) ω / h i) < A₀ - b * i}
  let BadC (i : ℕ) : Set Ω := if i ∈ Finset.Ioc 0 N then
    {ω | ∃ r ∈ Icc (t i) (t (i - 1)), D r ω < Real.exp (-(L + β * i)) * D (t i) ω} else ∅
  have htI (i : ℕ) (hi : i ≤ N) : t i ∈ Icc a T := by
    rw [← hTN, ← hT₀]
    exact ⟨ht hi, ht (Nat.zero_le i)⟩
  have hCell (i : ℕ) : Q₀ (BadC i) ≤ ENNReal.ofReal (Real.exp (-(L + β * i))) := by
    by_cases hi : i ∈ Finset.Ioc 0 N
    · have hiN := (Finset.mem_Ioc.mp hi).2
      have hij := (Nat.sub_le i 1).trans hiN
      simp only [BadC, if_pos hi]
      exact likelihoodMeasure_cond_interval_downcrossing_le F hD (ht (Nat.sub_le i 1))
        (htI (i - 1) hij).2 hD₀
        (fun ω => (hCont ω).mono (Icc_subset_Icc (htI i hiN).1 (htI (i - 1) hij).2))
        hDT (Real.exp_nonneg _) (F.mono (htI i hiN).1 _ hE) hEQ
    · rw [show BadC i = ∅ from if_neg hi, measure_empty]
      exact zero_le _
  have hSum : (∑' i : ℕ, Q₀ (BadC i)) ≤ ENNReal.ofReal (Real.exp (-L) / (1 - Real.exp (-β))) := by
    refine (ENNReal.tsum_le_tsum hCell).trans_eq ?_
    have hρ₀ := Real.exp_nonneg (-β)
    have hρ₁ : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
    have he (i : ℕ) : Real.exp (-(L + β * i)) = Real.exp (-L) * Real.exp (-β) ^ i := by
      rw [neg_add, Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      ring
    simp_rw [he]
    have hs := (summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (Real.exp (-L))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs,
      tsum_mul_left, tsum_geometric_of_lt_one hρ₀ hρ₁, div_eq_mul_inv]
  have hPosAll : ∀ᵐ ω ∂Q₀, ∀ i ≤ N, 0 < D (t i) ω := by
    rw [ae_all_iff]
    exact fun i => ae_all_iff.mpr fun hi =>
      cond_absolutelyContinuous.ae_le (likelihood_density_pos_ae F hD (htI i hi).2 hD₀ hDT)
  have hSub : {ω | ∃ r ∈ Icc a T, M r ω < c * (m + (r - a)) ^ (1 + κ)}
      ≤ᵐ[Q₀] (BadG ∪ ⋃ i, BadC i : Set Ω) := by
    filter_upwards [hM, hPosAll] with ω hMass hPos hBad
    by_contra! hNo
    obtain ⟨r, hr, hBad⟩ := hBad
    have hr' : r ∈ Icc (t N) (t 0) := by simpa only [hTN, hT₀] using hr
    obtain ⟨i, hi, hri⟩ := exists_dyadic_enclosing_cell hN ht hr'
    have hiN := (Finset.mem_Ioc.mp hi).2
    have hiN' := (Nat.sub_le i 1).trans hiN
    have hg : A₀ - b * i ≤ Real.log (M (t i) ω / h i) := by
      apply le_of_not_gt
      intro hgi
      exact hNo (Or.inl ⟨i, hiN, hgi⟩)
    have hDown : Real.exp (-(L + β * i)) * D (t i) ω ≤ D r ω := by
      apply le_of_not_gt
      intro hDown
      apply hNo (Or.inr (mem_iUnion.mpr ⟨i, ?_⟩))
      simp only [BadC, if_pos hi]
      exact ⟨r, hri, hDown⟩
    have hGpos : 0 < M (t i) ω / h i := by
      rw [hMass.2 _ (htI i hiN)]
      exact div_pos (div_pos (hPos i hiN) hMass.1) (hh i hiN)
    have hGridMass : Real.exp (A₀ - b * i) * h i ≤ M (t i) ω :=
      (le_div_iff₀ (hh i hiN)).mp ((Real.exp_le_exp.mpr hg).trans_eq (Real.exp_log hGpos))
    have hProd : Real.exp (-(L + β * i)) * M (t i) ω ≤ M r ω := by
      rw [hMass.2 _ hr, hMass.2 _ (htI i hiN), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hDown hMass.1.le
    have hScale : m + (r - a) ≤ 2 * h i := by
      linarith [hri.2, hgrid (i - 1) hiN', hMesh i hi]
    have hScale₀ : 0 ≤ m + (r - a) := by linarith [hr.1]
    have hExpCost : Real.exp (A₀ - L) * h i ^ (1 + κ) ≤
        Real.exp (-(L + β * i)) * (Real.exp (A₀ - b * i) * h i) := by
      calc
        _ = Real.exp (A₀ - L + Real.log (h i) * (1 + κ)) := by
          rw [Real.rpow_def_of_pos (hh i hiN), Real.exp_add]
        _ ≤ Real.exp (-(L + β * i) + (A₀ - b * i + Real.log (h i))) := by
          apply Real.exp_le_exp.mpr
          rw [hlog i hiN]
          nlinarith [mul_le_mul_of_nonneg_right hExp (Nat.cast_nonneg i)]
        _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log (hh i hiN)]
    have hGoal : c * (m + (r - a)) ^ (1 + κ) ≤ Real.exp (A₀ - L) * h i ^ (1 + κ) := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hScale₀ hScale (by positivity))
        (by dsimp only [c]; positivity)).trans_eq ?_
      dsimp only [c]
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (hh i hiN).le]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) (1 + κ)).ne']
    exact (not_lt_of_ge (hGoal.trans (hExpCost.trans
      ((mul_le_mul_of_nonneg_left hGridMass (Real.exp_nonneg _)).trans hProd)))) hBad
  exact (measure_mono_ae hSub).trans
    ((measure_union_le _ _).trans (add_le_add_left ((measure_iUnion_le BadC).trans hSum) _))

end SBM

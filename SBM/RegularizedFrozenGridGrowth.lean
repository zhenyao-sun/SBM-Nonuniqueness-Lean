import SBM.RegularizedFrozenScreenedReward
import SBM.DyadicScreenedLogGrowth
import SBM.FrozenConditionalLogTail

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 3900000 in
/-- The actual ordered frozen replay gap has the dyadic logarithmic
lower bound from the screened entropy reward and the joint screen
prefix estimate. The offset can be fixed before the grid is chosen. -/
theorem RegularizedReplayState.frozen_grid_log_growth
    {K ε ε' δ B R z C : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hB : B ≤ ε * R) (hR : 0 < R) (hz : 0 < z) (hzK : z ≤ Real.exp (-(K / 2)) / K)
    (hLoss : 5 * ε + ε' ≤ 4 - Real.log 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1)
    (hC : 0 ≤ C) (hΔB : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x))
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    (hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) :
    ∃ K₀ ≥ (0 : ℝ),
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : StochasticBasis Ω P} {W : WhiteNoise F},
    ∀ {η a T A₀ : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ r ω, 0 ≤ D r ω) (hMean : (∫ ω, D T ω ∂P) = 1)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    {d : Ω → ℝ} (hd : ∀ᵐ ω ∂P, ω ∈ E → 0 < d ω)
    (hDgap : ∀ r ∈ Icc a T, ∀ᵐ ω ∂P, ω ∈ E →
      D r ω = d ω * ∫ x, U.field ω r x - V.field ω r x),
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let M (r : ℝ) (ω : Ω) := ∫ x, U.field ω r x - V.field ω r x
    let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * R) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
    4 ≤ (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 →
    ∀ (N : ℕ) (t h : ℕ → ℝ) (center : ℝ) {a₀ : ℝ},
      (∀ i, t i ∈ Icc a T) → Antitone t → (∀ i ≤ N, 0 < h i) →
      (∀ i ∈ Finset.Ioc 0 N, h (i - 1) = 2 * h i ∧ t (i - 1) = t i + h i) →
      (∀ i ∈ Finset.Ioc 0 N, η / Real.sqrt (h i) ≤ (K ^ 5)⁻¹) →
      (∀ᵐ ω ∂Q₀, a₀ ≤ Real.log (M (t N) ω / h N)) →
      (let ρ := fun i => normalizedGapMeasure (fun ω x => U.field ω (t i) x - V.field ω (t i) x) E
       let Γ := fun i ω => Real.log (M (t i) ω / h i)
       let Y := fun i ω => (∫ x, Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt (h i)) ^ 2) *
         V.field ω (t i) x) / h i
       let R₂ := fun i ω => (∫ x, (x - center) ^ 2 ∂ρ i ω) / h i
       (∀ i ≤ N, ∀ᵐ ω ∂Q₀, Integrable (fun x => (x - center) ^ 2) (ρ i ω)) →
       Q₀ {ω | ∃ i ≤ N, Γ i ω < min a₀ (Real.log z) - (5 + 5 * ε + K₀) - (5 * ε + ε') * i} ≤
         Q₀ {ω | ∃ n ≤ N + 1, B * n < ∑ j ∈ Finset.range n, (Y j ω + R₂ j ω)} + ENNReal.ofReal (δ / 3)) := by
  obtain ⟨K₀, hK₀, hGrowth⟩ := dyadic_screened_log_growth_probability (zero_le_one.trans hK) hε hε' hδ
  refine ⟨K₀, hK₀, ?_⟩
  intro Ω mΩ P _ F W η a T A₀ hη ha f hf hfI Bf hBf U V hInitU hInitV hSupU hSupV hPosU hPosV hOrd
    D hD hD₀ hMean E hE hEQ d hd hDgap Q Q₀ M c hReward N t h center a₀ ht htAnti hh hMesh hηK hStart ρ Γ Y R₂ hρ
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hMean
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀P := hQ₀Q.trans hQP
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  let G (i : ℕ) := F.filtration (t i)
  let Λ (i : ℕ) (ω : Ω) := min K (Real.log (D (t (i - 1)) ω / D (t i) ω))
  have hDpos (i : ℕ) : ∀ᵐ ω ∂Q₀, 0 < D (t i) ω :=
    hQ₀Q.ae_le (likelihood_density_pos_ae F.filtration hD (ht i).2 hD₀ hMean)
  have hMpos (i : ℕ) : ∀ᵐ ω ∂Q₀, 0 < M (t i) ω := by
    filter_upwards [hDpos i, hE₀, hQ₀P.ae_le hd, hQ₀P.ae_le (hDgap (t i) (ht i))] with ω hdp hE hd hg
    rw [hg hE] at hdp
    exact pos_of_mul_pos_right hdp (hd hE).le
  have hE' (i : ℕ) : MeasurableSet[F.filtration (t i)] E :=
    F.filtration.mono (ht i).1 _ hE
  have hLog (i : ℕ) (hi : i ∈ Finset.Ioc 0 N) :=
    condExp_tilted_log_bounds_on_initial_event F.filtration hD (htAnti (Nat.sub_le i 1))
      (ht (i - 1)).2 hD₀ hMean (zero_le_one.trans hK) (hE' i) hEQ
  have hPoint (i : ℕ) (hi : i ∈ Finset.Ioc 0 N) : ∀ᵐ ω ∂Q₀,
      Γ i ω ≤ Real.log z → Y i ω + R₂ i ω ≤ R → 4 ≤ Q₀[Λ i | G i] ω := by
    have hiN := (Finset.mem_Ioc.mp hi).2
    have hti := (hMesh i hi).2
    have hTime (r : ℝ) (hr : r ∈ Ioc 0 (t i + h i)) : r ∈ Ioc 0 T :=
      ⟨hr.1, (hr.2.trans_eq hti.symm).trans (ht (i - 1)).2⟩
    have hRwd := U.frozen_screened_entropy_reward hη (ha.trans_le (ht i).1) (hh i hiN) center
      hf hfI hBf V hInitU hInitV
      (fun ω r x hp hnot => hSupU ω r x hp (fun h => hnot ⟨⟨h.1.1, h.1.2.trans (ht i).1⟩, h.2⟩))
      (fun ω r x hp hnot => hSupV ω r x hp (fun h => hnot ⟨⟨h.1.1, h.1.2.trans (ht i).1⟩, h.2⟩))
      (fun ω r x hr => hPosU ω r x (hTime r hr)) (fun ω r x hr => hPosV ω r x (hTime r hr))
      (fun r hr => hOrd r ⟨(ht i).1.trans hr.1, (hr.2.trans_eq hti.symm).trans (ht (i - 1)).2⟩)
      (hti ▸ (ht (i - 1)).2) hD hD₀ hMean (hE' i) hEQ hd (hDgap (t i) (ht i))
      (hDgap (t i + h i) (hti ▸ ht (i - 1))) hz.le hK hR hzK (hηK i hi)
      hφ hφI hφ₀ hφB hC hΔB hcore hsupp (hρ i hiN)
    have hRwd' : ∀ᵐ ω ∂Q₀, M (t i) ω / h i ≤ z → Y i ω ≤ R → R₂ i ω ≤ R →
        (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 ≤
          Q₀[Λ i | G i] ω := by
      simpa only [M, Y, R₂, ρ, Λ, G, ← hti] using hRwd
    have hY₀ (ω : Ω) : 0 ≤ Y i ω := div_nonneg
      (integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _)
        (hPosV ω (t i) x ⟨ha.trans_le (ht i).1, (ht i).2⟩)) (hh i hiN).le
    have hR₂₀ (ω : Ω) : 0 ≤ R₂ i ω :=
      div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hh i hiN).le
    filter_upwards [hRwd', hMpos i] with ω hRw hMp hΓ hScr
    have hGap : M (t i) ω / h i ≤ z := by
      have hh' := (Real.log_le_log_iff (div_pos hMp (hh i hiN)) hz).mp hΓ
      exact hh'
    exact hReward.trans (hRw hGap (le_trans (le_add_of_nonneg_right (hR₂₀ ω)) hScr)
      (le_trans (le_add_of_nonneg_left (hY₀ ω)) hScr))
  have hStep (i : ℕ) (hi : i ∈ Finset.Ioc 0 N) : ∀ᵐ ω ∂Q₀,
      Λ i ω - Real.log 2 ≤ Γ (i - 1) ω - Γ i ω := by
    have hiN := (Finset.mem_Ioc.mp hi).2
    filter_upwards [hMpos i, hMpos (i - 1), hE₀, hQ₀P.ae_le hd,
      hQ₀P.ae_le (hDgap (t i) (ht i)), hQ₀P.ae_le (hDgap (t (i - 1)) (ht (i - 1)))]
      with ω hp hpp hE hd hdi hdp
    have he : D (t (i - 1)) ω / D (t i) ω = M (t (i - 1)) ω / M (t i) ω := by
      rw [hdp hE, hdi hE]
      exact mul_div_mul_left _ _ (hd hE).ne'
    have heL : Γ (i - 1) ω - Γ i ω =
        Real.log (M (t (i - 1)) ω / M (t i) ω) - Real.log 2 := by
      dsimp only [Γ]
      rw [(hMesh i hi).1, Real.log_div hpp.ne' (mul_ne_zero (by norm_num) (hh i hiN).ne'),
        Real.log_div hp.ne' (hh i hiN).ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (hh i hiN).ne',
        Real.log_div hpp.ne' hp.ne']
      ring
    rw [heL, sub_le_sub_iff_right]
    exact (min_le_right _ _).trans_eq (congrArg Real.log he)
  refine hGrowth Q₀ G (fun _ _ hz => F.filtration.mono (htAnti hz)) (fun i => F.filtration.le (t i))
    N Γ Λ (fun i ω => Y i ω + R₂ i ω) hR hB hLoss (fun j hj => ?_)
    (fun j hj => ae_of_all _ fun _ => min_le_left _ _)
    (fun j hj u hu => ?_) (fun i hi => (hLog i hi).2.1)
    hPoint hStep (fun j hj => ae_of_all _ fun ω => ?_) hStart
  · simpa only [Λ, G, Nat.add_one_sub_one] using
      (measurable_const.min (Real.measurable_log.comp
        ((hD.adapted (t j)).measurable.div
          ((hD.adapted (t (j + 1))).mono (F.filtration.mono (htAnti (Nat.le_succ j)))).measurable)))
  · exact (hLog (j + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)).2.2 u hu
  · exact add_nonneg (div_nonneg
      (integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _)
        (hPosV ω (t j) x ⟨ha.trans_le (ht j).1, (ht j).2⟩)) (hh j hj).le)
      (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hh j hj).le)

end SBM

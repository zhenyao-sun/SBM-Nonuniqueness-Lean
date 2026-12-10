import SBM.FrozenGrowthGrid
import SBM.FrozenGrowthParameters
import SBM.FrozenDyadicIntervalGrowth
import SBM.RegularizedFrozenGridGrowth
import SBM.RegularizedFrozenDyadicScreenPrefix
import SBM.FrozenGapDensityStop

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 5400000 in
/-- Uniform power-law growth of the actual selected frozen gap.
The lower-bound constant and regularization cutoff depend only on
the initial screen and moment bounds, the target exponent and the
allowed failure probability. -/
theorem exists_regularizedFrozen_power_growth
    {κ δ B C a₀ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hB : 0 ≤ B) (hC : 0 ≤ C) (ha₀ : 0 < a₀) :
    ∃ c ξ : ℝ, 0 < c ∧ 0 < ξ ∧
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : StochasticBasis Ω P} {W : WhiteNoise F},
    ∀ {η a A₀ : ℝ}, 0 ≤ η → 0 < a →
    ∀ (N : ℕ), 0 < N →
    let m := frozenGrowthScale N N
    let T := a + 1 - m
    η / Real.sqrt m ≤ ξ →
    ∀ {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
      (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf)),
      (∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x) →
      (∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x) →
      (∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → U.control ω r y = 0) →
      (∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → V.control ω r y = 0) →
      (∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x) →
      (∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x) →
      (∀ r ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x) →
      ∀ (k : PredictableL2 F),
      k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
        regularizedCoeff η (U.field p.1 p.2.1 p.2.2) -
          regularizedCoeff η (V.field p.1 p.2.1 p.2.2))) →
      ∀ {D : ℝ → Ω → ℝ}, Martingale D F.filtration P → (∀ r ω, 0 ≤ D r ω) →
      (∫ ω, D T ω ∂P) = 1 → MemLp (D T) 2 P →
      (∀ ω, D a ω = 1) → (∀ ω, ContinuousOn (D · ω) (Icc a T)) →
      (∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
        (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0)) →
      ∀ {E : Set Ω}, MeasurableSet[F.filtration a] E → P E ≠ 0 → likelihoodMeasure P (D T) E ≠ 0 →
      ∀ {d : Ω → ℝ}, StronglyMeasurable[F.filtration a] d →
      ∀ {L₀ : ℝ}, 0 ≤ L₀ → (∀ ω, ‖d ω‖ ≤ L₀) →
      (∀ ω, 0 ≤ d ω) → (∀ ω ∈ E, 0 < d ω) →
      (∀ r ∈ Icc a T, D r =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k r ω) →
      (∀ r ∈ Icc a T, ∀ᵐ ω ∂P, (d ω ≠ 0 ∨ ω ∈ E) →
        D r ω = d ω * ∫ x, U.field ω r x - V.field ω r x) →
      ∀ (M : ℝ → Ω → ℝ) (center : ℝ),
      let Q := likelihoodMeasure P (D T)
      let Q₀ := Q[|E]
      let ρ₀ := normalizedGapMeasure (fun ω x => U.field ω a x - V.field ω a x) E
      let t := frozenGrowthTime a N
      let h := frozenGrowthScale N
      (∀ᵐ ω ∂Q₀, a₀ * m ≤ ∫ x, U.field ω a x - V.field ω a x) →
      (∀ᵐ ω ∂Q₀, Integrable (fun x => (x - center) ^ 4) (ρ₀ ω) ∧
        (∫ x, (x - center) ^ 4 ∂ρ₀ ω) ≤ C * m ^ 2) →
      (∀ n ≤ N + 1, ∀ᵐ ω ∂Q₀,
        (∑ j ∈ Finset.range n, (∫ x, heatFlow
          (fun y => Real.exp (-(3 / 16 : ℝ) * ((y - center) / Real.sqrt (h j)) ^ 2))
          (t j - a) x * V.field ω a x) / h j) ≤ B * n) →
      (∀ᵐ ω ∂Q₀, ∀ r ∈ Icc a T, M r ω = D r ω / d ω) →
      Q₀ {ω | ∃ r ∈ Icc a T, M r ω < c * (m + (r - a)) ^ (1 + κ)} ≤ ENNReal.ofReal δ := by
  obtain ⟨ε, β, A, R, L, K, z, ξ, hε, hβ, hA, hR, hK, hz, hξ,
    hGap, hExp, hRBound, hVar, hTail, hzK, hξK, φ, C₀, hφ, hφI, hC₀,
    hφB, hcore, hsupp, hΔB, hReward⟩ := exists_frozen_growth_parameters hκ hδ hB hC
  obtain ⟨K₀, hK₀, hLocal⟩ := RegularizedReplayState.frozen_grid_log_growth
    (by linarith : 1 ≤ K) hε hε hδ hRBound hR hz hzK.le
    (by linarith : 5 * ε + ε ≤ 4 - Real.log 2)
    hφ hφI (fun x => (hφB x).1) (fun x => (hφB x).2) hC₀ hΔB hcore hsupp
  let A₁ := min (Real.log a₀) (Real.log z) - (5 + 5 * ε + K₀)
  let c := Real.exp (A₁ - L) / (2 : ℝ) ^ (1 + κ)
  have hcp : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, ξ, hcp, hξ, ?_⟩
  intro Ω mΩ P _ F W η a A₀ hη ha N hN m T hηm f hf hfI Bf hBf U V hInitU hInitV hSupU hSupV
    hPosU hPosV hOrd k hk D hD hD₀ hDT hD₂ hDa hDcont hDm E hE hEP hEQ d hd L₀ hL₀
    hdL hd₀ hdE hDnoise hDgap M center Q Q₀ ρ₀ t h hStart hQuartic hScreen hM
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀P := hQ₀Q.trans hQP
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  have ht (j : ℕ) : t j ∈ Icc a T := frozenGrowthTime_mem a N j
  have hTN : t N = a := (frozenGrowthTime_endpoints a N).1
  have hT₀ : t 0 = T := (frozenGrowthTime_endpoints a N).2
  have haT := (ht 0).1.trans (ht 0).2
  have hh (j : ℕ) : 0 < h j := frozenGrowthScale_pos N j
  have hm : 0 < m := hh N
  let S (j : ℕ) (x : ℝ) := Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt (h j)) ^ 2)
  have hSC (j : ℕ) : Continuous (S j) := by dsimp [S]; fun_prop
  have hSI (j : ℕ) : Integrable (S j) := by
    have hg := (integrable_exp_neg_mul_sq (div_pos (by norm_num : 0 < (3 / 16 : ℝ)) (hh j))).comp_add_right (-center)
    convert hg using 1
    funext x
    dsimp only [S, Function.comp_apply]
    congr 1
    rw [div_pow, Real.sq_sqrt (hh j).le]
    ring
  have hS₀ (j : ℕ) (x : ℝ) : 0 ≤ S j x := Real.exp_nonneg _
  have hS₁ (j : ℕ) (x : ℝ) : S j x ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  let δc := min (1 / 2 : ℝ) (δ / 12)
  have hδc : 0 < δc := lt_min (by norm_num) (by positivity)
  have hδc₁ : δc < 1 := (min_le_left ..).trans_lt (by norm_num)
  obtain ⟨τ, hτ, hτI, hCap, hHit⟩ := exists_frozen_gap_lower_stop haT hδc₁ hDa
    (fun r _ => (hD.adapted r).measurable) hDcont
  have hStop : Q₀ {ω | τ ω < T} ≤ ENNReal.ofReal (δ / 6) := by
    have hs := likelihoodMeasure_cond_interval_downcrossing_le F.filtration hD haT le_rfl hD₀ hDcont hDT
      (c := 2 * δc) (by positivity) hE hEQ
    have hSub : {ω | τ ω < T} ⊆ {ω | ∃ r ∈ Icc a T, D r ω < (2 * δc) * D a ω} := by
      intro ω hω
      refine ⟨τ ω, hτI ω, ?_⟩
      rw [hDa ω, mul_one]
      exact (hHit ω hω).trans_lt (by linarith)
    apply ((measure_mono hSub).trans hs).trans
    apply ENNReal.ofReal_le_ofReal
    have hc : δc ≤ δ / 12 := min_le_right _ _
    linarith
  have hQuartic' := hQuartic
  have hR := U.frozen_dyadic_gap_moment_prefix hη hf hfI hBf V ha hSupU hSupV
    (fun q hq ω x => hPosU ω q x ⟨ha.trans_le hq.1, hq.2⟩)
    (fun q hq ω x => hPosV ω q x ⟨ha.trans_le hq.1, hq.2⟩)
    hOrd hD hD₀ hDT hE hEQ hL₀ hd hdL hdE
    (fun q hq => (hDgap q hq).mono fun _ h hw => h (Or.inr hw))
    N t h ht (fun i _ => hh i) (fun _ hi _ hj => frozenGrowthScale_div N hi hj)
    (fun _ _ _ hj => frozenGrowthScale_antitone N hj)
    (fun i _ j _ => frozenGrowthTime_sub a N i j) center hC (by simpa only [hTN] using hQuartic')
  let ρ (j : ℕ) := normalizedGapMeasure (fun ω x => U.field ω (t j) x - V.field ω (t j) x) E
  have hρ₂ (j : ℕ) (hj : j ≤ N) : ∀ᵐ ω ∂Q₀, Integrable (fun x => (x - center) ^ 2) (ρ j ω) := by
    filter_upwards [(hR.1 j hj).2.2] with ω hi
    haveI : IsFiniteMeasure (ρ j ω) := ⟨(normalizedGapMeasure_univ_le _ _ _).trans_lt ENNReal.one_lt_top⟩
    exact ((integrable_const (1 : ℝ)).add hi).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (x - center) ^ 2 ≤ 1 + (x - center) ^ 4
      nlinarith [sq_nonneg ((x - center) ^ 2 - 1 / 2)])
  let Y (j : ℕ) (ω : Ω) := (∫ x, S j x * V.field ω (t j) x) / h j
  let R₂ (j : ℕ) (ω : Ω) := (∫ x, (x - center) ^ 2 ∂ρ j ω) / h j
  let Board := 2 * (B + 1 / 2 + (4 * C + 7) + A)
  have hPrefix : Q₀ {ω | ∃ n ≤ N + 1, Board * n < ∑ j ∈ Finset.range n, (Y j ω + R₂ j ω)}
      ≤ ENNReal.ofReal (δ / 3) := by
    have hp := U.frozen_dyadic_screen_prefix_probability hη ha haT hf hfI hBf V hInitV hSupU hSupV
      hPosU hPosV hOrd k hk hd hL₀ hdL hd₀ hD hD₀ hD₂ hDT (ae_of_all _ hDa)
      hDm hDnoise hE hEP hEQ hdE hDgap hτ hτI hδc hCap N t h S ht
      (fun j _ => by dsimp only [t, h, frozenGrowthTime, m]; linarith) (fun i _ => hh i)
      (fun _ hi _ hj => frozenGrowthScale_div N hi hj) (fun _ _ _ hj => frozenGrowthScale_antitone N hj)
      (fun i _ j _ => frozenGrowthTime_sub a N i j)
      (fun j _ => hSC j) (fun j _ => hSI j) (fun j _ => hS₀ j) (fun j _ => hS₁ j)
      center hB hC hA (by simpa only [hTN] using hQuartic) hScreen
    refine hp.trans ((add_le_add hStop (ENNReal.ofReal_le_ofReal hVar)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hStartLog : ∀ᵐ ω ∂Q₀, Real.log a₀ ≤ Real.log ((∫ x, U.field ω (t N) x - V.field ω (t N) x) / h N) := by
    filter_upwards [hStart] with ω hw
    rw [hTN]
    exact Real.log_le_log ha₀ ((le_div_iff₀ hm).mpr hw)
  have hGrid := hLocal hη ha hf hfI hBf U V hInitU hInitV hSupU hSupV hPosU hPosV hOrd
    hD hD₀ hDT hE hEQ (ae_of_all _ hdE)
    (fun r hr => (hDgap r hr).mono fun _ h hw => h (Or.inr hw))
    hReward
  have hηstep (i : ℕ) (hi : i ∈ Finset.Ioc 0 N) : η / Real.sqrt (h i) ≤ (K ^ 5)⁻¹ := by
    rw [← hξK]
    exact (div_le_div_of_nonneg_left hη (Real.sqrt_pos.mpr hm)
      (Real.sqrt_le_sqrt (frozenGrowthScale_antitone N (Finset.mem_Ioc.mp hi).2))).trans hηm
  have hGrid' := hGrid N t h center ht (frozenGrowthTime_antitone a N) (fun i _ => hh i)
    (fun i hi => ⟨frozenGrowthScale_prev N hi, frozenGrowthTime_prev a N hi⟩) hηstep hStartLog hρ₂
  have hMrel : ∀ᵐ ω ∂Q₀, 0 < d ω ∧ ∀ r ∈ Icc a T, M r ω = D r ω / d ω := by
    filter_upwards [hM, hE₀] with ω hω he
    exact ⟨hdE ω he, hω⟩
  have hCont := selected_frozen_dyadic_interval_growth F.filtration hD hD₀ hDcont hDT hE hEQ
    M N hN t h (frozenGrowthTime_antitone a N) hTN hT₀ hm hκ hβ
    (b := 5 * ε + ε) (A₀ := A₁) (L := L) (by linarith [hExp]) (fun i _ => hh i)
    (fun _ hi => frozenGrowthScale_log N hi) (fun _ _ => rfl)
    (fun _ hi => frozenGrowthScale_prev N hi) hMrel
  have hSame : ∀ᵐ ω ∂Q₀, ∀ i ≤ N, M (t i) ω = ∫ x, U.field ω (t i) x - V.field ω (t i) x := by
    rw [ae_all_iff]
    exact fun i => ae_all_iff.mpr fun _ => by
      filter_upwards [hMrel, hE₀, hQ₀P.ae_le (hDgap (t i) (ht i))] with ω hM he hDi
      rw [hM.2 _ (ht i), hDi (Or.inr he), mul_div_cancel_left₀ _ hM.1.ne']
  have hCompare : {ω | ∃ i ≤ N, Real.log (M (t i) ω / h i) < A₁ - (5 * ε + ε) * i}
      ≤ᵐ[Q₀] {ω | ∃ i ≤ N, Real.log ((∫ x, U.field ω (t i) x - V.field ω (t i) x) / h i) <
        A₁ - (5 * ε + ε) * i} := by
    filter_upwards [hSame] with ω hw h
    obtain ⟨i, hi, hi'⟩ := h
    exact ⟨i, hi, hw i hi ▸ hi'⟩
  have hFinal := hCont.trans (add_le_add ((measure_mono_ae hCompare).trans
    (hGrid'.trans (add_le_add_right hPrefix _))) (ENNReal.ofReal_le_ofReal hTail))
  refine hFinal.trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end SBM

import SBM.RegularizedFrozenHeatPrefix
import SBM.RegularizedFrozenDyadicGapMoments
import SBM.DyadicStoppedPrefixProbability

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2600000 in
/-- The weighted lower field and normalized quadratic gap of the
actual frozen replays obey a uniform dyadic prefix probability
bound under selected terminal size bias. -/
theorem RegularizedReplayState.frozen_dyadic_screen_prefix_probability
    {η a T Bf A₀ : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f) (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω q y, 0 < q → (q, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → U.control ω q y = 0)
    (hSupV : ∀ ω q y, 0 < q → (q, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → V.control ω q y = 0)
    (hPosU : ∀ ω q x, q ∈ Ioc 0 T → 0 ≤ U.field ω q x)
    (hPosV : ∀ ω q x, q ∈ Ioc 0 T → 0 ≤ V.field ω q x)
    (hOrder : ∀ q ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, V.field ω q x ≤ U.field ω q x)
    (k : PredictableL2 F)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (U.field p.1 p.2.1 p.2.2) -
        regularizedCoeff η (V.field p.1 p.2.1 p.2.2))))
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {L : ℝ} (hL : 0 ≤ L) (hdL : ∀ ω, ‖d ω‖ ≤ L)
    (hd₀ : ∀ ω, 0 ≤ d ω)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ r ω, 0 ≤ D r ω) (hDT₂ : MemLp (D T) 2 P)
    (hMean : (∫ ω, D T ω ∂P) = 1) (hDa : D a =ᵐ[P] fun _ => 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hDnoise : ∀ q ∈ Icc a T, D q =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k q ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    (hdE : ∀ ω ∈ E, 0 < d ω)
    (hDgap : ∀ q ∈ Icc a T, ∀ᵐ ω ∂P, (d ω ≠ 0 ∨ ω ∈ E) →
      D q ω = d ω * ∫ x, U.field ω q x - V.field ω q x)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτB : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ) (hCap : ∀ ω r, r ∈ Icc a (τ ω) → δ ≤ D r ω)
    (N : ℕ) (t h : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (ht : ∀ j, t j ∈ Icc a T) (hLen : ∀ j ≤ N, t j - a ≤ h j)
    (hh : ∀ j ≤ N, 0 < h j)
    (hRatio : ∀ i ≤ N, ∀ j ≤ i, h i / h j = (1 / 2 : ℝ) ^ (i - j))
    (hOrd : ∀ i ≤ N, ∀ j ≤ i, h i ≤ h j)
    (hLag : ∀ i ≤ N, ∀ j ≤ i, t j - t i = h j - h i)
    (hφC : ∀ j ≤ N, Continuous (φ j)) (hφI : ∀ j ≤ N, Integrable (φ j))
    (hφ₀ : ∀ j ≤ N, ∀ x, 0 ≤ φ j x) (hφ₁ : ∀ j ≤ N, ∀ x, φ j x ≤ 1)
    (center : ℝ) {B C A : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 < A) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let ρ (j : ℕ) := normalizedGapMeasure (fun ω x => U.field ω (t j) x - V.field ω (t j) x) E
    let I (j : ℕ) (ω : Ω) := (∫ x, heatFlow (φ j) (t j - a) x * V.field ω a x) / h j
    let Y (j : ℕ) (ω : Ω) := (∫ x, φ j x * V.field ω (t j) x) / h j
    let R (j : ℕ) (ω : Ω) := (∫ x, (x - center) ^ 2 ∂ρ j ω) / h j
    (∀ᵐ ω ∂Q₀, Integrable (fun x => (x - center) ^ 4) (ρ N ω) ∧
      (∫ x, (x - center) ^ 4 ∂ρ N ω) ≤ C * h N ^ 2) →
    (∀ n ≤ N + 1, ∀ᵐ ω ∂Q₀, (∑ j ∈ Finset.range n, I j ω) ≤ B * n) →
    let K := B + 1 / 2 + (4 * C + 7)
    Q₀ {ω | ∃ n : ℕ, n ≤ N + 1 ∧ 2 * (K + A) * n <
      ∑ j ∈ Finset.range n, (Y j ω + R j ω)} ≤
      Q₀ {ω | τ ω < T} + ENNReal.ofReal (20 * (B + 1 / 2 + (4 * C + 6)) / A ^ 2) := by
  intro Q Q₀ ρ I Y R hInit hScreen K
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hMean
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  obtain ⟨hRi, hRm, hRV⟩ :=
    U.frozen_dyadic_gap_moment_prefix hη hf hfI hBf V ha hSupU hSupV
      (fun q hq ω x => hPosU ω q x ⟨ha.trans_le hq.1, hq.2⟩)
      (fun q hq ω x => hPosV ω q x ⟨ha.trans_le hq.1, hq.2⟩)
      hOrder hD hD₀ hMean hE hEQ hL hd hdL hdE
      (fun q hq => (hDgap q hq).mono fun _ h hE => h (Or.inr hE))
      N t h ht hh hRatio hOrd hLag center hC hInit
  have hI (j : ℕ) (hj : j ≤ N) : Integrable (I j) Q₀ := by
    have he := U.frozen_tilted_heat_mean_le hη ha (r := a) (H := t j) le_rfl (ht j).1 haT
      hf hfI hBf V hInitV hSupU hSupV hPosU hPosV hOrder k hk hd hdL hD (hD₀ T) hDT₂
      hDa hDnoise hE hEP (fun ω _ => hd₀ ω)
      (fun r hr => (hr.1.not_ge hr.2).elim) (hφC j hj) (hφI j hj) (hφ₀ j hj) (hφ₁ j hj)
    exact he.1.div_const _
  let b (j : ℕ) := ∫ ω, I j ω ∂Q₀
  have hb (j : ℕ) (hj : j ≤ N) : 0 ≤ b j :=
    integral_nonneg (fun ω => div_nonneg
      (integral_nonneg (fun x => mul_nonneg (heatFlow_nonneg_of_nonneg (hφ₀ j hj) _ _)
        (hPosV ω a x ⟨ha, haT⟩))) (hh j hj).le)
  have hbSum (n : ℕ) (hn : n ≤ N + 1) : (∑ j ∈ Finset.range n, b j) ≤ B * n := by
    rw [← integral_finset_sum _ fun j hj => hI j (by have hj' := Finset.mem_range.mp hj; omega)]
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono_ae (integrable_finset_sum _ fun j hj => hI j (by have hj' := Finset.mem_range.mp hj; omega))
        (integrable_const _) (hScreen n hn)
  have hZ (n : ℕ) (hn : n ≤ N + 1) : ∃ Z : Ω → ℝ, Measurable Z ∧
      Integrable (fun ω => Z ω ^ 2) Q₀ ∧ (∫ ω, Z ω ^ 2 ∂Q₀) ≤ 5 * (B + 1 / 2) * n ∧
      ∀ᵐ ω ∂Q₀, T ≤ τ ω → (∑ j ∈ Finset.range n, Y j ω) ≤
        (∑ j ∈ Finset.range n, I j ω) + (n : ℝ) / 2 + Z ω := by
    have hjN (j : ℕ) (hj : j < n) : j ≤ N := by omega
    obtain ⟨Z, hZm, hZi, hZB, hZY⟩ :=
      U.frozen_heat_prefix hη ha haT hf hfI hBf V hInitV hSupU hSupV hPosU hPosV hOrder
        k hk hd hdL hd₀ hD (hD₀ T) hDT₂ hMean hDa hDm hDnoise hE hEP hEQ
        (fun q hq => hDgap q ⟨hq.1.le, hq.2⟩) hτ hτB hδ hCap n t h b φ
        (fun j hj => ⟨(ht j).1, (ht j).2, hLen j (hjN j hj)⟩)
        (fun j hj => hh j (hjN j hj)) (fun j hj => hb j (hjN j hj))
        (fun i hi => hRatio i (hjN i hi)) (fun j hj => hφC j (hjN j hj))
        (fun j hj => hφI j (hjN j hj)) (fun j hj => hφ₀ j (hjN j hj)) (fun j hj => hφ₁ j (hjN j hj))
        (fun j hj => by
          change _ ≤ h j * ∫ ω, I j ω ∂Q₀
          simp only [I, integral_div]
          rw [mul_div_cancel₀ _ (hh j (hjN j hj)).ne'])
    refine ⟨Z, hZm, hZi, hZB.trans ?_, ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      nlinarith [hbSum n hn]
    · filter_upwards [hZY] with ω ho htω
      simpa only [Y, I, sub_self, show ∀ g : ℝ → ℝ, heatFlow g 0 = g from
        fun g => by funext x; simp [heatFlow], div_eq_inv_mul] using ho htω
  choose U₁ hU₁m hU₁i hU₁B hU₁S using hZ
  let U' (n : ℕ) := if hn : n ≤ N + 1 then U₁ n hn else 0
  let V' (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, (R j ω - ∫ υ, R j υ ∂Q₀)
  let G := {ω | T ≤ τ ω}
  have hG : MeasurableSet G := by
    have h := hτ.measurableSpace_le _ (hτ.measurableSet_lt' T)
    simpa [G, Set.compl_setOf, not_lt] using h.compl
  have hVm (n : ℕ) (hn : n ≤ N + 1) : Measurable (V' n) :=
    Finset.measurable_sum _ (fun j hj => (hRi j (by have hj' := Finset.mem_range.mp hj; omega)).1.sub_const _)
  have hVi (n : ℕ) (hn : n ≤ N + 1) : Integrable (fun ω => V' n ω ^ 2) Q₀ := by
    have hV₂ : MemLp (V' n) 2 Q₀ := memLp_finset_sum _ fun j hj =>
      (hRi j (by have hj' := Finset.mem_range.mp hj; omega)).2.1.sub (memLp_const _)
    exact hV₂.integrable_sq
  have hYm (j : ℕ) (hj : j < N + 1) : Measurable (Y j) := by
    have hm : Measurable (fun p : Ω × ℝ => φ j p.2 * V.field p.1 (t j) p.2) :=
      ((hφC j (by omega)).measurable.comp measurable_snd).mul
        ((V.field_predictable.mono F.predictable_le le_rfl).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable.div_const _
  have hX₀ (j : ℕ) (hj : j < N + 1) (ω : Ω) : 0 ≤ Y j ω + R j ω := by
    exact add_nonneg (div_nonneg (integral_nonneg fun x => mul_nonneg (hφ₀ j (by omega) x)
      (hPosV ω (t j) x ⟨ha.trans_le (ht j).1, (ht j).2⟩)) (hh j (by omega)).le)
      (div_nonneg (integral_nonneg fun x => sq_nonneg _) (hh j (by omega)).le)
  have hPS (n : ℕ) (hn : n ≤ N + 1) :
      ∀ᵐ ω ∂Q₀, ω ∈ G →
        (∑ j ∈ Finset.range n, (Y j ω + R j ω)) ≤ K * n + (U' n ω + V' n ω) := by
    have hRsum : (∑ j ∈ Finset.range n, ∫ ω, R j ω ∂Q₀) ≤ (4 * C + 7) * n := by
      calc
        _ ≤ ∑ j ∈ Finset.range n, (4 * C + 7) := Finset.sum_le_sum fun j hj =>
          hRm j (by have hj' := Finset.mem_range.mp hj; omega)
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    filter_upwards [hU₁S n hn, hScreen n hn] with ω hU hScr hg
    have he := hU hg
    simp only [Finset.sum_add_distrib, U', dif_pos hn, V', Finset.sum_sub_distrib, K]
    linarith
  have hP := dyadic_prefix_bad_probability_of_survival (N + 1) (fun j ω => Y j ω + R j ω) U' V' hG
    (fun j hj => (hYm j hj).add (hRi j (by omega)).1) (fun j hj => ae_of_all _ (hX₀ j hj))
    (by dsimp [K]; positivity : 0 ≤ K)
    (by positivity : 0 ≤ 5 * (B + 1 / 2)) (by positivity : 0 ≤ 5 * (4 * C + 6)) hA
    (fun n hn => by simpa only [U', dif_pos hn] using (hU₁m n hn).aestronglyMeasurable)
    (fun n hn => (hVm n hn).aestronglyMeasurable)
    (fun n hn => by simpa only [U', dif_pos hn] using hU₁i n hn)
    hVi (fun n hn => by simpa only [U', dif_pos hn] using hU₁B n hn) hRV hPS
  have hGc : Gᶜ = {ω | τ ω < T} := by ext ω; simp [G, not_le]
  rw [hGc] at hP
  refine hP.trans_eq ?_
  congr 2
  ring

end SBM

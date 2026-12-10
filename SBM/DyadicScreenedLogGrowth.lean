import SBM.SelectionConcentration
import SBM.SelectionDyadicLogGrowth

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

set_option maxHeartbeats 1650000 in
/-- The common prefix bound and one-step log reward imply an
exponentially shallow lower excursion on the whole dyadic grid.
The concentration offset is uniform in the number of observations. -/
theorem dyadic_screened_log_growth_probability
    {K ε ε' δ : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ {Ω : Type} [mΩ : MeasurableSpace Ω], ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
      ∀ (G : ℕ → MeasurableSpace Ω), Antitone G → (∀ j, G j ≤ mΩ) →
      ∀ (N : ℕ) (Γ Λ X : ℕ → Ω → ℝ) {a γ R B loss : ℝ},
      0 < R → B ≤ ε * R → 5 * ε + ε' ≤ 4 - loss →
      (∀ j < N, Measurable[G j] (Λ (j + 1))) →
      (∀ j < N, ∀ᵐ ω ∂Q, Λ (j + 1) ω ≤ K) →
      (∀ j < N, ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂Q,
        Q[{v | Λ (j + 1) v < -u}.indicator (fun _ => (1 : ℝ)) | G (j + 1)] ω ≤ Real.exp (-u)) →
      (∀ j ∈ Finset.Ioc 0 N, ∀ᵐ ω ∂Q, -1 ≤ Q[Λ j | G j] ω) →
      (∀ j ∈ Finset.Ioc 0 N, ∀ᵐ ω ∂Q, Γ j ω ≤ γ → X j ω ≤ R → 4 ≤ Q[Λ j | G j] ω) →
      (∀ j ∈ Finset.Ioc 0 N, ∀ᵐ ω ∂Q, Λ j ω - loss ≤ Γ (j - 1) ω - Γ j ω) →
      (∀ j ≤ N, ∀ᵐ ω ∂Q, 0 ≤ X j ω) → (∀ᵐ ω ∂Q, a ≤ Γ N ω) →
      Q {ω | ∃ i ≤ N, Γ i ω < min a γ - (5 + 5 * ε + C) - (5 * ε + ε') * i} ≤
        Q {ω | ∃ n ≤ N + 1, B * n < ∑ j ∈ Finset.range n, X j ω} + ENNReal.ofReal (δ / 3) := by
  obtain ⟨C, hC, hConc⟩ := SelectionConcentration.exists_segment_concentration hK hε' hδ
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ Q _ G hG hm N Γ Λ X a γ R B loss hR hB hGap hΛ hUpper hTail hμ₀ hμ hStep hX hΓ
  let X' := fun j => SelectionConcentration.centered Q (G (j + 1)) (Λ (j + 1))
  let Good : Set Ω := {ω | ∀ k < N, ∀ i ≤ k,
    -(ε' * ((k : ℝ) + 1) + C) ≤ SelectionConcentration.segment X' i (k + 1 - i) ω}
  let Bp : Set Ω := {ω | ∃ n ≤ N + 1, B * n < ∑ j ∈ Finset.range n, X j ω}
  have hGood : 1 - δ / 3 ≤ Q.real Good := hConc Q G hG hm (fun j => Λ (j + 1)) N hΛ hUpper hTail
  have hGoodM : MeasurableSet Good := by
    change MeasurableSet {ω | ∀ k < N, ∀ i ≤ k,
      -(ε' * ((k : ℝ) + 1) + C) ≤ SelectionConcentration.segment X' i (k + 1 - i) ω}
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun j hj => by
      have hj' := Finset.mem_range.mp hj
      exact ((hΛ (i + j) (by omega)).mono (hm _) le_rfl).sub
        (stronglyMeasurable_condExp.measurable.mono (hm _) le_rfl)
  have hb (j : ℕ) (ω : Ω) : 0 ≤ (if R < X j ω then (1 : ℝ) else 0) := by split <;> norm_num
  have hLocal₀ : ∀ᵐ ω ∂Q, ∀ j ∈ Finset.Ioc 0 N, -1 ≤ Q[Λ j | G j] ω := by
    rw [ae_all_iff]
    exact fun j => ae_all_iff.mpr fun hj => hμ₀ j hj
  have hLocal : ∀ᵐ ω ∂Q, ∀ j ∈ Finset.Ioc 0 N, Γ j ω ≤ γ → X j ω ≤ R → 4 ≤ Q[Λ j | G j] ω := by
    rw [ae_all_iff]
    exact fun j => ae_all_iff.mpr fun hj => hμ j hj
  have hLocalStep : ∀ᵐ ω ∂Q, ∀ j ∈ Finset.Ioc 0 N, Λ j ω - loss ≤ Γ (j - 1) ω - Γ j ω := by
    rw [ae_all_iff]
    exact fun j => ae_all_iff.mpr fun hj => hStep j hj
  have hXall : ∀ᵐ ω ∂Q, ∀ j ≤ N, 0 ≤ X j ω := by
    rw [ae_all_iff]
    exact fun j => ae_all_iff.mpr fun hj => hX j hj
  have hSub : {ω | ∃ i ≤ N, Γ i ω < min a γ - (5 + 5 * ε + C) - (5 * ε + ε') * i}
      ≤ᵐ[Q] (Bp ∪ Goodᶜ : Set Ω) := by
    filter_upwards [hLocal₀, hLocal, hLocalStep, hXall, hΓ] with ω h₀ hμ hstep hx hbase hbad
    by_contra! hNo
    let bad (j : ℕ) := if R < X j ω then (1 : ℝ) else 0
    have hBp : ω ∉ Bp := fun h => hNo (Or.inl h)
    have hGo : ω ∈ Good := by by_contra! h; exact hNo (Or.inr h)
    have hCount (k : ℕ) (hk : k ≤ N) : (∑ j ∈ Finset.range (k + 1), bad j) ≤ ε * (k + 1) := by
      have hS : (∑ j ∈ Finset.range (k + 1), X j ω) ≤ B * ((k + 1 : ℕ) : ℝ) :=
        le_of_not_gt (fun h => hBp ⟨k + 1, by omega, h⟩)
      have hp (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : bad j * R ≤ X j ω := by
        have hj' := Finset.mem_range.mp hj
        dsimp only [bad]
        split
        · simpa only [one_mul] using le_of_lt (show R < X j ω from ‹_›)
        · simpa only [zero_mul] using hx j (by omega)
      have hsum := Finset.sum_le_sum hp
      rw [← Finset.sum_mul] at hsum
      apply (le_of_mul_le_mul_right _ hR)
      exact hsum.trans (hS.trans (by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ (k : ℝ) + 1 by positivity)]))
    have hGoodμ (j : ℕ) (hj : j ∈ Finset.Ioc 0 N) (hγ : Γ j ω ≤ γ) : 4 - 5 * bad j ≤ Q[Λ j | G j] ω := by
      dsimp only [bad]
      by_cases hr : R < X j ω
      · simpa only [if_pos hr, mul_one, show (4 : ℝ) - 5 = -1 by norm_num] using h₀ j hj
      · simpa only [if_neg hr, mul_zero, sub_zero] using hμ j hj hγ (le_of_not_gt hr)
    have hSeg (i k : ℕ) (hik : i < k) (hk : k ≤ N) :
        -(ε' * (k : ℝ) + C) ≤ ∑ j ∈ Finset.Ioc i k, (Λ j ω - Q[Λ j | G j] ω) := by
      have he (j : ℕ) : X' j ω = Λ (j + 1) ω - Q[Λ (j + 1) | G (j + 1)] ω := rfl
      have hk' : k - 1 < N := by omega
      have hi' : i ≤ k - 1 := by omega
      have h := hGo (k - 1) hk' i hi'
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, SelectionConcentration.segment] at h
      have hCast : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast hk1
      rw [hCast] at h
      simp_rw [he] at h
      let F' (j : ℕ) := Λ j ω - Q[Λ j | G j] ω
      have heq : (∑ j ∈ Finset.Ioc i k, F' j) = ∑ j ∈ Finset.range (k - i), F' (i + j + 1) := by
        rw [← Finset.Ico_succ_succ_eq_Ioc, Finset.sum_Ico_eq_sum_range]
        change (∑ j ∈ Finset.range (k.succ - i.succ), F' (i.succ + j)) = _
        have hsub : k.succ - i.succ = k - i := by omega
        rw [hsub]
        exact Finset.sum_congr rfl fun j _ => congrArg F' (by omega)
      rw [heq]
      exact h
    have hg := dyadic_log_growth_of_segments (fun j => Γ j ω) (fun j => Λ j ω)
      (fun j => Q[Λ j | G j] ω) bad N hε.le hε'.le hC hGap hbase (fun j => hb j ω)
      hCount h₀ hGoodμ hstep hSeg
    obtain ⟨i, hi, hiBad⟩ := hbad
    exact (not_lt_of_ge (hg i hi)) hiBad
  have hGoodBad : Q Goodᶜ ≤ ENNReal.ofReal (δ / 3) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q Goodᶜ)]
    apply ENNReal.ofReal_le_ofReal
    change Q.real Goodᶜ ≤ δ / 3
    rw [measureReal_compl hGoodM, measureReal_univ_eq_one]
    linarith
  exact (measure_mono_ae hSub).trans ((measure_union_le _ _).trans (add_le_add_left hGoodBad _))

end SBM

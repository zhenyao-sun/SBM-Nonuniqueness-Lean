import SBM.WalshStoppingLocality
import SBM.WalshApproximation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem PredictableL2.eq_of_val_eq {g h : PredictableL2 F} (heq : g.val = h.val) :
    g = h := by
  cases g
  cases h
  cases heq
  rfl

private theorem WhiteNoise.walshIntegral_restrictTime_stop_ae_agrees (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (g : PredictableL2 F) (t : ℝ) :
    let k := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
    ∀ᵐ ω ∂P, t ≤ τ ω → W.walshProcess k t ω = W.walshProcess g t ω := by
  intro k
  have heq : k.restrictTime t = (g.restrictTime t).restrict {z | z.2.1 ≤ τ z.1}
      (F.predictable_throughStoppingTime hτ hτ₀) := by
    apply PredictableL2.eq_of_val_eq
    funext z
    change (timeCut Ω t).indicator ({z | z.2.1 ≤ τ z.1}.indicator g.val) z =
      {z | z.2.1 ≤ τ z.1}.indicator ((timeCut Ω t).indicator g.val) z
    by_cases ht : z ∈ timeCut Ω t <;> by_cases hs : z.2.1 ≤ τ z.1 <;>
      simp [Set.indicator, ht, hs]
  have hsupport (z : Ω × SpaceTime) (hz : t < z.2.1) : (g.restrictTime t).val z = 0 :=
    Set.indicator_of_notMem (fun hz' : z ∈ timeCut Ω t => hz.not_ge hz'.2.1.2) _
  filter_upwards [W.walshProcess_ae_eq k t, W.walshProcess_ae_eq g t,
    W.integral_restrict_throughStoppingTime_ae_agrees hτ hτ₀ (g.restrictTime t) t hsupport]
    with ω hk hg hω ht
  change W.walshProcess k t ω = W.walshIntegral.integral (k.restrictTime t) ω at hk
  change W.walshProcess g t ω = W.walshIntegral.integral (g.restrictTime t) ω at hg
  rw [hk, hg, heq]
  exact hω ht

private theorem WhiteNoise.walshProcess_restrict_stop_ae_constant_after (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (g : PredictableL2 F) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    let k := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
    ∀ᵐ ω ∂P, τ ω ≤ a → W.walshProcess k t ω = W.walshProcess k a ω := by
  intro k
  let A : Set Ω := {ω | τ ω ≤ a}
  let hA := hτ a
  let l := (k.restrictTime t).restrict (futureEvent A a) (F.predictable_futureEvent A a ha hA)
  have hval : l.val = 0 := by
    funext z
    by_cases hz : z ∈ futureEvent A a
    · have hn : ¬ z.2.1 ≤ τ z.1 := not_le_of_gt (hz.1.trans_lt hz.2.1)
      simp [l, k, PredictableL2.restrictTime, PredictableL2.restrict, Set.indicator, hz, hn]
    · exact Set.indicator_of_notMem hz _
  have hzero : W.walshIntegral.integral l = 0 := by
    simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 k k l
      (ae_of_all _ fun z => by rw [hval]; simp)
  have hcut : (k.restrictTime t).restrictTime a = k.restrictTime a := by
    apply PredictableL2.eq_of_val_eq
    funext z
    change (timeCut Ω a).indicator ((timeCut Ω t).indicator k.val) z =
      (timeCut Ω a).indicator k.val z
    by_cases hz : z ∈ timeCut Ω a
    · have hz' : z ∈ timeCut Ω t := ⟨hz.1, ⟨hz.2.1.1, hz.2.1.2.trans hat⟩, hz.2.2⟩
      simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    · simp [Set.indicator_of_notMem hz]
  have hlocal := W.integral_futureEvent (k.restrictTime t) A a ha hA
  change (W.walshIntegral.integral l : Ω → ℝ) =ᵐ[P] _ at hlocal
  rw [hzero, hcut] at hlocal
  filter_upwards [hlocal, W.walshProcess_ae_eq k t, W.walshProcess_ae_eq k a, Lp.coeFn_zero ℝ 2 P]
    with ω hl ht₁ ha₁ h0 hω
  change W.walshProcess k t ω = W.walshIntegral.integral (k.restrictTime t) ω at ht₁
  change W.walshProcess k a ω = W.walshIntegral.integral (k.restrictTime a) ω at ha₁
  rw [ht₁, ha₁]
  apply sub_eq_zero.mp
  have hmem : ω ∈ A := hω
  have h := h0.symm.trans hl
  rw [Set.indicator_of_mem hmem, Pi.zero_apply] at h
  exact h.symm

/-- A continuous modification of a Walsh process stopped at a
nonnegative stopping time has the Walsh representation with the
integrand restricted through that stop. -/
theorem WhiteNoise.exists_continuous_stopped_walshProcess (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (g : PredictableL2 F) :
    let k := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
    ∃ Y Z : ℝ → Ω → ℝ,
      (∀ ω, Continuous (fun t => Y t ω) ∧ Continuous (fun t => Z t ω)) ∧
      (∀ t ≥ 0, Measurable[F.filtration t] (Y t) ∧ Measurable[F.filtration t] (Z t)) ∧
      (∀ t, Y t =ᵐ[P] W.walshProcess g t) ∧
      (∀ t, Z t =ᵐ[P] W.walshProcess k t) ∧
      (∀ᵐ ω ∂P, ∀ t, Z t ω = Y (min t (τ ω)) ω) := by
  intro k
  obtain ⟨Y, hYm, hYeq, hYc⟩ := W.exists_continuous_walshProcess g
  obtain ⟨Z, hZm, hZeq, hZc⟩ := W.exists_continuous_walshProcess k
  refine ⟨Y, Z, fun ω => ⟨hYc ω, hZc ω⟩, fun t ht => ⟨hYm t ht, hZm t ht⟩, hYeq, hZeq, ?_⟩
  have hbefore (q : ℚ) : ∀ᵐ ω ∂P, (q : ℝ) ≤ τ ω → Z q ω = Y q ω := by
    filter_upwards [W.walshIntegral_restrictTime_stop_ae_agrees hτ hτ₀ g q,
      hYeq q, hZeq q] with ω hq hy hz hω
    rw [hz, hy]
    exact hq hω
  have hafter (a t : ℚ) : ∀ᵐ ω ∂P, τ ω ≤ (a : ℝ) → (a : ℝ) ≤ (t : ℝ) → Z t ω = Z a ω := by
    by_cases ht : (a : ℝ) ≤ (t : ℝ)
    · by_cases ha : 0 ≤ (a : ℝ)
      · filter_upwards [W.walshProcess_restrict_stop_ae_constant_after hτ hτ₀ g ha ht,
          hZeq a, hZeq t] with ω hh hza hzt hω _
        rw [hzt, hza]
        exact hh hω
      · exact ae_of_all _ fun ω hω => (ha ((hτ₀ ω).trans hω)).elim
    · exact ae_of_all _ fun _ _ h => (ht h).elim
  filter_upwards [ae_all_iff.mpr hbefore, ae_all_iff.mpr (fun a => ae_all_iff.mpr (hafter a))]
    with ω hpre hpost t
  have hleft (r : ℝ) (hr : r ≤ τ ω) : Z r ω = Y r ω := by
    let A := {t : ℝ | Z t ω = Y t ω}
    have hA : IsClosed A := isClosed_eq (hZc ω) (hYc ω)
    let S : Set ℝ := (fun q : ℚ => (q : ℝ)) '' {q : ℚ | (q : ℝ) ≤ τ ω}
    have hS : S ⊆ A := fun _ ⟨q, hq, hqr⟩ => hqr ▸ hpre q hq
    apply closure_minimal hS hA
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (sub_lt_self r hε)
    refine ⟨q, ⟨q, hqr.le.trans hr, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqr.le)]
    linarith
  by_cases ht : t ≤ τ ω
  · exact (hleft t ht).trans (by rw [min_eq_left ht])
  · have hlt := lt_of_not_ge ht
    obtain ⟨q', hq'⟩ := exists_rat_gt t
    let S := Set.range (fun q : ℚ => (q : ℝ)) ∩ Ioo (τ ω) (q' : ℝ)
    have hdense : Icc (τ ω) (q' : ℝ) ⊆ closure S := by
      rw [← closure_Ioo (hlt.trans hq').ne]
      apply closure_minimal _ isClosed_closure
      simpa only [S, inter_comm] using Rat.denseRange_cast.open_subset_closure_inter
        (isOpen_Ioo (a := τ ω) (b := (q' : ℝ)))
    have hconst : closure S ⊆ {r : ℝ | Z r ω = Z q' ω} := by
      apply closure_minimal _ (isClosed_eq (hZc ω) continuous_const)
      rintro _ ⟨⟨q, rfl⟩, hq⟩
      exact (hpost q q' hq.1.le hq.2.le).symm
    have heq := (hconst (hdense ⟨hlt.le, hq'.le⟩)).trans
      (hconst (hdense ⟨le_rfl, (hlt.trans hq').le⟩)).symm
    rw [min_eq_right hlt.le]
    exact heq.trans (hleft (τ ω) le_rfl)

/-- For any continuous version of the original Walsh process, its
stopped value is represented by the stopped Walsh integrand. -/
theorem WhiteNoise.walshProcess_stopped_ae_eq (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (g : PredictableL2 F) (Y : ℝ → Ω → ℝ)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    (t : ℝ) :
    W.walshProcess (g.restrict {z | z.2.1 ≤ τ z.1}
      (F.predictable_throughStoppingTime hτ hτ₀)) t =ᵐ[P] fun ω => Y (min t (τ ω)) ω := by
  obtain ⟨Y', Z, hcont, _, hY'e, hZe, hstop⟩ := W.exists_continuous_stopped_walshProcess hτ hτ₀ g
  have hrat (q : ℚ) : Y' q =ᵐ[P] Y q := (hY'e q).trans (hYe q).symm
  refine (hZe t).symm.trans ?_
  filter_upwards [hstop, ae_all_iff.mpr hrat] with ω hω hRat
  have heq : EqOn (fun r => Y' r ω) (fun r => Y r ω) (range (fun q : ℚ => (q : ℝ))) := by
    rintro _ ⟨q, rfl⟩
    exact hRat q
  exact (hω t).trans (heq.closure (hcont ω).1 (hYc ω) (Rat.denseRange_cast (min t (τ ω))))

end SBM

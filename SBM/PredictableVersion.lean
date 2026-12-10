import SBM.PredictableConvolution
import SBM.WalshConvolutionContinuity

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace SBM

private theorem exists_past_rational {E : Type} [PseudoMetricSpace E]
    (A : ℝ≥0 × ℝ → E) (hA : Continuous A) (p : ℝ≥0 × ℝ) (hp : 0 < p.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, (Real.toNNReal (q.1 : ℝ)) < p.1 ∧
      dist (A (Real.toNNReal (q.1 : ℝ), (q.2 : ℝ))) (A p) < ε := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hA.continuousAt ε hε
  have hlower : max 0 ((p.1 : ℝ) - δ) < p.1 :=
    max_lt (show 0 < (p.1 : ℝ) from hp) (sub_lt_self _ hδ)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hlower
  obtain ⟨y, hy₁, hy₂⟩ := exists_rat_btwn (show p.2 - δ < p.2 + δ by linarith)
  have hr₀ : 0 ≤ (r : ℝ) := ((le_max_left _ _).trans hr₁.le)
  have hcoe : ((Real.toNNReal (r : ℝ) : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr₀
  refine ⟨(r, y), ?_, hnear ?_⟩
  · exact_mod_cast (show ((Real.toNNReal (r : ℝ) : ℝ≥0) : ℝ) < p.1 by rwa [hcoe])
  · simp only [Prod.dist_eq, NNReal.dist_eq, Real.dist_eq, max_lt_iff, hcoe]
    exact ⟨abs_lt.mpr ⟨by linarith [(le_max_right 0 ((p.1 : ℝ) - δ)).trans_lt hr₁],
        by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem ae_tendsto_of_geometric_L2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (U : ℕ → Lp ℝ 2 P) (u : Lp ℝ 2 P)
    {C : ℝ} (hC : 0 ≤ C) (hU : ∀ n, dist (U n) u ≤ C * (1 / 2 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 (u ω)) := by
  let D n := U n - u
  have hm (n : ℕ) : AEMeasurable (fun ω => ‖D n ω‖ₑ) P := (Lp.aestronglyMeasurable (D n)).enorm
  have hI (n : ℕ) : (∫⁻ ω, ‖D n ω‖ₑ ∂P) ≤ ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [← eLpNorm_one_eq_lintegral_enorm]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Lp.memLp (D n)).1).trans ?_
    rw [← Lp.enorm_def, ← ofReal_norm_eq_enorm]
    have h := ENNReal.ofReal_le_ofReal (show ‖D n‖ ≤ C * (1 / 2 : ℝ) ^ n by
      simpa only [D, dist_eq_norm] using hU n)
    rwa [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num] at h
  have hsum : (∫⁻ ω, ∑' n, ‖D n ω‖ₑ ∂P) ≠ ∞ := by
    rw [lintegral_tsum hm]
    exact ((ENNReal.tsum_le_tsum hI).trans_lt (by simpa [ENNReal.tsum_mul_left] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num : (2 : ℝ≥0∞) < ∞))).ne
  have hD : ∀ᵐ ω ∂P, ∀ n, D n ω = U n ω - u ω := ae_all_iff.mpr fun n => Lp.coeFn_sub _ _
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hsum, hD] with ω hω hDω
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero, hDω, dist_eq_norm] using hr

/-- A jointly continuous family of L² classes with individually
filtration-measurable representatives admits a jointly predictable
representative on positive time. -/
theorem StochasticBasis.exists_predictable_version_of_continuous_L2
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : StochasticBasis Ω P) (A : ℝ≥0 × ℝ → Lp ℝ 2 P) (hA : Continuous A)
    (X : (ℝ≥0 × ℝ) → Ω → ℝ) (hXm : ∀ p, Measurable[F.filtration p.1] (X p))
    (hX : ∀ p, X p =ᵐ[P] (A p : Ω → ℝ)) :
    ∃ Y : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => Y z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → Y ω t x = 0) ∧ ∀ p, 0 < p.1 →
        (fun ω => Y ω p.1 p.2) =ᵐ[P] (A p : Ω → ℝ) := by
  classical
  obtain ⟨q, hq⟩ := exists_surjective_nat (ℚ × ℚ)
  let q' (i : ℕ) : ℝ≥0 × ℝ := (Real.toNNReal ((q i).1 : ℝ), ((q i).2 : ℝ))
  let lift (r : SpaceTime) : ℝ≥0 × ℝ := (Real.toNNReal r.1, r.2)
  let eps (n : ℕ) := (1 / 2 : ℝ) ^ n
  let good (n i : ℕ) (r : SpaceTime) : Prop :=
    (q' i).1 < r.1 ∧ dist (A (q' i)) (A (lift r)) < eps n
  have hgood (n i : ℕ) : MeasurableSet {r | good n i r} := by
    have hlift : Measurable lift := measurable_fst.real_toNNReal.prodMk measurable_snd
    have hdist : Continuous (fun u => dist (A (q' i)) (A u)) := continuous_const.dist hA
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (hdist.measurable.comp hlift) measurable_const)
  have hcover (n : ℕ) (r : SpaceTime) (hr : 0 < r.1) : ∃ i, good n i r := by
    have hcast : (↑(lift r).1 : ℝ) = r.1 := Real.coe_toNNReal _ hr.le
    have hlift : 0 < (lift r).1 := by exact_mod_cast (show 0 < (↑(lift r).1 : ℝ) by rwa [hcast])
    obtain ⟨a, ha, hd⟩ := exists_past_rational A hA (lift r) hlift (by positivity : 0 < eps n)
    obtain ⟨i, rfl⟩ := hq a
    refine ⟨i, ?_, hd⟩
    rw [← hcast]
    exact_mod_cast ha
  let select (n : ℕ) (r : SpaceTime) (hr : 0 < r.1) := Nat.find (hcover n r hr)
  let cell (n i : ℕ) : Set SpaceTime := {r | good n i r} \ ⋃ j : Fin i, {r | good n j r}
  have hcell (n i : ℕ) : MeasurableSet (cell n i) :=
    (hgood n i).diff (MeasurableSet.iUnion fun j : Fin i => hgood n j)
  have hselect (n : ℕ) (r : SpaceTime) (hr : 0 < r.1) (i : ℕ) :
      select n r hr = i ↔ r ∈ cell n i := by
    rw [Nat.find_eq_iff]
    simp only [cell, mem_diff, mem_setOf_eq, mem_iUnion, not_exists]
    exact and_congr_right fun _ =>
      ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j, hj⟩⟩
  let Xn (n : ℕ) (z : Ω × SpaceTime) :=
    if h : 0 < z.2.1 then X (q' (select n z.2 h)) z.1 else 0
  have hm (n : ℕ) : Measurable[F.predictable] (Xn n) := by
    letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
    intro B hB
    let D (i : ℕ) : Set (Ω × SpaceTime) :=
      {z | 0 < z.2.1 ∧ z.2 ∈ cell n i} ∩ futureEvent (X (q' i) ⁻¹' B) (q' i).1
    have hDm (i : ℕ) : MeasurableSet (D i) := (F.predictable_spaceTime (hcell n i)).inter
      (F.predictable_futureEvent _ _ (q' i).1.coe_nonneg (hXm (q' i) hB))
    let S : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ (univ : Set SpaceTime)}
    have hSm : MeasurableSet S := F.predictable_spaceTime MeasurableSet.univ
    have heq : Xn n ⁻¹' B = (⋃ i, D i) ∪ (if (0 : ℝ) ∈ B then Sᶜ else ∅) := by
      ext z
      by_cases hz : 0 < z.2.1
      · have hzS : z ∈ S := ⟨hz, mem_univ _⟩
        have hS' : z ∉ (if (0 : ℝ) ∈ B then Sᶜ else ∅) := by
          split
          · exact not_not_intro hzS
          · exact notMem_empty _
        simp only [Xn, dif_pos hz, mem_preimage, mem_union, hS', or_false, mem_iUnion]
        have hsel := Nat.find_spec (hcover n z.2 hz)
        refine ⟨fun h => ⟨select n z.2 hz, ?_⟩, fun ⟨i, hi⟩ => ?_⟩
        · exact ⟨⟨hz, (hselect n z.2 hz _).mp rfl⟩, h, hsel.1, mem_univ _⟩
        · have hi' := (hselect n z.2 hz i).mpr hi.1.2
          rw [hi']
          exact hi.2.1
      · have hnone : z ∉ ⋃ i, D i := by
          intro h
          obtain ⟨i, hi⟩ := mem_iUnion.mp h
          exact hz hi.1.1
        by_cases hzero : (0 : ℝ) ∈ B <;> simp [Xn, hz, hnone, S, hzero]
    rw [heq]
    apply (MeasurableSet.iUnion hDm).union
    split
    · exact hSm.compl
    · exact MeasurableSet.empty
  let Y : Field Ω := fun ω t x => liminf (fun n => Xn n (ω, t, x)) atTop
  refine ⟨Y, Measurable.liminf hm, ?_, ?_⟩
  · intro ω t x ht
    simp [Y, Xn, not_lt_of_ge ht]
  · intro p hp
    have hp' : 0 < (p.1 : ℝ) := hp
    let r : SpaceTime := (p.1, p.2)
    have hr : 0 < r.1 := hp'
    have hl : lift r = p := by simp [lift, r]
    let U (n : ℕ) := A (q' (select n r hr))
    have hdist (n : ℕ) : dist (U n) (A p) ≤ (1 / 2 : ℝ) ^ n := by
      have hn := (Nat.find_spec (hcover n r hr)).2.le
      simpa [U, select, eps, hl] using hn
    have hsub : ∀ᵐ ω ∂P, ∀ n, Xn n (ω, p.1, p.2) = U n ω :=
      ae_all_iff.mpr (fun n => by
        simpa only [Xn, dif_pos hr, U, r] using hX (q' (select n r hr)))
    filter_upwards [ae_tendsto_of_geometric_L2 U (A p) zero_le_one (by simpa only [one_mul] using hdist), hsub] with ω hω hsω
    have heq : (fun n => Xn n (ω, p.1, p.2)) = fun n => U n ω := funext hsω
    exact (show Y ω p.1 p.2 = (A p) ω by
      change liminf (fun n => Xn n (ω, p.1, p.2)) atTop = _
      rw [heq, hω.liminf_eq])

/-- The Walsh convolution for a fixed coefficient field with bounded pointwise
second moments admits a jointly predictable representative. -/
theorem WhiteNoise.exists_predictable_walshConvolution {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (c : Ω × SpaceTime → ℝ) (hc : Measurable c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (g : ℝ≥0 × ℝ → PredictableL2 F)
    (hg : ∀ p z, (g p).val z = convolutionKernel p.1 p.2 z.2 * c z) :
    ∃ Y : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => Y z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → Y ω t x = 0) ∧ ∀ p,
        (fun ω => Y ω p.1 p.2) =ᵐ[P] (W.walshIntegral.integral (g p) : Ω → ℝ) := by
  let A (p : ℝ≥0 × ℝ) := W.walshIntegral.integral (g p)
  let X (p : ℝ≥0 × ℝ) := W.walshProcess (g p) p.1
  have hXm (p : ℝ≥0 × ℝ) : Measurable[F.filtration p.1] (X p) :=
    stronglyMeasurable_condExp.measurable
  have hX (p : ℝ≥0 × ℝ) : X p =ᵐ[P] (A p : Ω → ℝ) := by
    have hval : ((g p).restrictTime p.1).val = (g p).val := by
      funext z
      change (timeCut Ω p.1).indicator (g p).val z = (g p).val z
      by_cases hz : z ∈ timeCut Ω p.1
      · exact indicator_of_mem hz _
      · have hlag : ¬(0 < z.2.1 ∧ z.2.1 < p.1) := by
          intro h
          exact hz (by simp [timeCut, h.1, h.2.le])
        simp [hz, hg, convolutionKernel, hlag]
    have heq : (g p).restrictTime p.1 = g p :=
      PredictableL2.mk.injEq .. |>.mpr hval
    simpa [X, A, heq] using W.walshProcess_ae_eq (g p) p.1
  obtain ⟨Y, hm, hY₀, hY⟩ := F.exists_predictable_version_of_continuous_L2 A
    (W.continuous_walshConvolution c hc hM hi hb g hg) X hXm hX
  refine ⟨Y, hm, hY₀, fun p => ?_⟩
  by_cases hp : 0 < p.1
  · exact hY p hp
  · have htime : p.1 = 0 := le_antisymm (le_of_not_gt hp) (zero_le _)
    have hzero : (g p).val = 0 := by
      funext z
      have hn : ¬(0 < z.2.1 ∧ z.2.1 < (p.1 : ℝ)) := by
        rw [htime, NNReal.coe_zero]
        exact fun h => h.1.asymm h.2
      rw [hg]
      simp [convolutionKernel, hn]
    have hAzero : A p = 0 := by
      apply norm_eq_zero.mp
      change ‖W.walshIntegral.integral (g p)‖ = 0
      rw [W.walshIntegral.isometry, Lp.norm_toLp, hzero, eLpNorm_zero, ENNReal.toReal_zero]
    rw [show W.walshIntegral.integral (g p) = 0 from hAzero]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω, hY₀ _ _ _ (by simp [htime])]
    rfl

end SBM

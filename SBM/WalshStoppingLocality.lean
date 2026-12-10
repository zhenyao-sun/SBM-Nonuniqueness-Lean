import SBM.PredictableStopping
import SBM.WalshConvolutionContinuity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem WalshIntegral.integral_restrict_union {W : WhiteNoise F} (I : WalshIntegral W)
    (g : PredictableL2 F) {S T : Set (Ω × SpaceTime)}
    (hS : MeasurableSet[F.predictable] S) (hT : MeasurableSet[F.predictable] T) :
    I.integral (g.restrict (S ∪ T) (hS.union hT)) =
      I.integral (g.restrict S hS) +
        I.integral ((g.restrict Sᶜ hS.compl).restrict T hT) := by
  simpa only [one_smul] using I.linear 1 1 _ _ _ (ae_of_all _ fun z => by
    change (S ∪ T).indicator g.val z = 1 * S.indicator g.val z +
      1 * T.indicator (Sᶜ.indicator g.val) z
    by_cases hzS : z ∈ S <;> by_cases hzT : z ∈ T <;> simp [Set.indicator, hzS, hzT])

private theorem WhiteNoise.integral_restrict_iUnion_ae_zero_on (W : WhiteNoise F)
    {S : ℕ → Set (Ω × SpaceTime)} (hS : ∀ n, MeasurableSet[F.predictable] (S n))
    {A : Set Ω} (hr : ∀ n (g : PredictableL2 F),
      ∀ᵐ ω ∂P, ω ∈ A → W.walshIntegral.integral (g.restrict (S n) (hS n)) ω = 0)
    (g : PredictableL2 F) :
    ∀ᵐ ω ∂P, ω ∈ A →
      W.walshIntegral.integral (g.restrict (⋃ n, S n) (MeasurableSet.iUnion hS)) ω = 0 := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  let V (n : ℕ) : Set (Ω × SpaceTime) := ⋃ i : Fin n, S i
  let U := ⋃ n, S n
  have hV (n : ℕ) : MeasurableSet (V n) := MeasurableSet.iUnion fun i => hS i
  have hU : MeasurableSet U := MeasurableSet.iUnion hS
  let I := W.walshIntegral
  have hG (n : ℕ) (k : PredictableL2 F) :
      ∀ᵐ ω ∂P, ω ∈ A → I.integral (k.restrict (V n) (hV n)) ω = 0 := by
    induction n generalizing k with
    | zero =>
      have heq : (k.restrict (V 0) (hV 0)).val = 0 := by
        ext z
        simp [V, PredictableL2.restrict]
      have hi : I.integral (k.restrict (V 0) (hV 0)) = 0 := by
        simpa only [zero_smul, add_zero] using I.linear 0 0 k k _ (ae_of_all _ fun z => by
          rw [heq]
          simp)
      rw [hi]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω _ using hω
    | succ n ih =>
      have hvs : V (n + 1) = V n ∪ S n := by
        ext z
        simp only [V, mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hn | hn
          · exact Or.inl ⟨⟨i.val, hn⟩, hi⟩
          · exact Or.inr (hn ▸ hi)
        · rintro (⟨i, hi⟩ | hi)
          · exact ⟨⟨i.val, i.isLt.trans (Nat.lt_succ_self n)⟩, hi⟩
          · exact ⟨⟨n, Nat.lt_succ_self n⟩, hi⟩
      have hEq : I.integral (k.restrict (V (n + 1)) (hV (n + 1))) =
          I.integral (k.restrict (V n) (hV n)) +
            I.integral ((k.restrict (V n)ᶜ (hV n).compl).restrict (S n) (hS n)) := by
        simpa only [hvs] using I.integral_restrict_union k (hV n) (hS n)
      rw [hEq]
      filter_upwards [ih k, hr n (k.restrict (V n)ᶜ (hV n).compl),
        Lp.coeFn_add (I.integral (k.restrict (V n) (hV n)))
          (I.integral ((k.restrict (V n)ᶜ (hV n).compl).restrict (S n) (hS n)))]
        with ω h₁ h₂ h₃ hω
      rw [h₃, Pi.add_apply, h₁ hω, h₂ hω, add_zero]
  let gU := g.restrict U hU
  let gV (n : ℕ) := g.restrict (V n) (hV n)
  let e (n : ℕ) := g.restrict (U \ V n) (hU.diff (hV n))
  have hE (n : ℕ) : I.integral (e n) = I.integral gU - I.integral (gV n) := by
    simpa only [one_smul, neg_smul, sub_eq_add_neg] using I.linear 1 (-1) gU (gV n)
      (e n) (ae_of_all _ fun z => by
        change (U \ V n).indicator g.val z = 1 * U.indicator g.val z + (-1) * (V n).indicator g.val z
        have hin : V n ⊆ U := by
          intro z hz
          obtain ⟨i, hi⟩ := mem_iUnion.mp hz
          exact mem_iUnion.mpr ⟨i.val, hi⟩
        by_cases hzV : z ∈ V n
        · simp [Set.indicator, hzV, hin hzV]
        · by_cases hzU : z ∈ U <;> simp [Set.indicator, hzV, hzU])
  have hlim₂ : Tendsto (fun n => ∫ z, (e n).val z ^ 2 ∂noiseProductMeasure P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := noiseProductMeasure P)
      (F := fun n z => (e n).val z ^ 2) (f := fun _ => 0) (fun z => g.val z ^ 2)
      (fun n => ((e n).squareIntegrable.integrable_sq).aestronglyMeasurable)
      (g.squareIntegrable.integrable_sq) ?_ ?_
    · simpa only [integral_zero] using h
    · intro n
      exact ae_of_all _ fun z => by
        by_cases hz : z ∈ U \ V n <;> simp [e, PredictableL2.restrict, Set.indicator, hz, sq_nonneg]
    · apply ae_of_all
      intro z
      by_cases hz : z ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        apply (tendsto_congr' ?_).mpr tendsto_const_nhds
        filter_upwards [eventually_gt_atTop i] with n hn
        have hVmem : z ∈ V n := mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩
        simp [e, PredictableL2.restrict, Set.indicator, hVmem]
      · simp [e, PredictableL2.restrict, Set.indicator, hz]
  have hLp : Tendsto (fun n => I.integral (gV n)) atTop (𝓝 (I.integral gU)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have heq (n : ℕ) : dist (I.integral (gV n)) (I.integral gU) =
        Real.sqrt (∫ z, (e n).val z ^ 2 ∂noiseProductMeasure P) := by
      have h := W.integral_sq_walshIntegral (e n)
      change (∫ ω, I.integral (e n) ω ^ 2 ∂P) = _ at h
      rw [← h, ← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (I.integral (gV n)) (I.integral gU)),
        dist_comm, dist_sq_L2_eq_integral, hE]
      congr 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (I.integral gU) (I.integral (gV n))] with ω hω
      rw [hω, Pi.sub_apply]
    simp_rw [heq]
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hlim₂
  obtain ⟨j, _, hj⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  filter_upwards [hj, ae_all_iff.mpr fun n => hG (j n) g] with ω hω hzeros hA
  have heq : (fun n => I.integral (gV (j n)) ω) =ᶠ[atTop] fun _ => 0 :=
    Eventually.of_forall fun n => hzeros n hA
  exact tendsto_nhds_unique hω ((tendsto_congr' heq).mpr tendsto_const_nhds)

omit [IsProbabilityMeasure P] in
/-- The portion of positive space-time after a stopping time and no
later than a deterministic terminal time is predictable. -/
theorem StochasticBasis.predictable_afterStoppingThrough {τ : Ω → ℝ}
    (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω) (t : ℝ) :
    MeasurableSet[F.predictable] {z : Ω × SpaceTime | τ z.1 < z.2.1 ∧ z.2.1 ≤ t} := by
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  have hE := (F.predictable_throughStoppingTime hτ hτ₀).compl.inter (F.predictable_timeCut t)
  convert hE using 1
  ext z
  simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, not_le, timeCut, mem_prod,
    mem_univ, true_and, and_true, mem_Ioc]
  exact ⟨fun hz => ⟨hz.1, (hτ₀ z.1).trans_lt hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩

/-- A Walsh integral through a deterministic terminal time that uses
only noise after the stop vanishes on the event that the stop has not
occurred by that terminal time. -/
theorem WhiteNoise.integral_afterStoppingThrough_ae_zero (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (g : PredictableL2 F) (t : ℝ) :
    ∀ᵐ ω ∂P, t ≤ τ ω →
      W.walshIntegral.integral (g.restrict {z | τ z.1 < z.2.1 ∧ z.2.1 ≤ t}
        (F.predictable_afterStoppingThrough hτ hτ₀ t)) ω = 0 := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let r (i : ℕ) := (q i : ℝ)
  let E (i : ℕ) := if 0 ≤ r i ∧ r i < t
    then futureEvent {ω | τ ω ≤ r i} (r i) else ∅
  have hE (i : ℕ) : MeasurableSet (E i) := by
    unfold E
    split
    · exact F.predictable_futureEvent _ _ (And.left ‹_›) (hτ (r i))
    · exact MeasurableSet.empty
  have hloc (i : ℕ) (k : PredictableL2 F) :
      ∀ᵐ ω ∂P, t ≤ τ ω → W.walshIntegral.integral (k.restrict (E i) (hE i)) ω = 0 := by
    by_cases hi : 0 ≤ r i ∧ r i < t
    · have h := W.integral_futureEvent k {ω | τ ω ≤ r i} (r i) hi.1 (hτ (r i))
      filter_upwards [h] with ω hω ht
      have hn : ω ∉ {ω | τ ω ≤ r i} := fun hp => (not_lt_of_ge (ht.trans hp)) hi.2
      simpa only [E, if_pos hi, Set.indicator_of_notMem hn] using hω
    · have hz : (k.restrict (E i) (hE i)).val = 0 := by
        ext z
        simp [E, hi, PredictableL2.restrict]
      have herr : W.walshIntegral.integral (k.restrict (E i) (hE i)) = 0 := by
        simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 k k _
          (ae_of_all _ fun z => by rw [hz]; simp)
      rw [herr]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω _ using hω
  have hU : {z : Ω × SpaceTime | τ z.1 < z.2.1 ∧ z.2.1 ≤ t} =
      (⋃ i, E i) ∩ timeCut Ω t := by
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_iUnion, timeCut, mem_prod, mem_univ,
      true_and, and_true, mem_Ioc]
    constructor
    · intro hz
      obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hz.1
      obtain ⟨i, hi⟩ := hq a
      have hn : 0 ≤ r i := (hτ₀ z.1).trans (by simpa [r, hi] using ha.le)
      have hlt : r i < z.2.1 := by simpa [r, hi] using ha'
      refine ⟨⟨i, ?_⟩, (hτ₀ z.1).trans_lt hz.1, hz.2⟩
      change z ∈ (if 0 ≤ r i ∧ r i < t then futureEvent {ω | τ ω ≤ r i} (r i) else ∅)
      rw [if_pos ⟨hn, hlt.trans_le hz.2⟩]
      exact ⟨by simpa [r, hi] using ha.le, hlt, mem_univ _⟩
    · rintro ⟨⟨i, hi⟩, _, ht⟩
      unfold E at hi
      split at hi
      · exact ⟨hi.1.trans_lt hi.2.1, ht⟩
      · exact (notMem_empty _ hi).elim
  have heq : g.restrict {z | τ z.1 < z.2.1 ∧ z.2.1 ≤ t}
      (F.predictable_afterStoppingThrough hτ hτ₀ t) =
      (g.restrictTime t).restrict (⋃ i, E i) (MeasurableSet.iUnion hE) := by
    have hv : (g.restrict {z | τ z.1 < z.2.1 ∧ z.2.1 ≤ t}
        (F.predictable_afterStoppingThrough hτ hτ₀ t)).val =
        ((g.restrictTime t).restrict (⋃ i, E i) (MeasurableSet.iUnion hE)).val := by
      change ({z | τ z.1 < z.2.1 ∧ z.2.1 ≤ t}).indicator g.val =
        (⋃ i, E i).indicator ((timeCut Ω t).indicator g.val)
      rw [hU]
      ext z
      by_cases h₁ : z ∈ ⋃ i, E i <;> by_cases h₂ : z ∈ timeCut Ω t <;>
        simp [Set.indicator, h₁, h₂]
    generalize g.restrict {z | τ z.1 < z.2.1 ∧ z.2.1 ≤ t}
      (F.predictable_afterStoppingThrough hτ hτ₀ t) = u at *
    generalize (g.restrictTime t).restrict (⋃ i, E i) (MeasurableSet.iUnion hE) = v at *
    cases u
    cases v
    cases hv
    rfl
  rw [heq]
  exact W.integral_restrict_iUnion_ae_zero_on hE hloc (g.restrictTime t)

/-- A Walsh integrand observed through a deterministic time can be
cut off at a stopping time without changing the integral on samples
whose stop is later than that observation time. -/
theorem WhiteNoise.integral_restrict_throughStoppingTime_ae_agrees
    (W : WhiteNoise F) {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ)
    (hτ₀ : ∀ ω, 0 ≤ τ ω) (g : PredictableL2 F) (t : ℝ)
    (hg : ∀ z, t < z.2.1 → g.val z = 0) :
    ∀ᵐ ω ∂P, t ≤ τ ω →
      W.walshIntegral.integral (g.restrict {z | z.2.1 ≤ τ z.1}
        (F.predictable_throughStoppingTime hτ hτ₀)) ω = W.walshIntegral.integral g ω := by
  let k := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
  let l := g.restrict {z | τ z.1 < z.2.1 ∧ z.2.1 ≤ t} (F.predictable_afterStoppingThrough hτ hτ₀ t)
  have hsplit : W.walshIntegral.integral g = W.walshIntegral.integral k + W.walshIntegral.integral l := by
    simpa only [one_smul] using W.walshIntegral.linear 1 1 k l g (ae_of_all _ fun z => by
      change g.val z = 1 * {z | z.2.1 ≤ τ z.1}.indicator g.val z +
        1 * {z | τ z.1 < z.2.1 ∧ z.2.1 ≤ t}.indicator g.val z
      by_cases hz : z.2.1 ≤ τ z.1
      · simp [Set.indicator, hz, not_lt_of_ge hz]
      · have hlt := lt_of_not_ge hz
        by_cases ht : z.2.1 ≤ t
        · simp [Set.indicator, hz, hlt, ht]
        · simp [Set.indicator, hz, hlt, ht, hg z (lt_of_not_ge ht)])
  change ∀ᵐ ω ∂P, t ≤ τ ω → W.walshIntegral.integral k ω = W.walshIntegral.integral g ω
  rw [hsplit]
  filter_upwards [W.integral_afterStoppingThrough_ae_zero hτ hτ₀ g t,
    Lp.coeFn_add (W.walshIntegral.integral k) (W.walshIntegral.integral l)] with ω hz he h
  have hzero : W.walshIntegral.integral l ω = 0 := hz h
  rw [he, Pi.add_apply, hzero, add_zero]

end SBM

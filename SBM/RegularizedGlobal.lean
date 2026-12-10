import SBM.RegularizedInitialData

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SBM

private theorem exists_timeSlab (t : ℝ) (ht : 0 < t) (D : ℝ) (hD : 0 < D) :
    ∃ n : ℕ, t ∈ Ioc ((n : ℝ) * D) (((n + 1 : ℕ) : ℝ) * D) := by
  have hex : ∃ k : ℕ, t ≤ (k : ℝ) * D := by
    obtain ⟨k, hk⟩ := exists_nat_gt (t / D)
    exact ⟨k, ((div_lt_iff₀ hD).mp hk).le⟩
  let k := Nat.find hex
  have hk : t ≤ (k : ℝ) * D := Nat.find_spec hex
  have hk₀ : k ≠ 0 := by
    intro heq
    rw [heq, Nat.cast_zero, zero_mul] at hk
    exact ht.not_ge hk
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
  have hnlt : n < Nat.find hex := by
    change n < k
    rw [hn]
    exact n.lt_succ_self
  have hleft : (n : ℝ) * D < t := lt_of_not_ge (Nat.find_min hex hnlt)
  exact ⟨n, hleft, by simpa [hn] using hk⟩

/-- Causal slab solutions with an invariant pointwise moment budget
give a global predictable solution with the same budget. -/
theorem BoundedPredictableField.glue_slabs_with_pointwiseNorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : StochasticBasis Ω P} (d : BoundedPredictableField F) (Q : Field Ω → ℝ → ℝ → Prop)
    (hcausal : ∀ (v u : Field Ω) t x, (∀ ω r y, r ≤ t → v ω r y = u ω r y) →
      Q v t x → Q u t x)
    (q : ℝ≥0∞) (J : SpaceTime → ℝ≥0∞)
    (hInitial : ∀ p : SpaceTime, eLpNorm (fun ω => d.val ω p.1 p.2) q P ≤ J p)
    {D : ℝ} (hD : 0 < D)
    (hslab : ∀ a ≥ 0, ∀ prev : BoundedPredictableField F,
      (∀ p : SpaceTime, eLpNorm (fun ω => prev.val ω p.1 p.2) q P ≤ J p) →
      ∃ u : BoundedPredictableField F,
      (∀ p : SpaceTime, p.1 ∈ Ioc a (a + D) → Q u.val p.1 p.2) ∧
      (∀ p : SpaceTime, p.1 ∉ Ioc a (a + D) → ∀ ω, u.val ω p.1 p.2 = prev.val ω p.1 p.2) ∧
      ∀ p : SpaceTime, eLpNorm (fun ω => u.val ω p.1 p.2) q P ≤ J p) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      (∀ t > 0, ∀ x, Q u t x) ∧
      ∀ p : SpaceTime, eLpNorm (fun ω => u ω p.1 p.2) q P ≤ J p := by
  classical
  let a (n : ℕ) := (n : ℝ) * D
  have han (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have hasucc (n : ℕ) : a (n + 1) = a n + D := by simp [a, add_mul]
  let Admissible := {v : BoundedPredictableField F // ∀ p : SpaceTime, eLpNorm (fun ω => v.val ω p.1 p.2) q P ≤ J p}
  choose next hin hout hnorm using fun (n : ℕ) (v : Admissible) => hslab (a n) (han n) v.val v.property
  let V : ℕ → Admissible := Nat.rec ⟨d, hInitial⟩ (fun n old => ⟨next n old, hnorm n old⟩)
  let U (n : ℕ) : BoundedPredictableField F := (V n).val
  have hU₀ : U 0 = d := rfl
  have hUs (n : ℕ) : U (n + 1) = next n (V n) := rfl
  have hstable {n k : ℕ} (hnk : n ≤ k) {t : ℝ} (ht : t ≤ a n) (ω : Ω) (x : ℝ) :
      (U k).val ω t x = (U n).val ω t x := by
    induction k, hnk using Nat.le_induction with
    | base => rfl
    | succ k hnk ih =>
      have htn : t ≤ a k := ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnk) hD.le)
      rw [hUs]
      exact (hout k (V k) (t, x) (fun h => (not_lt_of_ge htn) h.1) ω).trans ih
  let u : Field Ω := fun ω t x => liminf (fun n => (U n).val ω t x) atTop
  have hu (n : ℕ) {t : ℝ} (ht : t ≤ a n) (ω : Ω) (x : ℝ) :
      u ω t x = (U n).val ω t x := by
    have hEq : (fun k => (U k).val ω t x) =ᶠ[atTop] fun _ => (U n).val ω t x :=
      (eventually_ge_atTop n).mono fun _ hk => hstable hk ht ω x
    exact ((tendsto_congr' hEq).mpr tendsto_const_nhds).liminf_eq
  refine ⟨u, Measurable.liminf (fun n => (U n).predictable), ?_, ?_, ?_, ?_⟩
  · intro ω t x ht
    simpa only [hU₀] using hu 0 (by simpa [a] using ht) ω x
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt (B / D)
    have hBn : B ≤ a n := ((div_lt_iff₀ hD).mp hn).le
    obtain ⟨M, hM, hb⟩ := (U n).exists_integral_sq_bound
    refine ⟨M, hM, fun p hp => ?_⟩
    simpa only [hu n (hp.trans hBn)] using ⟨((U n).squareIntegrable p).integrable_sq, hb p⟩
  · intro t ht x
    obtain ⟨n, hn⟩ := exists_timeSlab t ht D hD
    have hp : t ∈ Ioc (a n) (a n + D) := by simpa only [← hasucc n] using hn
    have h := hin n (V n) (t, x) hp
    rw [← hUs n] at h
    exact hcausal _ _ t x (fun ω r y hr => (hu (n + 1) (hr.trans hn.2) ω y).symm) h
  · intro p
    obtain ⟨n, hn⟩ := exists_nat_gt (p.1 / D)
    have hp : p.1 ≤ a n := ((div_lt_iff₀ hD).mp hn).le
    simpa only [hu n hp] using (V n).property p

/-- A causal equation solved on successive predictable slabs admits a
global predictable solution with bounded second moments on compact
time intervals. -/
theorem BoundedPredictableField.glue_slabs {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : StochasticBasis Ω P} (d : BoundedPredictableField F) (Q : Field Ω → ℝ → ℝ → Prop)
    (hcausal : ∀ (v u : Field Ω) t x, (∀ ω r y, r ≤ t → v ω r y = u ω r y) → Q v t x → Q u t x)
    {D : ℝ} (hD : 0 < D)
    (hslab : ∀ a ≥ 0, ∀ prev : BoundedPredictableField F, ∃ u : BoundedPredictableField F,
      (∀ p : SpaceTime, p.1 ∈ Ioc a (a + D) → Q u.val p.1 p.2) ∧
      (∀ p : SpaceTime, p.1 ∉ Ioc a (a + D) → ∀ ω, u.val ω p.1 p.2 = prev.val ω p.1 p.2)) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      ∀ t > 0, ∀ x, Q u t x := by
  obtain ⟨u, hm, h₀, hMom, hSol, _⟩ := d.glue_slabs_with_pointwiseNorm Q hcausal 2 (fun _ => ∞)
    (fun _ => le_top) hD (fun a ha prev _ => by
      obtain ⟨w, h, hOld⟩ := hslab a ha prev
      exact ⟨w, h, hOld, fun _ => le_top⟩)
  exact ⟨u, hm, h₀, hMom, hSol⟩

/-- A pointwise moment budget preserved by the regularized Walsh
update holds for the global predictable mild solution. -/
theorem WhiteNoise.exists_global_regularized_mild_with_pointwiseNorm
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F) (q : ℝ≥0∞) (J : SpaceTime → ℝ≥0∞)
    (hInitial : ∀ p : SpaceTime, eLpNorm (fun ω => d.val ω p.1 p.2) q P ≤ J p)
    (hUpdate : ∀ (v : BoundedPredictableField F),
      (∀ p : SpaceTime, eLpNorm (fun ω => v.val ω p.1 p.2) q P ≤ J p) →
      ∀ (p : SpaceTime), 0 < p.1 → ∀ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η v.val p.1 p.2 →
        eLpNorm (fun ω => d.val ω p.1 p.2 + W.walshIntegral.integral g ω) q P ≤ J p) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      (∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω) ∧
      ∀ p : SpaceTime, eLpNorm (fun ω => u ω p.1 p.2) q P ≤ J p := by
  obtain ⟨D, hD, hslab⟩ := W.exists_regularized_slab_with_pointwiseNorm hη d q J hUpdate
  refine d.glue_slabs_with_pointwiseNorm (fun u t x => ∃ g : PredictableL2 F,
    g.val = regularizedConvolutionIntegrand η u t x ∧
    ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω) ?_ q J hInitial hD hslab
  intro v u t x huv h
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g, hg.trans ?_, ?_⟩
  · funext z
    by_cases hz : 0 < z.2.1 ∧ z.2.1 < t
    · simp only [regularizedConvolutionIntegrand, huv _ _ _ hz.2.le]
    · simp [regularizedConvolutionIntegrand, convolutionKernel, hz]
  · simpa only [huv _ _ _ le_rfl] using h

/-- The regularized mild equation can be solved on the supplied
white-noise basis with bounded second moments on compact time intervals. -/
theorem WhiteNoise.exists_global_regularized_mild {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω := by
  obtain ⟨u, hm, h₀, hMom, hSol, _⟩ := W.exists_global_regularized_mild_with_pointwiseNorm
    hη d 2 (fun _ => ∞) (fun _ => le_top) (fun _ _ _ _ _ _ => le_top)
  exact ⟨u, hm, h₀, hMom, hSol⟩

/-- For the initial tent, the regularized equation has a global
predictable mild solution on the supplied white-noise basis. -/
theorem WhiteNoise.exists_global_regularized_tent {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω x, u ω 0 x = tent x) ∧
      (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω := by
  let d : BoundedPredictableField F := BoundedPredictableField.freeHeat tent
    continuous_tent.measurable (R := 1) (fun x => by
      rw [abs_of_nonneg (tent_nonneg x)]
      exact tent_le_one x)
  obtain ⟨u, hm, hzero, hb, hu⟩ := W.exists_global_regularized_mild hη d
  refine ⟨u, hm, fun ω x => ?_, hb, fun t ht x => ?_⟩
  · simpa [d, BoundedPredictableField.freeHeat, heatFlow] using hzero ω 0 x le_rfl
  · obtain ⟨g, hg, hEq⟩ := hu t ht x
    exact ⟨g, hg, by simpa [d, BoundedPredictableField.freeHeat, ht.le] using hEq⟩

end SBM

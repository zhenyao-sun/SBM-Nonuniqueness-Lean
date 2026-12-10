import SBM.WalshContinuity
import SBM.WalshMaximal
import SBM.WalshEnergy
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SBM

private noncomputable def sequenceLimit (Y : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Y 0 t + ∑' n, (Y (n + 1) t - Y n t)

private theorem continuous_tendsto_of_geometric_increments (Y : ℕ → ℝ → ℝ)
    (hY : ∀ n, Continuous (Y n))
    (hsmall : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ≤ (k : ℝ),
      |Y (n + 1) t - Y n t| ≤ (1 / 2 : ℝ) ^ n) :
    Continuous (sequenceLimit Y) ∧
      ∀ t, Tendsto (fun n => Y n t) atTop (𝓝 (sequenceLimit Y t)) := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hU (k : ℕ) : TendstoUniformlyOn
      (fun N t => ∑ n ∈ Finset.range N, (Y (n + 1) t - Y n t))
      (fun t => ∑' n, (Y (n + 1) t - Y n t)) atTop (Iic (k : ℝ)) :=
    tendstoUniformlyOn_tsum_nat_eventually hgeom (by simpa [Real.norm_eq_abs] using hsmall k)
  constructor
  · apply continuous_iff_continuousAt.2
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    have hc := (hU k).continuousOn (Eventually.of_forall fun n =>
      continuousOn_finset_sum _ fun j _ => ((hY (j + 1)).sub (hY j)).continuousOn)
    exact ((hY 0).continuousOn.add hc).continuousAt (Iic_mem_nhds hk)
  · intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    have ht := (hU k).tendsto_at (show t ∈ Iic (k : ℝ) from hk.le)
    change Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (Y (n + 1) t - Y n t))
      atTop _ at ht
    simp_rw [Finset.sum_range_sub (fun n => Y n t)] at ht
    have h0 : Tendsto (fun _ : ℕ => Y 0 t) atTop (𝓝 (Y 0 t)) := tendsto_const_nhds
    simpa [sequenceLimit] using h0.add ht

private noncomputable def ratClock (T : ℝ) (i : ℕ) : ℝ :=
  min T (((Encodable.decode (α := ℚ) i).getD 0 : ℚ) : ℝ)

private theorem ratClock_encode {T : ℝ} (r : ℚ) (hr : (r : ℝ) ≤ T) :
    ratClock T (Encodable.encode r) = (r : ℝ) := by
  simp [ratClock, min_eq_right hr]

private theorem closed_contains_below_of_rat {A : Set ℝ} (hA : IsClosed A) {T : ℝ}
    (hRat : ∀ r : ℚ, (r : ℝ) ≤ T → (r : ℝ) ∈ A) {t : ℝ} (ht : t ≤ T) : t ∈ A := by
  let S := (fun r : ℚ => (r : ℝ)) '' {r | (r : ℝ) ≤ T}
  have hsub : S ⊆ A := by
    rintro _ ⟨r, hr, rfl⟩
    exact hRat r hr
  apply closure_minimal hsub hA
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_self t hε)
  refine ⟨r, ⟨r, hr₂.le.trans ht, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr₂.le)]
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private theorem ofReal_integral_abs_le_Lp (u : Lp ℝ 2 P) :
    ENNReal.ofReal (∫ ω, |u ω| ∂P) ≤ ENNReal.ofReal ‖u‖ := by
  simp only [← Real.norm_eq_abs]
  rw [ofReal_integral_norm_eq_lintegral_enorm ((Lp.memLp u).integrable (by norm_num)),
    ← eLpNorm_one_eq_lintegral_enorm, ofReal_norm, Lp.enorm_def]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.memLp u).1

private theorem geometric_increment_bounds_ae
    (U : ℕ → Lp ℝ 2 P) (Y : ℕ → ℝ → Ω → ℝ)
    (hY : ∀ n t, Y n t =ᵐ[P] P[(U n : Ω → ℝ) | F.filtration t])
    (hC : ∀ n ω, Continuous (fun t => Y n t ω))
    (hU : ∀ n, ‖U (n + 1) - U n‖ ≤ (1 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ≤ (k : ℝ),
      |Y (n + 1) t ω - Y n t ω| ≤ (1 / 2 : ℝ) ^ n := by
  let ε (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n
  let E (n : ℕ) := {ω | ∃ i : ℕ, (ε n : ℝ) ≤
     |Y (n + 1) (ratClock n i) ω - Y n (ratClock n i) ω|}
  have hμ (n : ℕ) : P (E n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    let d := U (n + 1) - U n
    have hdiff (t : ℝ) :
        (fun ω => Y (n + 1) t ω - Y n t ω) =ᵐ[P] P[(d : Ω → ℝ) | F.filtration t] := by
      have h := (condExp_congr_ae (Lp.coeFn_sub (U (n + 1)) (U n))).trans
        (condExp_sub ((Lp.memLp (U (n + 1))).integrable (by norm_num))
          ((Lp.memLp (U n)).integrable (by norm_num)) (F.filtration t))
      refine (show (fun ω => Y (n + 1) t ω - Y n t ω) =ᵐ[P]
        (P[(U (n + 1) : Ω → ℝ) | F.filtration t] - P[(U n : Ω → ℝ) | F.filtration t])
        from (hY (n + 1) t).sub (hY n t)).trans h.symm
    have hall : ∀ᵐ ω ∂P, ∀ i : ℕ, Y (n + 1) (ratClock n i) ω - Y n (ratClock n i) ω
        = P[(d : Ω → ℝ) | F.filtration (ratClock n i)] ω :=
      ae_all_iff.mpr (fun i => hdiff (ratClock n i))
    have hset : E n =ᵐ[P] {ω | ∃ i : ℕ, (ε n : ℝ) ≤
        |P[(d : Ω → ℝ) | F.filtration (ratClock n i)] ω|} := by
      filter_upwards [hall] with ω hω
      apply propext
      change (∃ i : ℕ, (ε n : ℝ) ≤ |Y (n + 1) (ratClock n i) ω - Y n (ratClock n i) ω|) ↔
        (∃ i : ℕ, (ε n : ℝ) ≤ |P[(d : Ω → ℝ) | F.filtration (ratClock n i)] ω|)
      simp_rw [hω]
    have hDoob := doob_condExp_countableGrid (F := F.filtration) (d : Ω → ℝ)
      ((Lp.memLp d).integrable (by norm_num)) (ratClock n) n
      (fun _ => min_le_left _ _) (ε n)
    have hfirst := (ofReal_integral_abs_le_Lp d).trans (ENNReal.ofReal_le_ofReal (hU n))
    rw [← measure_congr hset] at hDoob
    have hε (n : ℕ) : (ε n : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ n := by simp [ε, ENNReal.inv_pow]
    have hSquare : ENNReal.ofReal ((1 / 4 : ℝ) ^ n) = (ε n : ℝ≥0∞) *
        (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [ENNReal.ofReal_pow (by norm_num), hε, ← mul_pow]
      have hconst : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) by norm_num,
        ENNReal.ofReal_mul (by norm_num), hconst]
    exact (ENNReal.mul_le_mul_left (by simp [hε]) (by simp)).mp
      (hDoob.trans (hfirst.trans_eq hSquare))
  have hsum : (∑' n, P (E n)) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_le_tsum hμ
      _ < ∞ := by simp
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  intro k
  filter_upwards [hω, eventually_ge_atTop k] with n hn hk
  intro t ht
  have hclosed : IsClosed {r : ℝ | |Y (n + 1) r ω - Y n r ω| ≤ (ε n : ℝ)} :=
    isClosed_le ((hC (n + 1) ω).sub (hC n ω)).abs continuous_const
  have hRat (r : ℚ) (hr : (r : ℝ) ≤ n) :
      |Y (n + 1) (r : ℝ) ω - Y n (r : ℝ) ω| ≤ (ε n : ℝ) := by
    have he := ratClock_encode r hr
    by_contra hneg
    exact hn ⟨Encodable.encode r, he ▸ (lt_of_not_ge hneg).le⟩
  have hreal := closed_contains_below_of_rat hclosed hRat
    (ht.trans (by exact_mod_cast hk))
  simpa [ε, one_div] using hreal

/-- Continuous versions of the conditional-expectation martingales are
preserved by limits of terminal variables in (L^2). -/
theorem StochasticBasis.isClosed_continuousCondExp (F : StochasticBasis Ω P) :
    IsClosed (F.continuousCondExp : Set (Lp ℝ 2 P)) := by
  classical
  apply isClosed_of_closure_subset
  intro u hu
  have hnear (n : ℕ) : ∃ v ∈ F.continuousCondExp,
      dist u v < (1 / 4 : ℝ) ^ (n + 1) :=
    Metric.mem_closure_iff.mp hu _ (by positivity)
  choose U hU hclose using hnear
  have hdiff (n : ℕ) : ‖U (n + 1) - U n‖ ≤ (1 / 4 : ℝ) ^ n := by
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (U (n + 1)) u + dist u (U n) := dist_triangle _ _ _
      _ ≤ (1 / 4 : ℝ) ^ (n + 1 + 1) + (1 / 4 : ℝ) ^ (n + 1) :=
        add_le_add (by simpa only [dist_comm] using (hclose (n + 1)).le) (hclose n).le
      _ ≤ _ := by
        simp only [pow_succ]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
  have hT : Tendsto U atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1))
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · have h := (hclose n).le
      rw [dist_comm] at h
      exact h
    · have h : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact h.comp (tendsto_add_atTop_nat 1)
  choose Y hY hC using hU
  let good := {ω | ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ≤ (k : ℝ),
    |Y (n + 1) t ω - Y n t ω| ≤ (1 / 2 : ℝ) ^ n}
  have hgood : ∀ᵐ ω ∂P, ω ∈ good :=
    geometric_increment_bounds_ae U Y hY hC hdiff
  let Z : ℝ → Ω → ℝ := fun t ω =>
    if ω ∈ good then sequenceLimit (fun n r => Y n r ω) t else 0
  have hZcont (ω : Ω) : Continuous (fun t => Z t ω) := by
    by_cases hω : ω ∈ good
    · simpa [Z, hω] using
        (continuous_tendsto_of_geometric_increments (fun n r => Y n r ω)
          (fun n => hC n ω) hω).1
    · simpa [Z, hω] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  refine ⟨Z, ?_, hZcont⟩
  intro t
  have hYmeas (n : ℕ) : AEStronglyMeasurable (Y n t) P := by
    have hm : StronglyMeasurable[F.filtration t]
        (P[(U n : Ω → ℝ) | F.filtration t]) := stronglyMeasurable_condExp
    exact (hm.mono (F.filtration.le t)).aestronglyMeasurable.congr (hY n t).symm
  have hZmeasure : TendstoInMeasure P (fun n => Y n t) atTop (Z t) := by
    apply tendstoInMeasure_of_tendsto_ae hYmeas
    filter_upwards [hgood] with ω hω
    simpa [Z, hω] using (continuous_tendsto_of_geometric_increments
      (fun n r => Y n r ω) (fun n => hC n ω) hω).2 t
  let L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    (lpMeas ℝ ℝ (F.filtration t) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (F.filtration.le t))
  have hL (v : Lp ℝ 2 P) :
      (L v : Ω → ℝ) =ᵐ[P] P[(v : Ω → ℝ) | F.filtration t] := by
    simpa only [Lp.toLp_coeFn] using
      (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.filtration.le t)
  have hLp : Tendsto (fun n => L (U n)) atTop (𝓝 (L u)) :=
    L.continuous.continuousAt.tendsto.comp hT
  have hUmeasure : TendstoInMeasure P (fun n => Y n t) atTop
      P[(u : Ω → ℝ) | F.filtration t] :=
    TendstoInMeasure.congr (fun n => (hL (U n)).trans (hY n t).symm)
      (hL u) (tendstoInMeasure_of_tendsto_Lp hLp)
  exact tendstoInMeasure_ae_unique hZmeasure hUmeasure

/-- Every square-integrable predictable Walsh integral has an adapted
continuous martingale modification. -/
theorem WhiteNoise.exists_continuous_walshProcess (W : WhiteNoise F) (g : PredictableL2 F) :
    ∃ Y : ℝ → Ω → ℝ,
      (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ t, Y t =ᵐ[P] W.walshProcess g t) ∧
      ∀ ω, Continuous (fun t => Y t ω) := by
  have helem (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A)
      (x : W.walshOperator.domain)
      (hx : x.val = (PredictableL2.elementary r A hA).squareIntegrable.toLp
        (PredictableL2.elementary r A hA).val) :
      W.walshOperator x ∈ F.continuousCondExp := by
    have h := W.eq_walshIntegral_of_graph_mem _ _ (hx ▸ W.walshOperator.mem_graph x)
    rw [h]
    exact W.elementary_terminal_mem_continuousCondExp r A hA
  obtain ⟨x, _, hx⟩ := (LinearPMap.mem_graph_iff _).mp (W.walshIntegral_graph_mem g)
  change W.walshOperator x = W.walshIntegral.integral g at hx
  have h := W.walshOperator_mem_closedSubmodule F.continuousCondExp
    F.isClosed_continuousCondExp helem x
  rw [hx] at h
  obtain ⟨Y, heq, hcont⟩ := h
  exact ⟨Y, fun t ht => F.measurable_of_ae_eq ht ((W.walshProcess_martingale g).1 t).measurable
    (heq t).symm, heq, hcont⟩

/-- The nonnegative-time modification is itself a martingale with
continuous paths. -/
theorem WhiteNoise.exists_continuous_walsh_martingale (W : WhiteNoise F) (g : PredictableL2 F) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      Martingale Y F.nonnegativeFiltration P ∧
      (∀ t, Y t =ᵐ[P] W.walshProcess g t) ∧
      ∀ ω, Continuous (fun t => Y t ω) := by
  obtain ⟨Z, hZ, hEq, hC⟩ := W.exists_continuous_walshProcess g
  refine ⟨fun t => Z (t : ℝ), ⟨fun t => (hZ (t : ℝ) t.property).stronglyMeasurable, ?_⟩,
    fun t => hEq t, fun ω => (hC ω).comp continuous_subtype_val⟩
  intro s t hst
  exact (condExp_congr_ae (hEq (t : ℝ))).trans
    (((W.walshProcess_martingale g).2 (s : ℝ) (t : ℝ) hst).trans (hEq (s : ℝ)).symm)

end SBM

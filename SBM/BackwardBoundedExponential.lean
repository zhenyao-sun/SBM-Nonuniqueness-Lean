import SBM.SelectionBackwardInitialRestriction

open MeasureTheory Set Filter Topology ProbabilityTheory
open SBM.SelectionBackwardInitialRestriction SBM.SelectionBackwardFirstHit SBM.SelectionStoppedMeshModulus SBM.SelectionStoppedSignedProduct

namespace SBM.SelectionBackwardLocalization

open private grid grid_mono grid_end grid_step from SBM.SelectionBackwardLocalization
open private restrictInitial_level_bound from SBM.SelectionBackwardInitialRestriction

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ m₀} {T : ℝ}

set_option maxHeartbeats 1500000 in
/-- The signed-product equality survives delocalization when the
product is bounded throughout the slab. -/
theorem BackwardPair.terminal_signed_product_eq_of_bounded_initial (p : BackwardPair P F T)
    (hT : 0 ≤ T) {K₀ B : ℝ} (hK₀ : 0 ≤ K₀) (hInitial : p.InitialBound K₀)
    (hBound : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |Real.exp (-p.X t ω) * p.Y t ω| ≤ B) :
    (∫ ω, Real.exp (-p.X T ω) * p.Y T ω ∂P) =
      ∫ ω, Real.exp (-p.X 0 ω) * p.Y 0 ω ∂P := by
  let K (n : ℕ) := K₀ + (n : ℝ)
  have hK (n : ℕ) : 0 ≤ K n := by dsimp [K]; positivity
  have hLevels : Tendsto K atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop n] with j hj
    have h' : (n : ℝ) ≤ j := Nat.cast_le.mpr hj
    dsimp [K]
    linarith
  have hInit (n : ℕ) : p.InitialBound (K n) := fun q =>
    let h := hInitial q
    let he : K₀ ≤ K n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    ⟨h.1.trans he, h.2.1.trans he, h.2.2.trans he⟩
  let τ (n : ℕ) := firstHit T (K n) p.X p.Y p.E
  let V (n : ℕ) (q : Ω) := Real.exp (-p.X (min T (τ n q)) q) * p.Y (min T (τ n q)) q
  have hInt (n : ℕ) : (∫ q, V n q ∂P) = ∫ q, Real.exp (-p.X 0 q) * p.Y 0 q ∂P := by
    let Q (j : ℕ) := p.stoppedMesh hT (hK n) (hInit n) (grid T j) (grid_mono hT j)
      (j+1) (by simp [grid]) (grid_end T j)
    let δ (j : ℕ) := meshModulus (Q j)
    have htime (j i : ℕ) (h : i ≤ (Q j).length) : grid T j i ∈ Icc 0 T := by
      refine ⟨by unfold grid; positivity, ?_⟩
      simpa only [grid_end] using grid_mono hT j (show i ≤ j + 1 from h)
    have htend : Tendsto (fun j : ℕ => T / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      have he := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
      simpa only [mul_one_div, mul_zero] using he
    have hWidth (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ j in atTop, ∀ i < (Q j).length, dist (grid T j (i + 1)) (grid T j i) < ε := by
      filter_upwards [htend.eventually_lt_const hε] with j hj i hi
      rw [Real.dist_eq, grid_step, abs_of_nonneg (by positivity)]
      exact hj
    have hBudget (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ j in atTop, ∀ i < (Q j).length, (Q j).budget i < ε := by
      have hProd := htend.const_mul (K n)
      simp only [mul_zero] at hProd
      filter_upwards [hProd.eventually_lt_const hε] with j hj i hi
      change K n * (grid T j (i + 1) - grid T j i) < ε
      rw [grid_step]
      exact hj
    have hlim : ∀ᵐ q ∂P, Tendsto (fun j => δ j q) atTop (𝓝 0) := by
      apply ae_of_all
      intro q
      have hτ : Continuous (fun t : ℝ => min t (τ n q)) := continuous_id.min continuous_const
      exact meshModulus_tendsto_of_continuous Q (hK n) (mul_nonneg (hK n) hT)
        isCompact_Icc (grid T) htime ((p.X_continuous q).comp hτ).continuousOn
        ((p.Y_continuous q).comp hτ).continuousOn
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) hWidth hBudget
    refine integral_stopped_signed_product_eq (hK n) (mul_nonneg (hK n) hT)
      (show 0 ≤ 4 * K n + K n * T / 2 by positivity) Q
      (fun j => measurable_meshModulus (Q j))
      (fun j => ae_of_all _ (meshModulus_bound (Q j) (hK n) (mul_nonneg (hK n) hT))) hlim
      (fun j _ hi => increments_le_meshModulus (Q j) hi) ?_
    intro j
    apply ae_of_all
    intro q
    have hτ₀ : 0 ≤ τ n q := (firstHit_mem_Icc hT (K := K n) p.X p.Y p.E q).1
    change p.X (min (grid T j 0) (τ n q)) q = p.X 0 q ∧
      p.Y (min (grid T j 0) (τ n q)) q = p.Y 0 q ∧
      p.X (min (grid T j (j + 1)) (τ n q)) q = p.X (min T (τ n q)) q ∧
      p.Y (min (grid T j (j + 1)) (τ n q)) q = p.Y (min T (τ n q)) q
    simp only [grid_end, show grid T j 0 = 0 by simp [grid], min_eq_left hτ₀, and_self]
  have hMeas (n : ℕ) : Measurable (V n) := by
    have hτ : IsStoppingTime F (τ n) := firstHit_isStoppingTime hT
      p.X_adapted p.Y_adapted p.E_adapted p.X_continuous p.Y_continuous p.E_continuous
    have hx := p.X_adapted.stoppedProcess p.X_continuous hτ
    have hy := p.Y_adapted.stoppedProcess p.Y_continuous hτ
    have hmX : Measurable (fun q => p.X (min T (τ n q)) q) := (hx T).measurable.mono (F.le _) le_rfl
    have hmY : Measurable (fun q => p.Y (min T (τ n q)) q) := (hy T).measurable.mono (F.le _) le_rfl
    exact (Real.continuous_exp.measurable.comp hmX.neg).mul hmY
  have hlim :
      Tendsto (fun n => ∫ q, V n q ∂P)
        atTop (𝓝 (∫ q, Real.exp (-p.X T q) * p.Y T q ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact Eventually.of_forall fun n => (hMeas n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => hBound.mono fun q hq => by
        rw [Real.norm_eq_abs]
        exact hq _ ⟨le_min hT (firstHit_mem_Icc hT (K := K n) p.X p.Y p.E q).1, min_le_left _ _⟩
    · exact integrable_const _
    · exact ae_of_all _ fun q => by
        have he := firstHit_eventually_eq_end hT hLevels q (p.X_continuous q).continuousOn
          (p.Y_continuous q).continuousOn (p.E_continuous q).continuousOn
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn
        simp [V, τ, hn]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hInt n).symm))

/-- A full-measure initial level replaces the pointwise initial bound
without changing either terminal expectation. -/
theorem BackwardPair.terminal_signed_product_eq_of_bounded (p : BackwardPair P F T)
    (hT : 0 ≤ T) {K B : ℝ} (hK : 0 ≤ K) (_hB : 0 ≤ B)
    (hInitial : ∀ᵐ q ∂P, q ∈ p.initialLevel K)
    (hBound : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |Real.exp (-p.X t ω) * p.Y t ω| ≤ B) :
    (∫ ω, Real.exp (-p.X T ω) * p.Y T ω ∂P) =
      ∫ ω, Real.exp (-p.X 0 ω) * p.Y 0 ω ∂P := by
  let S := p.initialLevel K
  let Q := p.restrictInitial S (p.initialLevel_measurable K)
  have hQ₀ : Q.InitialBound K := restrictInitial_level_bound p hK
  have he (t : ℝ) (ht : 0 ≤ t) :
      (fun q => Real.exp (-Q.X t q) * Q.Y t q) =ᵐ[P]
        fun q => Real.exp (-p.X t q) * p.Y t q := by
    exact hInitial.mono fun q hq => by simp [Q, S, BackwardPair.restrictInitial,
      initialRestriction, hq, max_eq_right ht]
  have hQb : ∀ᵐ q ∂P, ∀ t ∈ Icc 0 T, |Real.exp (-Q.X t q) * Q.Y t q| ≤ B := by
    filter_upwards [hBound, hInitial] with q hq hS t ht
    simpa [Q, S, BackwardPair.restrictInitial, initialRestriction, hS, max_eq_right ht.1] using hq t ht
  exact (integral_congr_ae (he T hT).symm).trans
    ((Q.terminal_signed_product_eq_of_bounded_initial hT hK hQ₀ hQb).trans
      (integral_congr_ae (he 0 le_rfl)))

end SBM.SelectionBackwardLocalization

namespace SBM.SelectionBackwardLocalization

open SBM.SelectionBackwardInitialRestriction
open private restrictInitial_level_bound from SBM.SelectionBackwardInitialRestriction

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ m₀} {T : ℝ}

set_option maxHeartbeats 1000000 in
/-- For a uniformly bounded signed exponential product, exhaustion of
the initial values gives an equality of terminal expectations. -/
theorem BackwardPair.terminal_signed_product_eq (p : BackwardPair P F T)
    (hT : 0 ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |Real.exp (-p.X t ω) * p.Y t ω| ≤ B) :
    (∫ ω, Real.exp (-p.X T ω) * p.Y T ω ∂P) =
      ∫ ω, Real.exp (-p.X 0 ω) * p.Y 0 ω ∂P := by
  let S (n : ℕ) := p.initialLevel n
  let Q (n : ℕ) := p.restrictInitial (S n) (p.initialLevel_measurable n)
  let V (t : ℝ) (q : Ω) := Real.exp (-p.X t q) * p.Y t q
  have hQ (n : ℕ) : ∀ᵐ q ∂P, ∀ t ∈ Icc 0 T,
      |Real.exp (-(Q n).X t q) * (Q n).Y t q| ≤ B := by
    filter_upwards [hBound] with q hq t ht
    by_cases hmem : q ∈ p.initialLevel n
    · simpa [Q, S, BackwardPair.restrictInitial, initialRestriction, hmem, max_eq_right ht.1] using hq t ht
    · simp [Q, S, BackwardPair.restrictInitial, initialRestriction, hmem, hB]
  have hV (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (q : Ω) :
      Real.exp (-(Q n).X t q) * (Q n).Y t q = (S n).indicator (V t) q := by
    by_cases hmem : q ∈ p.initialLevel n <;>
      simp [Q, S, V, BackwardPair.restrictInitial, initialRestriction, hmem, max_eq_right ht]
  have hInt (n : ℕ) :
      (∫ q, (S n).indicator (V T) q ∂P) = ∫ q, (S n).indicator (V 0) q ∂P := by
    have h := (Q n).terminal_signed_product_eq_of_bounded_initial hT
      (Nat.cast_nonneg n) (restrictInitial_level_bound p (Nat.cast_nonneg n)) (hQ n)
    simp_rw [hV T hT n, hV 0 le_rfl n] at h
    exact h
  have hlim (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun n => ∫ q, (S n).indicator (V t) q ∂P) atTop (𝓝 (∫ q, V t q ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · have hV := (Real.continuous_exp.measurable.comp
        (((p.X_adapted t).mono (F.le t)).measurable.neg)).mul (((p.Y_adapted t).mono (F.le t)).measurable)
      exact Eventually.of_forall fun n =>
        (hV.indicator (F.le _ _ (p.initialLevel_measurable n))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => hBound.mono fun q hq => by
        rw [Real.norm_eq_abs]
        by_cases hmem : q ∈ S n
        · rw [indicator_of_mem hmem]
          exact hq t ht
        · rw [indicator_of_notMem hmem, abs_zero]
          exact hB
    · exact integrable_const _
    · refine ae_of_all _ fun q => tendsto_const_nhds.congr' ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (max (|p.X 0 q|) (max (|p.Y 0 q|) (p.E 0 q)))
      filter_upwards [eventually_ge_atTop n] with k hk
      have hkn : (n : ℝ) ≤ k := Nat.cast_le.mpr hk
      have hmem : q ∈ S k := ⟨(le_max_left _ _).trans (hn.trans hkn),
        (le_max_left _ _).trans ((le_max_right _ _).trans (hn.trans hkn)),
        (le_max_right _ _).trans ((le_max_right _ _).trans (hn.trans hkn))⟩
      exact (indicator_of_mem hmem _).symm
  exact tendsto_nhds_unique (hlim T ⟨hT, le_rfl⟩)
    ((tendsto_congr' (Eventually.of_forall hInt)).mpr (hlim 0 ⟨le_rfl, hT⟩))

/-- The same bounded endpoint equality holds after restriction to
any event in the initial sigma-algebra. -/
theorem BackwardPair.setIntegral_terminal_signed_product_eq (p : BackwardPair P F T)
    (hT : 0 ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |Real.exp (-p.X t ω) * p.Y t ω| ≤ B)
    {S : Set Ω} (hS : MeasurableSet[F 0] S) :
    (∫ ω in S, Real.exp (-p.X T ω) * p.Y T ω ∂P) =
      ∫ ω in S, Real.exp (-p.X 0 ω) * p.Y 0 ω ∂P := by
  let Q := p.restrictInitial S hS
  have hQ : ∀ᵐ q ∂P, ∀ t ∈ Icc 0 T, |Real.exp (-Q.X t q) * Q.Y t q| ≤ B := by
    filter_upwards [hBound] with q hq t ht
    by_cases hmem : q ∈ S
    · simpa [Q, BackwardPair.restrictInitial, initialRestriction, hmem, max_eq_right ht.1] using hq t ht
    · simp [Q, BackwardPair.restrictInitial, initialRestriction, hmem, hB]
  have hV (t : ℝ) (ht : 0 ≤ t) (q : Ω) :
      Real.exp (-Q.X t q) * Q.Y t q = S.indicator (fun q => Real.exp (-p.X t q) * p.Y t q) q := by
    by_cases hmem : q ∈ S <;>
      simp [Q, BackwardPair.restrictInitial, initialRestriction, hmem, max_eq_right ht]
  have he := Q.terminal_signed_product_eq hT hB hQ
  simpa only [hV T hT, hV 0 le_rfl, integral_indicator (F.le _ _ hS)] using he

end SBM.SelectionBackwardLocalization

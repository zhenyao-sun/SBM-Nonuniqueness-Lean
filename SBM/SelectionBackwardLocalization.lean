import SBM.SelectionBackwardFirstHit
import SBM.SelectionBackwardDensityBudget

open MeasureTheory Set Filter Finset
open scoped Topology

namespace SBM.SelectionBackwardLocalization

open SBM.SelectionBackwardFirstHit SBM.SelectionBackwardStoppedCompensation
open SBM.SelectionBackwardDensityBudget SBM.SelectionStoppedMeshModulus SBM.SelectionStoppedSignedProduct

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ m₀}

/-- Exact backward-test data on a compact time interval, with globally
continuous versions and an adapted continuous local mass envelope. -/
structure BackwardPair (P : Measure Ω) (F : Filtration ℝ m₀) (T : ℝ) where
  X : ℝ → Ω → ℝ
  Y : ℝ → Ω → ℝ
  E : ℝ → Ω → ℝ
  M : ℝ → Ω → ℝ
  N : ℝ → Ω → ℝ
  A : ℝ → Ω → ℝ
  C : ℝ → Ω → ℝ
  a : Ω → ℝ → ℝ
  c : Ω → ℝ → ℝ
  X_adapted : Adapted F X
  Y_adapted : Adapted F Y
  E_adapted : Adapted F E
  X_continuous : ∀ ω, Continuous (fun t => X t ω)
  Y_continuous : ∀ ω, Continuous (fun t => Y t ω)
  E_continuous : ∀ ω, Continuous (fun t => E t ω)
  M_continuous : ∀ ω, Continuous (fun t => M t ω)
  N_continuous : ∀ ω, Continuous (fun t => N t ω)
  A_continuous : ∀ ω, Continuous (fun t => A t ω)
  C_continuous : ∀ ω, Continuous (fun t => C t ω)
  M_martingale : Martingale M F P
  N_martingale : Martingale N F P
  square_martingale : Martingale (fun t ω => M t ω^2-A t ω) F P
  cross_martingale : Martingale (fun t ω => M t ω*N t ω-C t ω) F P
  a_measurable : ∀ ω, Measurable (a ω)
  c_measurable : ∀ ω, Measurable (c ω)
  a_integrable : ∀ ω, IntervalIntegrable (a ω) volume 0 T
  c_integrable : ∀ ω, IntervalIntegrable (c ω) volume 0 T
  envelope : ∀ ω, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    a ω t ∈ Icc 0 (E t ω) ∧ |c ω t| ≤ E t ω
  A_primitive : ∀ t ∈ Icc 0 T, ∀ ω, A t ω = ∫ r in 0..t, a ω r
  C_primitive : ∀ t ∈ Icc 0 T, ∀ ω, C t ω = ∫ r in 0..t, c ω r
  X_decomposition : ∀ t ∈ Icc 0 T, ∀ ω, X t ω = X 0 ω + M t ω + A t ω/2
  Y_decomposition : ∀ t ∈ Icc 0 T, ∀ ω, Y t ω = Y 0 ω + N t ω + C t ω

namespace BackwardPair

variable {T : ℝ} (p : BackwardPair P F T)

/-- Choose levels above the initial values. The condition holds for all large
levels when the initial coordinates and envelope have a common deterministic bound. -/
def InitialBound (p : BackwardPair P F T) (K : ℝ) : Prop :=
  ∀ ω, |p.X 0 ω| ≤ K ∧ |p.Y 0 ω| ≤ K ∧ p.E 0 ω ≤ K

private theorem adapted_A : Adapted F p.A := by
  intro t
  have h := ((p.M_martingale.stronglyMeasurable t).pow 2).sub
    (p.square_martingale.stronglyMeasurable t)
  convert h using 1
  funext ω
  simp only [Pi.sub_apply,Pi.pow_apply,sub_sub_cancel]

private theorem adapted_C : Adapted F p.C := by
  intro t
  have h := ((p.M_martingale.stronglyMeasurable t).mul (p.N_martingale.stronglyMeasurable t)).sub
    (p.cross_martingale.stronglyMeasurable t)
  convert h using 1
  funext ω
  simp only [Pi.sub_apply,Pi.mul_apply,sub_sub_cancel]

/-- The canonical stopped mesh obtained from exact backward identities.
Its per-cell bracket bound is the stopping level times the cell length. -/
noncomputable def stoppedMesh [IsProbabilityMeasure P] {K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (h₀ : p.InitialBound K) (t : ℕ → ℝ) (ht : Monotone t)
    (l : ℕ) (hstart : t 0 = 0) (hend : t l = T) : StoppedMesh P K (K*T) := by
  let τ := firstHit T K p.X p.Y p.E
  have hτ : IsStoppingTime F τ := firstHit_isStoppingTime (K := K) hT p.X_adapted p.Y_adapted p.E_adapted
    p.X_continuous p.Y_continuous p.E_continuous
  have hτb (ω : Ω) := firstHit_mem_Icc hT (K := K) p.X p.Y p.E ω
  let X := stoppedProcess p.X τ
  let Y := stoppedProcess p.Y τ
  let M := stoppedProcess p.M τ
  let N := stoppedProcess p.N τ
  let A := stoppedProcess p.A τ
  let C := stoppedProcess p.C τ
  have hXm : Adapted F X := p.X_adapted.stoppedProcess p.X_continuous hτ
  have hYm : Adapted F Y := p.Y_adapted.stoppedProcess p.Y_continuous hτ
  have hAm : Adapted F A := p.adapted_A.stoppedProcess p.A_continuous hτ
  have hCm : Adapted F C := p.adapted_C.stoppedProcess p.C_continuous hτ
  have hstop := stopped_backward_martingales p.M_martingale p.N_martingale
    p.square_martingale p.cross_martingale p.M_continuous p.N_continuous p.A_continuous p.C_continuous hτ
  have hMm : Martingale M F P := hstop.1
  have hNm : Martingale N F P := hstop.2.1
  have hAA : Martingale (fun r ω => M r ω^2-A r ω) F P := hstop.2.2.1
  have hCC : Martingale (fun r ω => M r ω*N r ω-C r ω) F P := hstop.2.2.2
  have hr (i : ℕ) (hi : i ≤ l) : t i ∈ Icc 0 T :=
    ⟨by simpa only [hstart] using ht (Nat.zero_le i),by simpa only [hend] using ht hi⟩
  have hb (r : ℝ) (hr₀ : 0 ≤ r) (ω : Ω) : |X r ω| ≤ K ∧ |Y r ω| ≤ K :=
    (firstHit_stopped_bounds hT (p.X_continuous ω).continuousOn (p.Y_continuous ω).continuousOn
      (p.E_continuous ω).continuousOn (h₀ ω).1 (h₀ ω).2.1 (h₀ ω).2.2 hr₀).imp_right And.left
  have hmin (r : ℝ) (hr₀ : 0 ≤ r) (ω : Ω) : min r (τ ω) ∈ Icc 0 T :=
    ⟨le_min hr₀ (hτb ω).1,(min_le_right _ _).trans (hτb ω).2⟩
  have hcell {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T) (ω : Ω) :
      A u ω-A s ω ∈ Icc 0 (K*(u-s)) ∧ |C u ω-C s ω| ≤ K*(u-s) := by
    change p.A (min u (τ ω)) ω-p.A (min s (τ ω)) ω ∈ _ ∧
      |p.C (min u (τ ω)) ω-p.C (min s (τ ω)) ω| ≤ _
    rw [p.A_primitive _ (hmin u (hs.trans hsu) ω),p.A_primitive _ (hmin s hs ω),
      p.C_primitive _ (hmin u (hs.trans hsu) ω),p.C_primitive _ (hmin s hs ω)]
    refine stopped_primitive_cell_budget hs hsu hu (hτb ω).1 hK (p.a_measurable ω)
      (p.c_measurable ω) (p.a_integrable ω) (p.c_integrable ω) ?_
    filter_upwards [p.envelope ω,ae_restrict_mem measurableSet_Ioc] with r hr htr hrt
    have he := (firstHit_bounds hT (p.X_continuous ω).continuousOn (p.Y_continuous ω).continuousOn
      (p.E_continuous ω).continuousOn (h₀ ω).1 (h₀ ω).2.1 (h₀ ω).2.2 ⟨htr.1.le,hrt⟩).2.2
    exact ⟨⟨(hr.1).1,hr.1.2.trans he⟩,hr.2.trans he⟩
  have hAc (ω : Ω) : A 0 ω = 0 := by
    change p.A (min 0 (τ ω)) ω = 0
    rw [min_eq_left (hτb ω).1,p.A_primitive 0 ⟨le_rfl,hT⟩,intervalIntegral.integral_same]
  have hCc (ω : Ω) : C 0 ω = 0 := by
    change p.C (min 0 (τ ω)) ω = 0
    rw [min_eq_left (hτb ω).1,p.C_primitive 0 ⟨le_rfl,hT⟩,intervalIntegral.integral_same]
  have hxd {r : ℝ} (hr₀ : 0 ≤ r) (ω : Ω) :
      X r ω = p.X 0 ω+M r ω+A r ω/2 := p.X_decomposition _ (hmin r hr₀ ω) ω
  have hyd {r : ℝ} (hr₀ : 0 ≤ r) (ω : Ω) :
      Y r ω = p.Y 0 ω+N r ω+C r ω := p.Y_decomposition _ (hmin r hr₀ ω) ω
  have hML (r : ℝ) (hr : r ∈ Icc 0 T) : MemLp (M r) 2 P := by
    refine MemLp.of_bound ((hMm.stronglyMeasurable r).mono (F.le r)).aestronglyMeasurable
      (2*K+K*T/2) (ae_of_all _ fun ω => ?_)
    have hA : A r ω ∈ Icc 0 (K*r) := by
      simpa only [hAc ω,sub_zero] using (hcell le_rfl hr.1 hr.2 ω).1
    rw [Real.norm_eq_abs,show M r ω = X r ω-p.X 0 ω-A r ω/2 by linarith only [hxd hr.1 ω]]
    have hx : |X r ω-p.X 0 ω| ≤ 2*K := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb r hr.1 ω).1 (h₀ ω).1)
    refine (abs_sub _ _).trans (add_le_add hx ?_)
    rw [abs_of_nonneg (div_nonneg hA.1 (by norm_num))]
    exact div_le_div_of_nonneg_right (hA.2.trans (by
      simpa only [sub_zero] using mul_le_mul_of_nonneg_left hr.2 hK)) (by norm_num)
  have hNL (r : ℝ) (hr : r ∈ Icc 0 T) : MemLp (N r) 2 P := by
    refine MemLp.of_bound ((hNm.stronglyMeasurable r).mono (F.le r)).aestronglyMeasurable
      (2*K+K*T) (ae_of_all _ fun ω => ?_)
    have hC : |C r ω| ≤ K*r := by
      simpa only [hCc ω,sub_zero] using (hcell le_rfl hr.1 hr.2 ω).2
    rw [Real.norm_eq_abs,show N r ω = Y r ω-p.Y 0 ω-C r ω by linarith only [hyd hr.1 ω]]
    have hy : |Y r ω-p.Y 0 ω| ≤ 2*K := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb r hr.1 ω).2 (h₀ ω).2.1)
    exact (abs_sub _ _).trans (add_le_add hy (hC.trans (by
        simpa only [sub_zero] using mul_le_mul_of_nonneg_left hr.2 hK)))
  let G : Filtration ℕ m₀ := ⟨fun i => F (t i), fun _ _ hij => F.mono (ht hij), fun i => F.le (t i)⟩
  refine {
    length := l
    filtration := G
    X := fun i => X (t i)
    Y := fun i => Y (t i)
    M := fun i => M (t (i+1))-M (t i)
    N := fun i => N (t (i+1))-N (t i)
    A := fun i => A (t (i+1))-A (t i)
    C := fun i => C (t (i+1))-C (t i)
    budget := fun i => K*(t (i+1)-t i)
    budget_nonneg := fun i _ => mul_nonneg hK (sub_nonneg.mpr (ht (Nat.le_succ i)))
    budget_sum := by rw [sum_bracket_cell_budgets,hstart,hend,sub_zero]
    X_meas := fun i _ => (hXm (t i)).measurable
    Y_meas := fun i _ => (hYm (t i)).measurable
    M_meas := fun i _ => (hMm.stronglyMeasurable (t (i+1))).measurable.sub
      ((hMm.stronglyMeasurable (t i)).mono (F.mono (ht (Nat.le_succ i)))).measurable
    N_meas := fun i _ => ((hNm.stronglyMeasurable (t (i+1))).mono (F.le _)).measurable.sub
      ((hNm.stronglyMeasurable (t i)).mono (F.le _)).measurable
    A_meas := fun i _ => ((hAm (t (i+1))).mono (F.le _)).measurable.sub
      ((hAm (t i)).mono (F.le _)).measurable
    C_meas := fun i _ => ((hCm (t (i+1))).mono (F.le _)).measurable.sub
      ((hCm (t i)).mono (F.le _)).measurable
    X_bound := fun i hi ω => (hb (t i) (hr i hi).1 ω).1
    Y_bound := fun i hi ω => (hb (t i) (hr i hi).1 ω).2
    bracket_bound := fun i hi => ae_of_all _ (hcell (hr i hi.le).1 (ht (Nat.le_succ i)) (hr (i+1) hi).2)
    drift := fun i hi => ae_of_all _ fun ω => ?_
    martingale := fun i _ => ⟨condExp_increment_zero hMm (ht (Nat.le_succ i)),
      condExp_increment_zero hNm (ht (Nat.le_succ i))⟩
    bracket := fun i hi => ?_ }
  · constructor
    · simp only [Pi.sub_apply]
      linarith only [hxd (hr (i+1) hi).1 ω,hxd (hr i hi.le).1 ω]
    · simp only [Pi.sub_apply]
      linarith only [hyd (hr (i+1) hi).1 ω,hyd (hr i hi.le).1 ω]
  · have hst : t i ≤ t (i+1) := ht (Nat.le_succ i)
    have hm₁ := hML (t i) (hr i hi.le)
    have hm₂ := hML (t (i+1)) (hr (i+1) hi)
    have hn₁ := hNL (t i) (hr i hi.le)
    have hn₂ := hNL (t (i+1)) (hr (i+1) hi)
    have hA' : Martingale (fun r ω => M r ω * M r ω-A r ω) F P := by
      simpa only [pow_two] using hAA
    constructor
    · simpa only [pow_two] using
        (condExp_cross_increment_sub_compensator_zero hMm hMm hA' hst hm₁ hm₂ hm₁ hm₂)
    · exact condExp_cross_increment_sub_compensator_zero hMm hNm hCC hst hm₁ hm₂ hn₁ hn₂

private noncomputable def grid (T : ℝ) (j i : ℕ) : ℝ :=
  T*(i : ℝ)/((j : ℝ)+1)

private theorem grid_mono {T : ℝ} (hT : 0 ≤ T) (j : ℕ) : Monotone (grid T j) :=
  fun _ _ hij => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hT) (by positivity)

private theorem grid_end (T : ℝ) (j : ℕ) : grid T j (j+1) = T := by
  simp only [grid,Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel_right₀ _ (by positivity)

private theorem grid_step (T : ℝ) (j i : ℕ) :
    grid T j (i+1)-grid T j i = T/((j : ℝ)+1) := by
  simp only [grid,Nat.cast_add,Nat.cast_one]
  ring

/-- The signed exponential endpoint bound follows from the exact backward pair.
The localization levels increase above a common bound on the initial tests
and density envelope. -/
theorem terminal_signed_product_le [IsProbabilityMeasure P] (hT : 0 ≤ T)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hInitial : p.InitialBound K₀)
    (hY : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ p.Y t ω) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-p.X T ω)*p.Y T ω) ∂P) ≤
      ENNReal.ofReal (∫ ω, Real.exp (-p.X 0 ω)*p.Y 0 ω ∂P) := by
  let K (k : ℕ) := K₀+(k : ℝ)
  have hK (k : ℕ) : 0 ≤ K k := by dsimp [K]; positivity
  have hlevels : Tendsto K atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop n] with j hj
    have hj' : (n : ℝ) ≤ j := Nat.cast_le.mpr hj
    dsimp [K]
    linarith only [hK₀,hn,hj']
  have hi (k : ℕ) : p.InitialBound (K k) := fun ω =>
    let h := hInitial ω
    let hk : K₀ ≤ K k := le_add_of_nonneg_right (Nat.cast_nonneg k)
    ⟨h.1.trans hk,h.2.1.trans hk,h.2.2.trans hk⟩
  let τ (k : ℕ) := firstHit T (K k) p.X p.Y p.E
  let Q (k j : ℕ) := p.stoppedMesh hT (hK k) (hi k) (grid T j) (grid_mono hT j)
    (j+1) (by simp [grid]) (grid_end T j)
  have htime (j i : ℕ) (h : i ≤ j+1) : grid T j i ∈ Icc 0 T := by
    refine ⟨by unfold grid; positivity,?_⟩
    simpa only [grid_end] using grid_mono hT j h
  have htend : Tendsto (fun j : ℕ => T/((j : ℝ)+1)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
    simpa only [mul_one_div,mul_zero] using h
  refine signed_product_lintegral_le_of_continuous_stopped_meshes hK
    (fun k => mul_nonneg (hK k) hT) hK Q (s := Icc 0 T) isCompact_Icc (fun _ => grid T) ?_ ?_ ?_
    (f := fun k => stoppedProcess p.X (τ k)) (g := fun k => stoppedProcess p.Y (τ k)) ?_
    (X := fun k => stoppedProcess p.X (τ k) T) (Y := fun k => stoppedProcess p.Y (τ k) T) ?_ ?_ ?_
  · exact fun k j i hj => htime j i hj
  · intro k ε hε
    filter_upwards [htend.eventually_lt_const hε] with j hj i hi'
    rw [Real.dist_eq,grid_step,abs_of_nonneg (by positivity)]
    exact hj
  · intro k j i hj
    change K k*(grid T j (i+1)-grid T j i) ≤ _
    rw [Real.dist_eq,grid_step,abs_of_nonneg (by positivity)]
  · intro k
    apply ae_of_all _
    intro ω
    have hτc : Continuous (fun r : ℝ => min r (τ k ω)) := continuous_id.min continuous_const
    exact ⟨((p.X_continuous ω).comp hτc).continuousOn,((p.Y_continuous ω).comp hτc).continuousOn,
      fun _ _ _ => ⟨rfl,rfl⟩⟩
  · intro k j
    apply ae_of_all _
    intro ω
    have hτb : 0 ≤ τ k ω := (firstHit_mem_Icc hT (K := K k) p.X p.Y p.E ω).1
    change p.X (min (grid T j 0) (τ k ω)) ω = p.X 0 ω ∧
      p.Y (min (grid T j 0) (τ k ω)) ω = p.Y 0 ω ∧
      p.X (min (grid T j (j+1)) (τ k ω)) ω = p.X (min T (τ k ω)) ω ∧
      p.Y (min (grid T j (j+1)) (τ k ω)) ω = p.Y (min T (τ k ω)) ω
    simp only [grid_end,show grid T j 0 = 0 by simp [grid],min_eq_left hτb,and_self]
  · intro k
    exact hY.mono fun ω hw =>
      hw _ ⟨le_min hT (firstHit_mem_Icc hT (K := K k) p.X p.Y p.E ω).1,min_le_left _ _⟩
  · apply ae_of_all _
    intro ω
    have he := firstHit_eventually_eq_end hT hlevels ω (p.X_continuous ω).continuousOn
      (p.Y_continuous ω).continuousOn (p.E_continuous ω).continuousOn
    constructor
    · apply (tendsto_congr' ?_).mpr tendsto_const_nhds
      filter_upwards [he] with k hk
      simp only [stoppedProcess,τ,hk,min_self]
    · apply (tendsto_congr' ?_).mpr tendsto_const_nhds
      filter_upwards [he] with k hk
      simp only [stoppedProcess,τ,hk,min_self]

end BackwardPair

end SBM.SelectionBackwardLocalization

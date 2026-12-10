import SBM.SelectionBackwardLocalization
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SBM.SelectionBackwardInitialRestriction

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ m₀}

/-- Time-zero information is retained in the constant extension to negative times. -/
def startAtZeroFiltration (F : Filtration ℝ m₀) : Filtration ℝ m₀ :=
  ⟨fun t => F (max 0 t),fun _ _ h => F.mono (max_le_max_left 0 h),fun _ => F.le _⟩

/-- Keep the given process on an initial event, and use the identically zero
path outside the event. All times before zero use the value at zero. -/
noncomputable def initialRestriction (S : Set Ω) (U : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  S.indicator (U (max 0 t)) ω

private theorem restricted_adapted {S : Set Ω} (hS : MeasurableSet[F 0] S)
    {U : ℝ → Ω → ℝ} (hU : Adapted F U) :
    Adapted (startAtZeroFiltration F) (initialRestriction S U) := by
  intro t
  exact (hU (max 0 t)).indicator (F.mono (le_max_left 0 t) _ hS)

omit m₀ in
private theorem restricted_continuous (S : Set Ω) {U : ℝ → Ω → ℝ}
    (hU : ∀ ω, Continuous (fun t => U t ω)) (ω : Ω) :
    Continuous (fun t => initialRestriction S U t ω) := by
  by_cases hω : ω ∈ S
  · simpa only [initialRestriction,indicator_of_mem hω] using
      (hU ω).comp (continuous_const.max continuous_id)
  · simpa only [initialRestriction,indicator_of_notMem hω] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

/-- Restrict a martingale to an initial event by the conditional-expectation
indicator identity. -/
theorem martingale_initialRestriction {S : Set Ω} (hS : MeasurableSet[F 0] S)
    {U : ℝ → Ω → ℝ} (hU : Martingale U F P) :
    Martingale (initialRestriction S U) (startAtZeroFiltration F) P := by
  refine ⟨restricted_adapted hS hU.adapted,fun s t hst => ?_⟩
  have h := condExp_indicator (hU.integrable (max 0 t)) (F.mono (le_max_left 0 s) S hS)
  refine h.trans ?_
  filter_upwards [hU.condExp_ae_eq (max_le_max_left 0 hst)] with ω hw
  by_cases hω : ω ∈ S <;> simp [initialRestriction,hω,hw]

end SBM.SelectionBackwardInitialRestriction

namespace SBM.SelectionBackwardLocalization.BackwardPair

open SBM.SelectionBackwardInitialRestriction

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ m₀}
variable {T : ℝ} (p : BackwardPair P F T)

/-- Restrict all backward identities to the same initial event. Squares and
products keep the same indicator, so both compensators remain exact. -/
noncomputable def restrictInitial (S : Set Ω) (hS : MeasurableSet[F 0] S) :
    BackwardPair P (startAtZeroFiltration F) T := by
  classical
  refine {
    X := initialRestriction S p.X
    Y := initialRestriction S p.Y
    E := initialRestriction S p.E
    M := initialRestriction S p.M
    N := initialRestriction S p.N
    A := initialRestriction S p.A
    C := initialRestriction S p.C
    a := fun ω => if ω ∈ S then p.a ω else 0
    c := fun ω => if ω ∈ S then p.c ω else 0
    X_adapted := restricted_adapted hS p.X_adapted
    Y_adapted := restricted_adapted hS p.Y_adapted
    E_adapted := restricted_adapted hS p.E_adapted
    X_continuous := restricted_continuous S p.X_continuous
    Y_continuous := restricted_continuous S p.Y_continuous
    E_continuous := restricted_continuous S p.E_continuous
    M_continuous := restricted_continuous S p.M_continuous
    N_continuous := restricted_continuous S p.N_continuous
    A_continuous := restricted_continuous S p.A_continuous
    C_continuous := restricted_continuous S p.C_continuous
    M_martingale := martingale_initialRestriction hS p.M_martingale
    N_martingale := martingale_initialRestriction hS p.N_martingale
    square_martingale := ?_
    cross_martingale := ?_
    a_measurable := fun ω => ?_
    c_measurable := fun ω => ?_
    a_integrable := fun ω => ?_
    c_integrable := fun ω => ?_
    envelope := fun ω => ?_
    A_primitive := fun t ht ω => ?_
    C_primitive := fun t ht ω => ?_
    X_decomposition := fun t ht ω => ?_
    Y_decomposition := fun t ht ω => ?_ }
  · convert martingale_initialRestriction hS p.square_martingale using 1
    funext t ω
    by_cases hω : ω ∈ S <;> simp [initialRestriction,hω]
  · convert martingale_initialRestriction hS p.cross_martingale using 1
    funext t ω
    by_cases hω : ω ∈ S <;> simp [initialRestriction,hω]
  · split_ifs <;> first | exact p.a_measurable ω | exact measurable_const
  · split_ifs <;> first | exact p.c_measurable ω | exact measurable_const
  · split_ifs <;> first | exact p.a_integrable ω | exact IntervalIntegrable.zero
  · split_ifs <;> first | exact p.c_integrable ω | exact IntervalIntegrable.zero
  · by_cases hω : ω ∈ S
    · filter_upwards [p.envelope ω,ae_restrict_mem measurableSet_Ioc] with t h ht
      simpa only [if_pos hω,initialRestriction,indicator_of_mem hω,max_eq_right ht.1.le] using h
    · exact ae_of_all _ fun _ => by simp [hω,initialRestriction]
  · by_cases hω : ω ∈ S <;> simp [initialRestriction,hω,max_eq_right ht.1,p.A_primitive t ht ω]
  · by_cases hω : ω ∈ S <;> simp [initialRestriction,hω,max_eq_right ht.1,p.C_primitive t ht ω]
  · by_cases hω : ω ∈ S <;> simp [initialRestriction,hω,max_eq_right ht.1,p.X_decomposition t ht ω]
  · by_cases hω : ω ∈ S <;> simp [initialRestriction,hω,max_eq_right ht.1,p.Y_decomposition t ht ω]

/-- The initial level event tests both signed coordinates and the density
envelope at time zero. These events exhaust the sample space. -/
def initialLevel (K : ℝ) : Set Ω :=
  {ω | |p.X 0 ω| ≤ K ∧ |p.Y 0 ω| ≤ K ∧ p.E 0 ω ≤ K}

theorem initialLevel_measurable (K : ℝ) : MeasurableSet[F 0] (p.initialLevel K) :=
  (measurableSet_le (continuous_abs.measurable.comp (p.X_adapted 0).measurable) measurable_const).inter
    ((measurableSet_le (continuous_abs.measurable.comp (p.Y_adapted 0).measurable) measurable_const).inter
      (measurableSet_le (p.E_adapted 0).measurable measurable_const))

private theorem restrictInitial_level_bound {K : ℝ} (hK : 0 ≤ K) :
    (p.restrictInitial (p.initialLevel K) (p.initialLevel_measurable K)).InitialBound K := by
  intro ω
  by_cases hω : ω ∈ p.initialLevel K
  · simpa only [restrictInitial,initialRestriction,indicator_of_mem hω,max_self] using hω
  · simp [restrictInitial,initialRestriction,hω,hK]

/-- The terminal signed exponential inequality with arbitrary initial values.
The initial events are exhausted inside the extended-real integrals. -/
theorem terminal_signed_product_lintegral_le [IsProbabilityMeasure P] (hT : 0 ≤ T)
    (hY : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ p.Y t ω) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-p.X T ω)*p.Y T ω) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p.X 0 ω)*p.Y 0 ω) ∂P := by
  let S (n : ℕ) := p.initialLevel (n:ℝ)
  let Q (n : ℕ) := p.restrictInitial (S n) (p.initialLevel_measurable n)
  let V (t : ℝ) (ω : Ω) := ENNReal.ofReal (Real.exp (-p.X t ω)*p.Y t ω)
  let Z (t : ℝ) (n : ℕ) := (S n).indicator (V t)
  have he (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (ω : Ω) :
      ENNReal.ofReal (Real.exp (-(Q n).X t ω)*(Q n).Y t ω) = Z t n ω := by
    by_cases hω : ω ∈ S n <;> simp [Q,Z,V,restrictInitial,initialRestriction,hω,max_eq_right ht]
  have hQi (n : ℕ) : Integrable (fun ω => Real.exp (-(Q n).X 0 ω)*(Q n).Y 0 ω) P := by
    have hx := (((Q n).X_adapted 0).mono ((startAtZeroFiltration F).le 0)).measurable
    have hy := (((Q n).Y_adapted 0).mono ((startAtZeroFiltration F).le 0)).measurable
    refine Integrable.of_bound ((Real.continuous_exp.measurable.comp hx.neg).mul hy).aestronglyMeasurable
      (Real.exp (n:ℝ)*n) (ae_of_all _ fun ω => ?_)
    have hb := p.restrictInitial_level_bound (Nat.cast_nonneg n) ω
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans hb.1))
      hb.2.1 (abs_nonneg _) (Real.exp_pos _).le
  have hQY (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ (Q n).Y t ω := by
    filter_upwards [hY] with ω hw t ht
    by_cases hω : ω ∈ S n <;> simp [Q,restrictInitial,initialRestriction,hω,max_eq_right ht.1,hw t ht]
  have hbound (n : ℕ) : (∫⁻ ω, Z T n ω ∂P) ≤ ∫⁻ ω, V 0 ω ∂P := by
    rw [← lintegral_congr (he T hT n)]
    refine ((Q n).terminal_signed_product_le hT (Nat.cast_nonneg n)
      (p.restrictInitial_level_bound (Nat.cast_nonneg n)) (hQY n)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hQi n)
      ((hQY n).mono fun ω hw => mul_nonneg (Real.exp_pos _).le (hw 0 ⟨le_rfl,hT⟩)),
      lintegral_congr (he 0 le_rfl n)]
    exact lintegral_mono (indicator_le_self' (fun _ _ => zero_le'))
  have hevent (ω : Ω) : ∀ᶠ n in atTop, ω ∈ S n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max |p.X 0 ω| (max |p.Y 0 ω| (p.E 0 ω)))
    filter_upwards [eventually_ge_atTop n] with j hj
    have h := hn.le.trans (Nat.cast_le.mpr hj : (n:ℝ) ≤ j)
    exact ⟨(le_max_left _ _).trans h,
      ((le_max_left _ _).trans (le_max_right _ _)).trans h,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
  have hVmeas : Measurable (V T) := by
    have hx := ((p.X_adapted T).mono (F.le _)).measurable
    have hy := ((p.Y_adapted T).mono (F.le _)).measurable
    exact ((Real.continuous_exp.measurable.comp hx.neg).mul hy).ennreal_ofReal
  change (∫⁻ ω, V T ω ∂P) ≤ _
  calc
    _ = ∫⁻ ω, liminf (fun n => Z T n ω) atTop ∂P := by
      apply lintegral_congr
      intro ω
      have hh : Tendsto (fun n => Z T n ω) atTop (𝓝 (V T ω)) := by
        apply (tendsto_congr' ((hevent ω).mono fun n hn => indicator_of_mem hn _)).mpr
        exact tendsto_const_nhds
      exact hh.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, Z T n ω ∂P) atTop := lintegral_liminf_le fun n =>
      hVmeas.indicator (F.le 0 _ (p.initialLevel_measurable n))
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

end SBM.SelectionBackwardLocalization.BackwardPair

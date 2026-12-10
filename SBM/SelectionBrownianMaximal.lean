import Mathlib.Probability.CondVar
import Mathlib.Probability.HasLaw
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Topology.Instances.Rat

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SBM.SelectionBrownianMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Squaring a square-integrable martingale gives a submartingale, by nonnegativity
of the conditional variance. -/
theorem submartingale_sq {ι : Type*} [Preorder ι] {ℱ : Filtration ι mΩ}
    {X : ι → Ω → ℝ} (hX : Martingale X ℱ μ) (h₂ : ∀ t, MemLp (X t) 2 μ) :
    Submartingale (fun t ω => X t ω ^ 2) ℱ μ := by
  refine ⟨fun t => (hX.1 t).pow 2, ?_, fun t => (h₂ t).integrable_sq⟩
  intro t u htu
  have hnonneg := condExp_nonneg (m := ℱ t) (μ := μ) (f := fun ω =>
    (X u ω - (μ[X u | ℱ t]) ω) ^ 2) (ae_of_all _ fun _ => sq_nonneg _)
  filter_upwards [hnonneg, condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le t) (h₂ u),
    hX.2 t u htu] with ω hn hvar heq
  have hvar' : 0 ≤ (μ[(X u) ^ 2 | ℱ t]) ω - ((μ[X u | ℱ t]) ω) ^ 2 :=
    by
      have h : 0 ≤ Var[X u; μ | ℱ t] ω := hn
      rw [hvar] at h
      exact h
  simpa only [heq] using sub_nonneg.mp hvar'

/-- Doob's maximal inequality on any finite subset of an ordered time
axis. The last observation is the deterministic terminal time. -/
theorem finite_crossing_le {ι : Type*} [LinearOrder ι] {ℱ : Filtration ι mΩ}
    {X : ι → Ω → ℝ} (hX : Submartingale X ℱ μ) (hX₀ : ∀ t ω, 0 ≤ X t ω)
    (T : Finset ι) (b : ι) (hb : ∀ t ∈ T, t ≤ b) {a : ℝ} (ha : 0 < a) :
    μ {ω | ∃ t ∈ T, a ≤ X t ω} ≤ ENNReal.ofReal ((∫ ω, X b ω ∂μ) / a) := by
  classical
  let t (n : ℕ) : ι := if h : n < T.card then T.orderEmbOfFin rfl ⟨n, h⟩ else b
  have hmono : Monotone t := by
    intro i j hij
    by_cases hj : j < T.card
    · have hi := hij.trans_lt hj
      simp only [t, dif_pos hi, dif_pos hj]
      exact (T.orderEmbOfFin rfl).monotone hij
    · by_cases hi : i < T.card
      · simpa only [t, dif_pos hi, dif_neg hj] using hb _ (T.orderEmbOfFin_mem rfl ⟨i, hi⟩)
      · simp [t, hi, hj]
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun n => ℱ (t n), fun _ _ hij => ℱ.mono (hmono hij), fun n => ℱ.le (t n)⟩
  have hh : Submartingale (fun n => X (t n)) 𝒢 μ := by
    exact ⟨fun n => hX.1 _, fun _ _ hij => hX.ae_le_condExp (hmono hij), fun n => hX.integrable _⟩
  let A := {ω | a ≤ (Finset.range (T.card + 1)).sup' Finset.nonempty_range_add_one
    (fun n => X (t n) ω)}
  have hA : {ω | ∃ u ∈ T, a ≤ X u ω} ⊆ A := by
    rintro ω ⟨u, hu, hx⟩
    obtain ⟨i, hi⟩ : u ∈ Set.range (T.orderEmbOfFin rfl) := by
      simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hu
    have hit : t i = u := by simpa [t, i.isLt] using hi
    change a ≤ (Finset.range (T.card + 1)).sup' Finset.nonempty_range_add_one (fun n => X (t n) ω)
    exact (Finset.le_sup'_iff Finset.nonempty_range_add_one).mpr ⟨i, Finset.mem_range.mpr (i.isLt.trans (Nat.lt_succ_self _)),
      hit.symm ▸ hx⟩
  have hend : t T.card = b := by simp [t]
  let ε : ℝ≥0 := ⟨a, ha.le⟩
  have hm : (ε : ℝ≥0∞) * μ A ≤ ENNReal.ofReal (∫ ω in A, X (t T.card) ω ∂μ) :=
    maximal_ineq hh (fun n ω => hX₀ (t n) ω) (ε := ε) T.card
  have hInt : (∫ ω in A, X (t T.card) ω ∂μ) ≤ ∫ ω, X b ω ∂μ := by
    rw [hend]
    exact integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (hX₀ b)) (hX.integrable b)
  have hE : 0 ≤ ∫ ω, X b ω ∂μ := integral_nonneg (hX₀ b)
  refine (measure_mono hA).trans ?_
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ A) (div_nonneg hE ha.le)).2
  apply (le_div_iff₀ ha).2
  have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hm.trans (ENNReal.ofReal_le_ofReal hInt))
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hE] at hm'
  simpa only [ε, measureReal_def, mul_comm] using hm'

/-- A crossing on a countable grid is controlled by the same terminal
expectation. Finite subgrids form a directed exhaustion. -/
theorem countable_crossing_le {ι : Type*} [LinearOrder ι] {ℱ : Filtration ι mΩ}
    {X : ι → Ω → ℝ} (hX : Submartingale X ℱ μ) (hX₀ : ∀ t ω, 0 ≤ X t ω)
    {S : Set ι} (hS : S.Countable) {b : ι} (hb : ∀ t ∈ S, t ≤ b) {a : ℝ} (ha : 0 < a) :
    μ {ω | ∃ t ∈ S, a ≤ X t ω} ≤ ENNReal.ofReal ((∫ ω, X b ω ∂μ) / a) := by
  classical
  letI := hS.to_subtype
  let A (T : Finset S) := {ω | ∃ t ∈ T, a ≤ X t.1 ω}
  have hdir : Directed (· ⊆ ·) A := by
    intro T U
    exact ⟨T ∪ U, (fun ω ⟨t, h, hx⟩ => ⟨t, Finset.mem_union_left _ h, hx⟩),
      (fun ω ⟨t, h, hx⟩ => ⟨t, Finset.mem_union_right _ h, hx⟩)⟩
  have hunion : {ω | ∃ t ∈ S, a ≤ X t ω} = ⋃ T, A T := by
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨{⟨t, ht⟩}, ⟨t, ht⟩, Finset.mem_singleton_self _, hx⟩
    · rintro ⟨T, t, _, hx⟩
      exact ⟨t, t.2, hx⟩
  rw [hunion, hdir.measure_iUnion]
  refine iSup_le fun T => ?_
  have himage : A T = {ω | ∃ t ∈ T.image Subtype.val, a ≤ X t ω} := by
    ext ω
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, Finset.mem_image_of_mem Subtype.val ht, hx⟩
    · rintro ⟨t, ht, hx⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u, hu, hx⟩
  rw [himage]
  exact finite_crossing_le hX hX₀ _ b (fun t ht => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact hb _ u.2) ha

/-- The non-strict continuous-time crossing bound. A crossing of level
`d` is detected at each smaller level on the interior rational grid.
Continuity is only required almost surely. -/
theorem continuous_crossing_le {ℱ : Filtration ℝ mΩ} {X : ℝ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) (hX₀ : ∀ t ω, 0 ≤ X t ω)
    {s b d : ℝ} (hs : s < b) (hd : 0 < d)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc s b)) :
    μ.real {ω | ∃ t ∈ Icc s b, d ≤ X t ω} ≤ (∫ ω, X b ω ∂μ) / d := by
  let S := Set.range (fun q : ℚ => (q : ℝ)) ∩ Ioo s b
  let A := {ω | ∃ t ∈ Icc s b, d ≤ X t ω}
  have hS : S.Countable := (countable_range _).mono inter_subset_left
  have hdense : Icc s b ⊆ closure S := by
    rw [← closure_Ioo hs.ne]
    have hr : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
    apply closure_minimal _ isClosed_closure
    simpa only [S, inter_comm] using hr.open_subset_closure_inter (isOpen_Ioo (a := s) (b := b))
  have hclose : closure S ⊆ Icc s b :=
    closure_minimal (fun _ ht => ⟨ht.2.1.le, ht.2.2.le⟩) isClosed_Icc
  have hE : 0 ≤ ∫ ω, X b ω ∂μ := integral_nonneg (hX₀ b)
  have hbelow (a : ℝ) (ha : 0 < a) (had : a < d) :
      μ.real A ≤ (∫ ω, X b ω ∂μ) / a := by
    have hsub : A ≤ᵐ[μ] {ω | ∃ t ∈ S, a ≤ X t ω} := hcont.mono fun ω hω hA => by
      classical
      by_contra hno
      obtain ⟨t, ht, hxt⟩ := hA
      have hle (u : ℝ) (hu : u ∈ S) : X u ω ≤ a :=
        le_of_lt (lt_of_not_ge fun hu' => hno ⟨u, hu, hu'⟩)
      exact (not_le_of_gt had) (hxt.trans
        (le_on_closure hle (hω.mono hclose) continuousOn_const (hdense ht)))
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ A) (div_nonneg hE ha.le)).1
      ((measure_mono_ae hsub).trans (countable_crossing_le hX hX₀ hS
        (fun _ ht => ht.2.2.le) ha))
  change μ.real A ≤ _
  by_contra hn
  have hthreshold : (∫ ω, X b ω ∂μ) / μ.real A < d := by
    have hp : 0 < μ.real A := (div_nonneg hE hd.le).trans_lt (lt_of_not_ge hn)
    apply (div_lt_iff₀ hp).2
    rw [mul_comm]
    exact (div_lt_iff₀ hd).1 (lt_of_not_ge hn)
  obtain ⟨a, ha, had⟩ := exists_between hthreshold
  have ha₀ : 0 < a := (div_nonneg hE measureReal_nonneg).trans_lt ha
  have hp : 0 < μ.real A := (div_nonneg hE hd.le).trans_lt (lt_of_not_ge hn)
  have hlt := (div_lt_iff₀ hp).1 ha
  have hle := (le_div_iff₀ ha₀).1 (hbelow a ha₀ had)
  exact (not_lt_of_ge hle) (by simpa [mul_comm] using hlt)

omit [IsFiniteMeasure μ] in
/-- A real random variable with a centered Gaussian law is square
integrable and its second moment is the stated variance. -/
theorem gaussian_level_moments {Z : Ω → ℝ} {q : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 q) μ) :
    MemLp Z 2 μ ∧ (∫ ω, Z ω ^ 2 ∂μ) = (q : ℝ) := by
  have hLp : MemLp id 2 (μ.map Z) := hZ.map_eq.symm ▸ memLp_id_gaussianReal 2
  refine ⟨hLp.comp_of_map hZ.aemeasurable, ?_⟩
  have heq := hZ.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := q)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa only [Function.comp_apply, sub_zero] using heq.trans (by simpa only [sub_zero] using hv)

/-- Brownian maximal crossing bound on a selected proposal interval.
The defining inputs are adaptedness, centered Gaussian increments with
elapsed-time variance, independence from the past, and continuity. -/
theorem brownian_interval_crossing_le
    {ℱ : Filtration ℝ mΩ} {C : ℝ → Ω → ℝ} {s m D : ℝ}
    (hm : 0 < m) (hD : 0 < D)
    (hC₀ : C s =ᵐ[μ] 0)
    (hC : ∀ᵐ ω ∂μ, ContinuousOn (fun t => C t ω) (Icc s (s + m)))
    (had : ∀ t ∈ Icc s (s + m), StronglyMeasurable[ℱ t] (C t))
    (hlaw : ∀ t ∈ Icc s (s + m), ∀ u ∈ Icc s (s + m), t ≤ u →
      HasLaw (C u - C t) (gaussianReal 0 (u - t).toNNReal) μ)
    (hindep : ∀ t ∈ Icc s (s + m), ∀ u ∈ Icc s (s + m), t ≤ u →
      Indep ((borel ℝ).comap (C u - C t)) (ℱ t) μ) :
    μ.real {ω | ∃ t ∈ Icc s (s + m), D * Real.sqrt m ≤ |C t ω|} ≤ 1 / D ^ 2 := by
  let b := s + m
  have hs : s < b := lt_add_of_pos_right _ hm
  let clip (t : ℝ) := max s (min t b)
  have hclip : ∀ t, clip t ∈ Icc s b := fun t =>
    ⟨le_max_left _ _, max_le hs.le (min_le_right t b)⟩
  have hfix {t : ℝ} (ht : t ∈ Icc s b) : clip t = t := by
    simp [clip, min_eq_left ht.2, max_eq_right ht.1]
  have hmono : Monotone clip := fun _ _ hij => max_le_max_left _ (min_le_min_right _ hij)
  have hlevel (t : ℝ) (ht : t ∈ Icc s b) :
      HasLaw (C t) (gaussianReal 0 (t - s).toNNReal) μ := by
    apply (hlaw s ⟨le_rfl, hs.le⟩ t ht ht.1).congr
    filter_upwards [hC₀] with ω hω
    change C t ω = C t ω - C s ω
    simp only [Pi.zero_apply] at hω
    rw [hω, sub_zero]
  let ℱ' : Filtration ℝ mΩ :=
    ⟨fun t => ℱ (clip t), fun _ _ h => ℱ.mono (hmono h), fun t => ℱ.le (clip t)⟩
  have hLp (t : ℝ) : MemLp (C (clip t)) 2 μ :=
    (gaussian_level_moments (hlevel _ (hclip t))).1
  have hM : Martingale (fun t => C (clip t)) ℱ' μ := by
    refine ⟨fun t => had _ (hclip t), ?_⟩
    intro t u htu
    let i := clip t
    let j := clip u
    let Δ := C j - C i
    have hΔ := hlaw i (hclip t) j (hclip u) (hmono htu)
    have hΔmean : (∫ ω, Δ ω ∂μ) = 0 :=
      hΔ.integral_eq.trans integral_id_gaussianReal
    have hΔM : (borel ℝ).comap Δ ≤ mΩ :=
      (((had j (hclip u)).mono (ℱ.le j)).sub ((had i (hclip t)).mono (ℱ.le i))).measurable.comap_le
    have hΔlocal : StronglyMeasurable[(borel ℝ).comap Δ] Δ :=
      (Measurable.of_comap_le le_rfl).stronglyMeasurable
    have hcond := condExp_indep_eq hΔM (ℱ.le i) hΔlocal
      (hindep i (hclip t) j (hclip u) (hmono htu))
    have hi : Integrable (C i) μ := (hLp t).integrable one_le_two
    have hj : Integrable (C j) μ := (hLp u).integrable one_le_two
    change μ[C j | ℱ i] =ᵐ[μ] C i
    rw [show C j = C i + Δ by simp [Δ]]
    filter_upwards [condExp_add hi (hj.sub hi) (ℱ i), hcond] with ω hadd hzero
    rw [hadd, Pi.add_apply, condExp_of_stronglyMeasurable (ℱ.le i) (had i (hclip t)) hi,
      hzero, hΔmean, add_zero]
  have hsq := submartingale_sq hM hLp
  have hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => C (clip t) ω ^ 2) (Icc s b) := by
    filter_upwards [hC] with ω hω
    exact (hω.pow 2).congr (fun t ht => by rw [hfix ht])
  have hD' : 0 < D * Real.sqrt m := mul_pos hD (Real.sqrt_pos.mpr hm)
  have hprob := continuous_crossing_le hsq (fun _ _ => sq_nonneg _) hs (sq_pos_of_pos hD') hcont
  have hsubset : {ω | ∃ t ∈ Icc s b, D * Real.sqrt m ≤ |C t ω|} ⊆
      {ω | ∃ t ∈ Icc s b, (D * Real.sqrt m) ^ 2 ≤ C (clip t) ω ^ 2} := by
    rintro ω ⟨t, ht, hhit⟩
    refine ⟨t, ht, ?_⟩
    rw [hfix ht, ← sq_abs (C t ω)]
    exact pow_le_pow_left₀ hD'.le hhit 2
  have hvar : (∫ ω, C (clip b) ω ^ 2 ∂μ) = m := by
    rw [hfix (show b ∈ Icc s b from ⟨hs.le, le_rfl⟩)]
    have hv := (gaussian_level_moments (hlevel b ⟨hs.le, le_rfl⟩)).2
    simpa [b, Real.coe_toNNReal m hm.le] using hv
  refine ((measureReal_mono hsubset).trans hprob).trans_eq ?_
  rw [hvar, mul_pow, Real.sq_sqrt hm.le]
  field_simp [hD.ne', hm.ne']

end SBM.SelectionBrownianMaximal

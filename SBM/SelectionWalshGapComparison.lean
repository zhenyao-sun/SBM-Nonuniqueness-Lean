import SBM.SelectionIntegratingFactorMesh
import SBM.SelectionWalshFrozenGap
import SBM.SelectionFiniteComparison

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace SBM.SelectionWalshGapComparison

open SBM SBM.SelectionWalshFrozenGap SBM.SelectionCenteredBracketMesh
  SBM.SelectionSignedMeshEnergy SBM.SelectionSignedProductLimit SBM.SelectionIntegratingFactorMesh SBM.SelectionSignedProductTaylor

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The spatial cross energy accumulated on a time cell. -/
noncomputable def crossCell (g h : PredictableL2 F) (s t : ℝ) (ω : Ω) : ℝ :=
  ∫ p in Ioc s t ×ˢ (univ : Set ℝ), g.val (ω, p) * h.val (ω, p) ∂intensity

private theorem memLp_increment (W : WhiteNoise F) (g : PredictableL2 F) (s t : ℝ) :
    MemLp (walshIncrement W g s t) 2 P := by
  have hs (r : ℝ) : MemLp (W.walshProcess g r) 2 P :=
    MemLp.ae_eq (W.walshProcess_ae_eq g r).symm (Lp.memLp _)
  exact (hs t).sub (hs s)

/-- Conditional centering for the actual Walsh cross-cell compensator.
Taking both integrands equal gives the square-bracket identity. -/
theorem condExp_walsh_crossCell_zero (W : WhiteNoise F) (g h : PredictableL2 F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[(fun ω => walshIncrement W g s t ω * walshIncrement W h s t ω -
      crossCell g h s t ω) | F.filtration s] =ᵐ[P] 0 := by
  let Q := Ioc s t ×ˢ (univ : Set ℝ)
  let f (z : Ω × SpaceTime) := g.val z * h.val z
  have hQi (A : Set Ω) : Integrable f ((P.restrict A).prod (intensity.restrict Q)) := by
    rw [Measure.prod_restrict]
    exact (g.squareIntegrable.integrable_mul h.squareIntegrable).integrableOn
  have hi : Integrable (crossCell g h s t) P := by
    simpa only [crossCell, Measure.restrict_univ] using (hQi univ).integral_prod_left
  have hprod : Integrable (fun ω => walshIncrement W g s t ω * walshIncrement W h s t ω) P :=
    (memLp_increment W g s t).integrable_mul (memLp_increment W h s t)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.filtration.le s) (hprod.sub hi)
    (fun _ _ _ => integrableOn_zero) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro A hA _
  have hS : futureEvent A s ∩ timeCut Ω t = A ×ˢ Q := by
    ext z
    simp only [futureEvent, timeCut, Q, mem_inter_iff, mem_prod, mem_univ, Set.mem_Ioi,
      Set.mem_Ioc, and_true, true_and]
    constructor
    · rintro ⟨⟨hω, hr⟩, _, ht⟩
      exact ⟨hω, hr, ht⟩
    · rintro ⟨hω, hr, ht⟩
      exact ⟨⟨hω, hr⟩, hs.trans_lt hr, ht⟩
  have he := W.setIntegral_mul_walsh_increment g h A hs hst hA
  change (∫ ω in A, walshIncrement W g s t ω * walshIncrement W h s t ω ∂P) = _ at he
  rw [hS, noiseProductMeasure, ← Measure.prod_restrict, integral_prod _ (hQi A)] at he
  change _ = ∫ ω in A, crossCell g h s t ω ∂P at he
  simp only [Pi.zero_apply, integral_zero]
  rw [integral_sub hprod.integrableOn hi.integrableOn, he, sub_self]

omit [IsProbabilityMeasure P] in
private theorem inMeasure_of_meanSquare {Z : ℕ → Ω → ℝ}
    (hZ : ∀ j, MemLp (Z j) 2 P)
    (h : Tendsto (fun j => ∫ ω, Z j ω ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    (fun j => (hZ j).1) aestronglyMeasurable_zero
  simp only [sub_zero]
  have he (j : ℕ) : eLpNorm (Z j) 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, Z j ω ^ 2 ∂P)) := by
    rw [(hZ j).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp_rw [he]
  simpa only [Function.comp_apply, Real.sqrt_zero, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp h)

omit [IsProbabilityMeasure P] in
private theorem inMeasure_of_meanAbs {Z : ℕ → Ω → ℝ}
    (hZ : ∀ j, Integrable (Z j) P)
    (h : Tendsto (fun j => ∫ ω, |Z j ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num)
    (fun j => (hZ j).1) aestronglyMeasurable_zero
  simp only [sub_zero]
  have he (j : ℕ) : eLpNorm (Z j) 1 P = ENNReal.ofReal (∫ ω, |Z j ω| ∂P) := by
    rw [((memLp_one_iff_integrable).2 (hZ j)).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num)]
    simp [Real.norm_eq_abs]
  simp_rw [he]
  simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

omit [IsProbabilityMeasure P] in
private theorem common_subsequence {Z₁ Z₂ Z₃ Z₄ : ℕ → Ω → ℝ}
    (h₁ : TendstoInMeasure P Z₁ atTop 0) (h₂ : TendstoInMeasure P Z₂ atTop 0)
    (h₃ : TendstoInMeasure P Z₃ atTop 0) (h₄ : TendstoInMeasure P Z₄ atTop 0) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ ω ∂P,
      Tendsto (fun j => Z₁ (n j) ω) atTop (𝓝 0) ∧
      Tendsto (fun j => Z₂ (n j) ω) atTop (𝓝 0) ∧
      Tendsto (fun j => Z₃ (n j) ω) atTop (𝓝 0) ∧
      Tendsto (fun j => Z₄ (n j) ω) atTop (𝓝 0) := by
  obtain ⟨n₁, hn₁, h₁'⟩ := h₁.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, h₂'⟩ := (h₂.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨n₃, hn₃, h₃'⟩ := ((h₃.comp hn₁.tendsto_atTop).comp hn₂.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨n₄, hn₄, h₄'⟩ :=
    (((h₄.comp hn₁.tendsto_atTop).comp hn₂.tendsto_atTop).comp hn₃.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨n₁ ∘ n₂ ∘ n₃ ∘ n₄, hn₁.comp (hn₂.comp (hn₃.comp hn₄)), ?_⟩
  filter_upwards [h₁', h₂', h₃', h₄'] with ω ha hb hc hd
  exact ⟨((ha.comp hn₂.tendsto_atTop).comp hn₃.tendsto_atTop).comp hn₄.tendsto_atTop,
    (hb.comp hn₃.tendsto_atTop).comp hn₄.tendsto_atTop, hc.comp hn₄.tendsto_atTop, hd⟩

/-- Localized time-cell data for a single coordinate of a finite Walsh
gap. Drift and forcing are ordinary time increments. Brackets are the
actual spatial energies of the two common-noise Walsh projections. -/
structure LocalizedGapMesh (W : WhiteNoise F) (g h : PredictableL2 F)
    (X Y : ℝ → Ω → ℝ) (T K R D L : ℝ) where
  length : ℕ → ℕ
  time : ℕ → ℕ → ℝ
  time_zero : ∀ j, time j 0 = 0
  time_end : ∀ j, time j (length j) = T
  time_mono : ∀ j, Monotone (time j)
  delta : ℕ → Ω → ℝ
  delta_measurable : ∀ j, Measurable (delta j)
  delta_bound : ∀ j ω, delta j ω ∈ Icc 0 R
  delta_limit : ∀ᵐ ω ∂P, Tendsto (fun j => delta j ω) atTop (𝓝 0)
  diagonal : ℕ → ℕ → Ω → ℝ
  drift : ℕ → ℕ → Ω → ℝ
  forcing : ℕ → ℕ → Ω → ℝ
  diagonal_meas : ∀ j i, i < length j → Measurable (diagonal j i)
  drift_meas : ∀ j i, i < length j → Measurable (drift j i)
  forcing_meas : ∀ j i, i < length j → Measurable (forcing j i)
  X_meas : ∀ j i, i ≤ length j → Measurable[F.filtration (time j i)] (X (time j i))
  Y_meas : ∀ j i, i ≤ length j → Measurable[F.filtration (time j i)] (Y (time j i))
  X_bound : ∀ j i, i ≤ length j → ∀ ω, |X (time j i) ω| ≤ K
  Y_bound : ∀ j i, i ≤ length j → ∀ ω, |Y (time j i) ω| ≤ K
  budget : ℕ → ℕ → ℝ
  maxBudget : ℕ → ℝ
  maxBudget_nonneg : ∀ j, 0 ≤ maxBudget j
  maxBudget_limit : Tendsto maxBudget atTop (𝓝 0)
  cell_budget : ∀ j i, i < length j → budget j i ∈ Icc 0 (maxBudget j)
  total_budget : ∀ j, ∑ i ∈ range (length j), budget j i ≤ D
  square_meas : ∀ j i, i < length j → Measurable[F.filtration (time j (i + 1))]
    (crossCell g g (time j i) (time j (i + 1)))
  cross_meas : ∀ j i, i < length j → Measurable[F.filtration (time j (i + 1))]
    (crossCell g h (time j i) (time j (i + 1)))
  square_bound : ∀ j i, i < length j → ∀ᵐ ω ∂P,
    crossCell g g (time j i) (time j (i + 1)) ω ∈ Icc 0 (budget j i)
  cross_bound : ∀ j i, i < length j → ∀ᵐ ω ∂P,
    |crossCell g h (time j i) (time j (i + 1)) ω| ≤ budget j i
  increments : ∀ j i, i < length j → ∀ᵐ ω ∂P,
    X (time j (i + 1)) ω - X (time j i) ω =
      walshIncrement W g (time j i) (time j (i + 1)) ω + diagonal j i ω -
        crossCell g g (time j i) (time j (i + 1)) ω / 2 ∧
    Y (time j (i + 1)) ω - Y (time j i) ω =
      walshIncrement W h (time j i) (time j (i + 1)) ω + drift j i ω
  oscillation : ∀ j i, i < length j → ∀ᵐ ω ∂P,
    |X (time j (i + 1)) ω - X (time j i) ω| ≤ delta j ω ∧
    |Y (time j (i + 1)) ω - Y (time j i) ω| ≤ delta j ω ∧
    |walshIncrement W g (time j i) (time j (i + 1)) ω| ≤ delta j ω ∧
    |walshIncrement W h (time j i) (time j (i + 1)) ω| ≤ delta j ω
  variation : ∀ j, ∀ᵐ ω ∂P, (∑ i ∈ range (length j),
    (|2 * diagonal j i ω - crossCell g g (time j i) (time j (i + 1)) ω| + |drift j i ω|)) ≤ L
  freezing : ∀ j, ∀ᵐ ω ∂P, (∑ i ∈ range (length j),
    |drift j i ω - Y (time j i) ω * diagonal j i ω +
      Y (time j i) ω * crossCell g g (time j i) (time j (i + 1)) ω -
      crossCell g h (time j i) (time j (i + 1)) ω - forcing j i ω|) ≤ L * delta j ω

private theorem quadratic_increment_bound {l : ℕ} {L : ℝ} (u m v : ℕ → ℝ)
    (he : ∀ i < l, u i = m i + v i / 2) (hv : ∑ i ∈ range l, |v i| ≤ L) (hL : 0 ≤ L) :
    (∑ i ∈ range l, u i ^ 2) ≤ 2 * (∑ i ∈ range l, m i ^ 2) + L ^ 2 / 2 := by
  have hb (i : ℕ) (hi : i ∈ range l) : |v i| ≤ L :=
    (single_le_sum (fun k _ => abs_nonneg (v k)) hi).trans hv
  calc
    _ ≤ ∑ i ∈ range l, (2 * m i ^ 2 + L * |v i| / 2) := by
      apply sum_le_sum
      intro i hi
      rw [he i (mem_range.mp hi)]
      have hp := mul_le_mul_of_nonneg_right (hb i hi) (abs_nonneg (v i))
      rw [← pow_two, sq_abs] at hp
      nlinarith only [hp, sq_nonneg (m i - v i / 2)]
    _ = 2 * (∑ i ∈ range l, m i ^ 2) + L * (∑ i ∈ range l, |v i|) / 2 := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div, ← mul_sum]
    _ ≤ _ := by
      simpa only [pow_two] using add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv hL) (by norm_num : (0 : ℝ) ≤ 2)) _

omit [IsProbabilityMeasure P] in
private theorem bounded_mul_memLp {a b : Ω → ℝ} {K : ℝ}
    (ha : MemLp a 2 P) (hb : Measurable b) (hB : ∀ ω, |b ω| ≤ K) :
    MemLp (fun ω => b ω * a ω) 2 P :=
  (ha.norm.const_mul K).mono' (hb.aestronglyMeasurable.mul ha.1)
    (ae_of_all _ fun ω => by
      simp only [norm_mul, Real.norm_eq_abs (b ω)]
      exact mul_le_mul_of_nonneg_right (hB ω) (norm_nonneg _))

/-- The scalar reciprocal-factor identity for a localized Walsh gap.
The remaining forcing input is ordinary left-point quadrature of the
off-diagonal and source increments. The noise limits are derived. -/
theorem scalar_identity_of_walsh_mesh (W : WhiteNoise F) (g h : PredictableL2 F)
    {X Y : ℝ → Ω → ℝ} {T K R D L : ℝ}
    (p : LocalizedGapMesh W g h X Y T K R D L)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hlink : h.val =ᵐ[noiseProductMeasure P] fun z => Y z.2.1 z.1 * g.val z)
    (hmod : ∀ j i, i < p.length j → ∀ᵐ z ∂noiseProductMeasure P,
      z.2.1 ∈ Ioc (p.time j i) (p.time j (i + 1)) →
        |Y z.2.1 z.1 - Y (p.time j i) z.1| ≤ p.delta j z.1)
    {I : Ω → ℝ}
    (hforce : ∀ᵐ ω ∂P, Tendsto (fun j => ∑ i ∈ range (p.length j),
      Real.exp (-X (p.time j i) ω) * p.forcing j i ω) atTop (𝓝 (I ω))) :
    ∀ᵐ ω ∂P, Real.exp (-X T ω) * Y T ω = Real.exp (-X 0 ω) * Y 0 ω + I ω := by
  let G (j : ℕ) : Filtration ℕ mΩ := ⟨fun i => F.filtration (p.time j i),
    fun _ _ hij => F.filtration.mono (p.time_mono j hij), fun _ => F.filtration.le _⟩
  let x (j i : ℕ) := X (p.time j i)
  let y (j i : ℕ) := Y (p.time j i)
  let m (j i : ℕ) := walshIncrement W g (p.time j i) (p.time j (i + 1))
  let n (j i : ℕ) := walshIncrement W h (p.time j i) (p.time j (i + 1))
  let a (j i : ℕ) := crossCell g g (p.time j i) (p.time j (i + 1))
  let c (j i : ℕ) := crossCell g h (p.time j i) (p.time j (i + 1))
  let ell := p.diagonal
  let b := p.drift
  let f := p.forcing
  let w (j i : ℕ) (ω : Ω) := Real.exp (-x j i ω)
  let w₂ (j i : ℕ) (ω : Ω) := w j i ω * y j i ω / 2
  have hwm (j i : ℕ) (hi : i < p.length j) : Measurable[G j i] (w j i) :=
    (p.X_meas j i hi.le).neg.exp
  have hw₂m (j i : ℕ) (hi : i < p.length j) : Measurable[G j i] (w₂ j i) :=
    ((hwm j i hi).mul (p.Y_meas j i hi.le)).div_const 2
  have hw (j i : ℕ) (hi : i < p.length j) (ω : Ω) : |w j i ω| ≤ Real.exp K := by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (p.X_bound j i hi.le ω))
  have hw₂ (j i : ℕ) (hi : i < p.length j) (ω : Ω) : |w₂ j i ω| ≤ Real.exp K * K / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hw j i hi ω) (p.Y_bound j i hi.le ω) (abs_nonneg _) (Real.exp_pos _).le)
      (by norm_num)
  have ht₀ (j i : ℕ) : 0 ≤ p.time j i := by rw [← p.time_zero j]; exact p.time_mono j (Nat.zero_le i)
  have hm (j i : ℕ) : Measurable[G j (i + 1)] (m j i) :=
    ((W.walshProcess_martingale g).1 _).measurable.sub
      (((W.walshProcess_martingale g).1 (p.time j i)).measurable.mono
        (F.filtration.mono (p.time_mono j (Nat.le_succ _))) le_rfl)
  have hn (j i : ℕ) : Measurable[G j (i + 1)] (n j i) :=
    ((W.walshProcess_martingale h).1 _).measurable.sub
      (((W.walshProcess_martingale h).1 (p.time j i)).measurable.mono
        (F.filtration.mono (p.time_mono j (Nat.le_succ _))) le_rfl)
  have hM (j i : ℕ) (hi : i < p.length j) : ∀ᵐ ω ∂P, |m j i ω| ≤ R :=
    (p.oscillation j i hi).mono fun ω ho => ho.2.2.1.trans (p.delta_bound j ω).2
  have hca (j i : ℕ) : P[(fun ω => m j i ω ^ 2 - a j i ω) | G j i] =ᵐ[P] 0 := by
    simpa only [pow_two] using condExp_walsh_crossCell_zero W g g (ht₀ j i)
      (p.time_mono j (Nat.le_succ i))
  have hcc (j i : ℕ) : P[(fun ω => m j i ω * n j i ω - c j i ω) | G j i] =ᵐ[P] 0 :=
    condExp_walsh_crossCell_zero W g h (ht₀ j i) (p.time_mono j (Nat.le_succ i))
  let Z₁ (j : ℕ) (ω : Ω) := ∑ i ∈ range (p.length j),
    frozenIncrement W g h (p.time j i) (p.time j (i + 1)) (y j i) (w j i) ω
  let Z₂ (j : ℕ) (ω : Ω) := ∑ i ∈ range (p.length j), w₂ j i ω * (m j i ω ^ 2 - a j i ω)
  let Z₃ (j : ℕ) (ω : Ω) := ∑ i ∈ range (p.length j), w j i ω * (m j i ω * n j i ω - c j i ω)
  have hZ₁ : TendstoInMeasure P Z₁ atTop 0 := by
    apply inMeasure_of_meanSquare ?_
      (frozenWalshSum_tendsto_sq W g h _ hlink y w p.time p.length
        (fun j => ht₀ j 0) p.time_mono (fun j i hi => p.Y_meas j i hi.le) hwm
        (fun j i hi => p.Y_bound j i hi.le) hw p.delta p.delta_measurable p.delta_bound p.delta_limit hmod)
    intro j
    apply memLp_finset_sum
    intro i hi
    have hil := mem_range.mp hi
    exact bounded_mul_memLp ((memLp_increment W h _ _).sub
      (bounded_mul_memLp (memLp_increment W g _ _)
        ((p.Y_meas j i hil.le).mono (F.filtration.le _) le_rfl)
        (p.Y_bound j i hil.le))) ((hwm j i hil).mono (F.filtration.le _) le_rfl) (hw j i hil)
  have hZ₂ : TendstoInMeasure P Z₂ atTop 0 := by
    simpa only [Z₂, pow_two] using (weighted_centered_cross_tendsto G (M := m) (N := m) (A := a)
      (C := a) (w := w₂) hR (by positivity : 0 ≤ Real.exp K * K / 2) hD
      p.maxBudget_nonneg p.maxBudget_limit p.delta_measurable (fun j => ae_of_all _ (p.delta_bound j))
      p.delta_limit p.cell_budget p.total_budget (fun j i _ => hm j i) (fun j i _ => hm j i)
      (fun j i hi => (p.square_meas j i hi).mono (F.filtration.le _) le_rfl)
      p.square_meas hw₂m hM (fun j i hi => (p.oscillation j i hi).mono fun _ ho => ho.2.2.1)
      p.square_bound (fun j i hi => (p.square_bound j i hi).mono fun _ ha => (abs_of_nonneg ha.1).trans_le ha.2)
      (fun j i hi => ae_of_all _ (hw₂ j i hi)) (fun j i _ => hca j i)
      (fun j i _ => by simpa only [pow_two] using hca j i)).2
  have hZ₃ : TendstoInMeasure P Z₃ atTop 0 :=
    (weighted_centered_cross_tendsto G (M := m) (N := n) (A := a) (C := c) (w := w)
      hR (Real.exp_pos _).le hD p.maxBudget_nonneg p.maxBudget_limit p.delta_measurable
      (fun j => ae_of_all _ (p.delta_bound j)) p.delta_limit p.cell_budget p.total_budget
      (fun j i _ => hm j i) (fun j i _ => hn j i)
      (fun j i hi => (p.square_meas j i hi).mono (F.filtration.le _) le_rfl)
      p.cross_meas hwm hM (fun j i hi => (p.oscillation j i hi).mono fun _ ho => ho.2.2.2)
      p.square_bound p.cross_bound (fun j i hi => ae_of_all _ (hw j i hi)) (fun j i _ => hca j i) (fun j i _ => hcc j i)).2
  let E (j : ℕ) := squaredMeshEnergy (m j) (p.length j)
  have he (j : ℕ) : MemLp (E j) 2 P ∧ (∫ ω, E j ω ^ 2 ∂P) ≤ (R ^ 2 + 2 * D) * D :=
    squaredMeshEnergy_second_moment_le (G j) hD (fun i hi => (p.cell_budget j i hi).1)
      (p.total_budget j) (fun i _ => hm j i)
      (fun i hi => (p.square_meas j i hi).mono (F.filtration.le _) le_rfl) (hM j) (p.square_bound j)
      (fun i _ => hca j i)
  let Δ (j i : ℕ) (ω : Ω) := x j (i + 1) ω - x j i ω
  let err (j : ℕ) (ω : Ω) := ∑ i ∈ range (p.length j),
    (Real.exp K * p.delta j ω * ((K * Real.exp (p.delta j ω) + 1) * Δ j i ω ^ 2 +
      (K + 1) * |2 * ell j i ω - a j i ω| + |b j i ω|) +
      Real.exp K * |b j i ω - y j i ω * ell j i ω + y j i ω * a j i ω - c j i ω - f j i ω|)
  let H := K * Real.exp R + 1
  let Ce := 2 * Real.exp K * H
  let Cd := Real.exp K * (H * (L ^ 2 / 2) + (K + 3) * L)
  have hCe : 0 ≤ Ce := by dsimp [Ce, H]; positivity
  have hCd : 0 ≤ Cd := by dsimp [Cd, H]; positivity
  have herrm (j : ℕ) : Measurable (err j) := by
    apply Finset.measurable_sum
    intro i hi
    have hil := mem_range.mp hi
    have hX0 := (p.X_meas j i hil.le).mono (F.filtration.le _) le_rfl
    have hX1 := (p.X_meas j (i + 1) hil).mono (F.filtration.le _) le_rfl
    have hY0 := (p.Y_meas j i hil.le).mono (F.filtration.le _) le_rfl
    have ha0 := (p.square_meas j i hil).mono (F.filtration.le _) le_rfl
    have hc0 := (p.cross_meas j i hil).mono (F.filtration.le _) le_rfl
    have hδ := p.delta_measurable j
    have hell := p.diagonal_meas j i hil
    have hb := p.drift_meas j i hil
    have hf := p.forcing_meas j i hil
    exact ((hδ.const_mul _).mul ((((hδ.exp.const_mul K).add_const 1).mul
      ((hX1.sub hX0).pow_const 2)).add (((hell.const_mul 2).sub ha0).abs.const_mul _)
      |>.add hb.abs)).add (((((hb.sub (hY0.mul hell)).add (hY0.mul ha0)).sub hc0).sub hf).abs.const_mul _)
  have herrb (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ err j ω ∧
      err j ω ≤ Ce * (p.delta j ω * E j ω) + Cd * p.delta j ω := by
    have hinc := (ae_ball_iff (range (p.length j)).finite_toSet.countable).2
      (fun i hi => p.increments j i (mem_range.mp hi))
    filter_upwards [hinc, p.variation j, p.freezing j] with ω hi hv hf
    have hδ := p.delta_bound j ω
    have hδ₀ : 0 ≤ p.delta j ω := hδ.1
    have hq := quadratic_increment_bound (fun i => Δ j i ω) (fun i => m j i ω)
      (fun i => 2 * ell j i ω - a j i ω)
      (fun i hil => by have he := (hi i (mem_range.mpr hil)).1; dsimp [Δ, x, m, ell, a]; linarith)
      ((sum_le_sum (fun i (_ : i ∈ range (p.length j)) =>
        le_add_of_nonneg_right (abs_nonneg (b j i ω)))).trans hv) hL
    have ha' : (∑ i ∈ range (p.length j), |2 * ell j i ω - a j i ω|) ≤ L :=
      (sum_le_sum (fun i (_ : i ∈ range (p.length j)) =>
        le_add_of_nonneg_right (abs_nonneg (b j i ω)))).trans hv
    have hb' : (∑ i ∈ range (p.length j), |b j i ω|) ≤ L :=
      (sum_le_sum (fun i (_ : i ∈ range (p.length j)) =>
        le_add_of_nonneg_left (abs_nonneg (2 * ell j i ω - a j i ω)))).trans hv
    constructor
    · exact sum_nonneg fun i _ => by positivity
    have hh : K * Real.exp (p.delta j ω) + 1 ≤ H :=
      add_le_add_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ.2) hK) _
    calc
      _ = Real.exp K * p.delta j ω * (
          (K * Real.exp (p.delta j ω) + 1) * (∑ i ∈ range (p.length j), Δ j i ω ^ 2) +
          (K + 1) * (∑ i ∈ range (p.length j), |2 * ell j i ω - a j i ω|) +
          ∑ i ∈ range (p.length j), |b j i ω|) +
          Real.exp K * (∑ i ∈ range (p.length j),
            |b j i ω - y j i ω * ell j i ω + y j i ω * a j i ω - c j i ω - f j i ω|) := by
        simp only [err, mul_sum, sum_add_distrib, mul_add, mul_assoc]
      _ ≤ Real.exp K * p.delta j ω * (H * (2 * E j ω + L ^ 2 / 2) + (K + 1) * L + L) +
          Real.exp K * (L * p.delta j ω) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add
              ((mul_le_mul_of_nonneg_right hh (sum_nonneg fun _ _ => sq_nonneg _)).trans
                (mul_le_mul_of_nonneg_left hq (by dsimp [H]; positivity)))
              (mul_le_mul_of_nonneg_left ha' (by positivity))) hb') (by positivity)
        · exact mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
      _ = _ := by dsimp [Ce, Cd]; ring
  have hδ₂ (j : ℕ) : MemLp (p.delta j) 2 P := by
    apply (memLp_const R).mono' (p.delta_measurable j).aestronglyMeasurable
    exact ae_of_all _ fun ω => (Real.norm_of_nonneg (p.delta_bound j ω).1).trans_le (p.delta_bound j ω).2
  have hδlim := integral_sq_bounded_oscillation_tendsto_zero
    (fun j => (hδ₂ j).1)
    (fun j => ae_of_all _ fun ω => (abs_of_nonneg (p.delta_bound j ω).1).trans_le (p.delta_bound j ω).2)
    p.delta_limit
  have hδE := oscillation_times_energy_tendsto_zero hδ₂ (fun j => (he j).1)
    (fun j => ae_of_all _ fun ω => (p.delta_bound j ω).1)
    (fun j => ae_of_all _ (squaredMeshEnergy_nonneg (m j) (p.length j))) (fun j => (he j).2) hδlim
  have hδmean := oscillation_times_energy_tendsto_zero hδ₂
    (fun _ => memLp_const (1 : ℝ))
    (fun j => ae_of_all _ fun ω => (p.delta_bound j ω).1) (fun _ => ae_of_all _ fun _ => zero_le_one)
    (B := 1) (fun _ => by simp) hδlim
  let HErr (j : ℕ) (ω : Ω) := Ce * (p.delta j ω * E j ω) + Cd * p.delta j ω
  have hδEi (j : ℕ) : Integrable (fun ω => p.delta j ω * E j ω) P :=
    (hδ₂ j).integrable_mul (he j).1
  have hδi (j : ℕ) : Integrable (p.delta j) P := (hδ₂ j).integrable (by norm_num)
  have hHEi (j : ℕ) : Integrable (HErr j) P := ((hδEi j).const_mul Ce).add ((hδi j).const_mul Cd)
  have hHElim : Tendsto (fun j => ∫ ω, HErr j ω ∂P) atTop (𝓝 0) := by
    have hEq (j : ℕ) : (∫ ω, HErr j ω ∂P) =
        Ce * (∫ ω, p.delta j ω * E j ω ∂P) + Cd * (∫ ω, p.delta j ω ∂P) := by
      dsimp [HErr]
      rw [integral_add ((hδEi j).const_mul _) ((hδi j).const_mul _), integral_const_mul, integral_const_mul]
    simp_rw [hEq]
    simp only [mul_one] at hδmean
    simpa only [mul_zero, add_zero] using (hδE.const_mul Ce).add (hδmean.const_mul Cd)
  have herri (j : ℕ) : Integrable (err j) P :=
    (hHEi j).mono' (herrm j).aestronglyMeasurable ((herrb j).mono fun ω he =>
      (Real.norm_of_nonneg he.1).trans_le he.2)
  have hErr : TendstoInMeasure P err atTop 0 := by
    apply inMeasure_of_meanAbs herri
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHElim
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    intro j
    exact integral_mono_ae (herri j).abs (hHEi j) ((herrb j).mono fun ω hw =>
      (abs_of_nonneg hw.1).trans_le hw.2)
  obtain ⟨ns, hns, hsub⟩ := common_subsequence hZ₁ hZ₂ hZ₃ hErr
  have hinc := ae_all_iff.2 (fun j => (ae_ball_iff (range (p.length j)).finite_toSet.countable).2
    (fun i hi => p.increments j i (mem_range.mp hi)))
  have hosc := ae_all_iff.2 (fun j => (ae_ball_iff (range (p.length j)).finite_toSet.countable).2
    (fun i hi => p.oscillation j i (mem_range.mp hi)))
  filter_upwards [hsub, hinc, hosc, hforce] with ω hz hi ho hf
  have hnoise (j : ℕ) : (∑ i ∈ range (p.length j),
        innovation (x j i ω) (y j i ω) (m j i ω) (n j i ω) (a j i ω) (c j i ω)) =
      Z₁ j ω + Z₂ j ω - Z₃ j ω := by
    simp only [Z₁, Z₂, Z₃, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [innovation, frozenIncrement, w, w₂, x, y, m, n]
    ring
  apply endpoint_of_reciprocal_partitions (p.length ∘ ns)
    (fun j i => x (ns j) i ω) (fun j i => y (ns j) i ω)
    (fun j i => m (ns j) i ω) (fun j i => n (ns j) i ω)
    (fun j i => a (ns j) i ω) (fun j i => c (ns j) i ω)
    (fun j i => ell (ns j) i ω) (fun j i => b (ns j) i ω)
    (fun j i => f (ns j) i ω) (fun j _ => p.delta (ns j) ω) (K := K)
  · intro j
    simp only [Function.comp_apply, x, y, p.time_zero, p.time_end, and_self]
  · exact fun j i hil => p.X_bound (ns j) i hil ω
  · exact fun j i hil => p.Y_bound (ns j) i hil ω
  · exact fun j i hil => hi (ns j) i (mem_range.mpr hil)
  · exact fun j i hil => ⟨(ho (ns j) i (mem_range.mpr hil)).1,
      (ho (ns j) i (mem_range.mpr hil)).2.1, (ho (ns j) i (mem_range.mpr hil)).2.2.1⟩
  · simp_rw [Function.comp_apply, hnoise]
    simpa only [add_zero, sub_zero] using (hz.1.add hz.2.1).sub hz.2.2.1
  · exact hf.comp hns.tendsto_atTop
  · exact hz.2.2.2

/-- Left-point quadrature of the forcing primitive for an integrable source
and a vanishing oscillation of the reciprocal factor on each cell. -/
theorem forcingQuadrature_tendsto {T : ℝ} {q w : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc 0 T))
    (hwq : IntegrableOn (fun s => w s * q s) (Ioc 0 T))
    (t : ℕ → ℕ → ℝ) (l : ℕ → ℕ)
    (ht : ∀ j, Monotone (t j)) (h₀ : ∀ j, t j 0 = 0) (hT : ∀ j, t j (l j) = T)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hosc : ∀ j i, i < l j → ∀ s ∈ Ioc (t j i) (t j (i + 1)), |w (t j i) - w s| ≤ δ j) :
    Tendsto (fun j => ∑ i ∈ range (l j), w (t j i) * ∫ s in Ioc (t j i) (t j (i + 1)), q s)
      atTop (𝓝 (∫ s in Ioc 0 T, w s * q s)) := by
  have hsub (j i : ℕ) (hi : i < l j) : Ioc (t j i) (t j (i + 1)) ⊆ Ioc 0 T := by
    apply Set.Ioc_subset_Ioc
    · rw [← h₀ j]
      exact ht j (Nat.zero_le i)
    · rw [← hT j]
      exact ht j hi
  have hf {f : ℝ → ℝ} (hi : IntegrableOn f (Ioc 0 T)) (j : ℕ) :
      (∑ i ∈ range (l j), ∫ s in Ioc (t j i) (t j (i + 1)), f s) = ∫ s in Ioc 0 T, f s := by
    have hnon : 0 ≤ T := by
      rw [← hT j, ← h₀ j]
      exact ht j (Nat.zero_le _)
    have hint := intervalIntegral.sum_integral_adjacent_intervals (f := f) (a := t j) (n := l j)
      (fun i hil => (intervalIntegrable_iff_integrableOn_Ioc_of_le (ht j (Nat.le_succ _))).2
        (hi.mono_set (hsub j i hil)))
    rw [h₀ j, hT j, intervalIntegral.integral_of_le hnon] at hint
    simpa only [intervalIntegral.integral_of_le (ht j (Nat.le_succ _))] using hint
  have hs (j : ℕ) :
      |(∑ i ∈ range (l j), w (t j i) * ∫ s in Ioc (t j i) (t j (i + 1)), q s) -
        (∫ s in Ioc 0 T, w s * q s)| ≤ δ j * ∫ s in Ioc 0 T, |q s| := by
    rw [← hf hwq j, ← hf hq.abs j, ← sum_sub_distrib, mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    exact abs_forcing_quadrature_error_le (hq.mono_set (hsub j i (mem_range.mp hi)))
      (hwq.mono_set (hsub j i (mem_range.mp hi))) (hosc j i (mem_range.mp hi))
  apply tendsto_iff_dist_tendsto_zero.2
  have hup : Tendsto (fun j => δ j * ∫ s in Ioc 0 T, |q s|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul_const (∫ s in Ioc 0 T, |q s|)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => dist_nonneg) (by simpa only [Real.dist_eq] using hs)

private theorem pathwise_nonneg_from_dense_identity {ι : Type*} [Fintype ι]
    {T : ℝ} (hT : 0 ≤ T) (grid : ℕ → Icc (0 : ℝ) T) (hgrid : DenseRange grid)
    (X d q : ι → ℝ → ℝ) (rate : ι → ι → ℝ) (v : ι → ℝ)
    (hrate : ∀ i j, 0 ≤ rate i j)
    (hp : ∀ i, ContinuousOn (X i) (Icc 0 T) ∧ ContinuousOn (d i) (Icc 0 T) ∧
      X i 0 = 0 ∧ d i 0 = v i ∧ 0 ≤ v i ∧ (∀ t ∈ Icc 0 T, 0 ≤ q i t) ∧
      IntegrableOn (fun t => Real.exp (-X i t) * q i t) (Ioc 0 T))
    (hend : ∀ i k, Real.exp (-X i (grid k)) * d i (grid k) =
      Real.exp (-X i 0) * d i 0 +
      ∫ t in Ioc 0 (grid k : ℝ), Real.exp (-X i t) * ((∑ j, rate i j * d j t) + q i t)) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ d i t := by
  let E (t : ℝ) (i : ι) := Real.exp (X i t)
  let g₀ (i : ι) (t : ℝ) :=
    Real.exp (-X i t) * ((∑ j, rate i j * d j t) + q i t)
  have hi (i : ι) : IntegrableOn (g₀ i) (Ioc 0 T) := by
    have hc : ContinuousOn (fun t => Real.exp (-X i t) * (∑ j, rate i j * d j t)) (Icc 0 T) :=
      (Real.continuous_exp.comp_continuousOn (hp i).1.neg).mul
        (continuousOn_finset_sum _ fun j _ => continuousOn_const.mul (hp j).2.1)
    have hic : IntegrableOn (fun t => Real.exp (-X i t) * (∑ j, rate i j * d j t))
        (Ioc 0 T) volume := (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    simpa only [g₀, mul_add, Pi.add_apply] using hic.add (hp i).2.2.2.2.2.2
  have hprim (i : ι) : ContinuousOn (fun t => ∫ s in Ioc 0 t, g₀ i s) (Icc 0 T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hi i)) (a := 0) left_mem_uIcc
    rw [uIcc_of_le hT] at hc
    refine hc.congr fun t ht => ?_
    rw [intervalIntegral.integral_of_le ht.1]
  have hident (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) :
      Real.exp (-X i t) * d i t = v i + ∫ r in Ioc 0 t, g₀ i r := by
    let A : Icc (0 : ℝ) T → ℝ := fun t => Real.exp (-X i t) * d i t
    let B : Icc (0 : ℝ) T → ℝ := fun t => v i + ∫ r in Ioc 0 (t : ℝ), g₀ i r
    have hAm : Continuous A := continuousOn_iff_continuous_restrict.1
      ((Real.continuous_exp.comp_continuousOn (hp i).1.neg).mul (hp i).2.1)
    have hBm : Continuous B := continuousOn_iff_continuous_restrict.1
      (continuousOn_const.add (hprim i))
    have hsub : Set.range grid ⊆ {s | A s = B s} := by
      rintro s ⟨k, rfl⟩
      simpa only [A, B, g₀, (hp i).2.2.1, (hp i).2.2.2.1, neg_zero, Real.exp_zero, one_mul]
        using hend i k
    let r : Icc (0 : ℝ) T := ⟨t, ht⟩
    have hmem : r ∈ closure (Set.range grid) := hgrid r
    have hclose : IsClosed {s | A s = B s} := isClosed_eq hAm hBm
    have hr : r ∈ {s | A s = B s} := closure_minimal hsub hclose hmem
    change A r = B r
    exact hr
  have hE (i : ι) : ContinuousOn (fun t => E t i) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (hp i).1
  have hEpos (t : ℝ) (_ : t ∈ Icc 0 T) (i : ι) : 0 < E t i := Real.exp_pos _
  have hQ (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) :
      IntegrableOn (fun s => q i s / E s i) (Ioc 0 t) := by
    have heq (s : ℝ) : q i s / E s i = Real.exp (-X i s) * q i s := by
      rw [show E s i = Real.exp (X i s) from rfl, Real.exp_neg, div_eq_mul_inv, mul_comm]
    simp_rw [heq]
    exact (hp i).2.2.2.2.2.2.mono_set (Ioc_subset_Ioc_right ht.2)
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) :
      d i t = E t i * (v i + ∫ r in Ioc 0 t, ((∑ j, rate i j * d j r) + q i r) / E r i) :=
    variation_of_constants_of_reciprocal
      (x := X i t) (d := d i t) (v := v i) (s := 0) (t := t) (X := X i)
      (q := fun r => (∑ j, rate i j * d j r) + q i r) (hident t ht i)
  exact SelectionFiniteComparison.finite_lattice_nonneg_of_integrating_factor
    (fun t i => d i t) E (fun t i => q i t) rate v hE hEpos
    (fun i => (hp i).2.1) hrate (fun i => (hp i).2.2.2.2.1) (fun t ht i => (hp i).2.2.2.2.2.1 t ht)
    hQ hEq

/-- Finite-lattice comparison for directly represented Walsh coordinates.
The scalar mesh verification is needed on only a countable dense set
of terminal times. Continuity supplies the simultaneous comparison. -/
theorem finite_lattice_nonneg_of_walsh_meshes {ι : Type*} [Fintype ι]
    (W : WhiteNoise F) (g h : ι → PredictableL2 F)
    {T : ℝ} (hT : 0 ≤ T) (grid : ℕ → Icc (0 : ℝ) T) (hgrid : DenseRange grid)
    (X d q : ι → ℝ → Ω → ℝ) (rate : ι → ι → ℝ) (v : ι → Ω → ℝ)
    (K R D L : ι → ℝ)
    (hK : ∀ i, 0 ≤ K i) (hR : ∀ i, 0 ≤ R i) (hD : ∀ i, 0 ≤ D i) (hL : ∀ i, 0 ≤ L i)
    (p : ∀ i k, LocalizedGapMesh W (g i) (h i) (X i) (d i) (grid k) (K i) (R i) (D i) (L i))
    (hrate : ∀ i j, 0 ≤ rate i j)
    (hpaths : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (fun t => X i t ω) (Icc 0 T) ∧
      ContinuousOn (fun t => d i t ω) (Icc 0 T) ∧ X i 0 ω = 0 ∧ d i 0 ω = v i ω ∧
      0 ≤ v i ω ∧ (∀ t ∈ Icc 0 T, 0 ≤ q i t ω) ∧
      IntegrableOn (fun t => Real.exp (-X i t ω) * q i t ω) (Ioc 0 T))
    (hlink : ∀ i, (h i).val =ᵐ[noiseProductMeasure P] fun z => d i z.2.1 z.1 * (g i).val z)
    (hmod : ∀ i k j a, a < (p i k).length j → ∀ᵐ z ∂noiseProductMeasure P,
      z.2.1 ∈ Ioc ((p i k).time j a) ((p i k).time j (a + 1)) →
        |d i z.2.1 z.1 - d i ((p i k).time j a) z.1| ≤ (p i k).delta j z.1)
    (hforce : ∀ i k, ∀ᵐ ω ∂P, Tendsto (fun j => ∑ a ∈ range ((p i k).length j),
      Real.exp (-X i ((p i k).time j a) ω) * (p i k).forcing j a ω) atTop
      (𝓝 (∫ t in Ioc 0 (grid k : ℝ),
        Real.exp (-X i t ω) * ((∑ j, rate i j * d j t ω) + q i t ω)))) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ d i t ω := by
  have he (i : ι) (k : ℕ) : ∀ᵐ ω ∂P, Real.exp (-X i (grid k) ω) * d i (grid k) ω =
      Real.exp (-X i 0 ω) * d i 0 ω +
        ∫ t in Ioc 0 (grid k : ℝ),
          Real.exp (-X i t ω) * ((∑ j, rate i j * d j t ω) + q i t ω) :=
    scalar_identity_of_walsh_mesh W (g i) (h i) (p i k) (hK i) (hR i) (hD i) (hL i)
      (hlink i) (hmod i k) (hforce i k)
  filter_upwards [hpaths, ae_all_iff.2 (fun i => ae_all_iff.2 (he i))] with ω hp hend
  exact pathwise_nonneg_from_dense_identity hT grid hgrid
    (fun i t => X i t ω) (fun i t => d i t ω) (fun i t => q i t ω) rate
    (fun i => v i ω) hrate hp hend

end SBM.SelectionWalshGapComparison

import SBM.WalshMartingale
import SBM.SelectionCenteredBracketMesh

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace SBM.SelectionWalshFrozenGap

open SBM SBM.SelectionCenteredBracketMesh

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

noncomputable def walshIncrement (W : WhiteNoise F) (g : PredictableL2 F) (s t : ℝ) (ω : Ω) : ℝ :=
  W.walshProcess g t ω - W.walshProcess g s ω

private theorem increment_memLp (W : WhiteNoise F) (g : PredictableL2 F) (s t : ℝ) :
    MemLp (walshIncrement W g s t) 2 P := by
  have h (r : ℝ) : MemLp (W.walshProcess g r) 2 P :=
    (memLp_congr_ae (W.walshProcess_ae_eq g r)).2
      (Lp.memLp (W.walshIntegral.integral (g.restrictTime r)))
  exact (h t).sub (h s)

private theorem integrable_bounded_mul {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {w f : A → ℝ} {K : ℝ} (hm : Measurable w) (hb : ∀ x, |w x| ≤ K) (hi : Integrable f μ) :
    Integrable (fun x => w x * f x) μ :=
  hi.bdd_mul' hm.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

omit [IsProbabilityMeasure P] in
private theorem memLp_bounded_mul {w f : Ω → ℝ} {K : ℝ}
    (hm : Measurable w) (hb : ∀ ω, |w ω| ≤ K) (hi : MemLp f 2 P) :
    MemLp (fun ω => w ω * f ω) 2 P :=
  (hi.norm.const_mul K).mono' (hm.aestronglyMeasurable.mul hi.1)
    (ae_of_all _ fun ω => by
      simp only [norm_mul, Real.norm_eq_abs (w ω)]
      exact mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg _))

private theorem integral_mul_condExp_eq {s : ℝ} {w f : Ω → ℝ} {K : ℝ}
    (hm : Measurable[F.filtration s] w) (hb : ∀ ω, |w ω| ≤ K) (hf : Integrable f P) :
    (∫ ω, w ω * f ω ∂P) = ∫ ω, w ω * P[f | F.filtration s] ω ∂P := by
  have hi := integrable_bounded_mul (hm.mono (F.filtration.le _) le_rfl) hb hf
  have he := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hi hf
  exact (integral_condExp (F.filtration.le s)).symm.trans (integral_congr_ae he)

/-- Extend the exact Walsh cross-isometry from past events to bounded signed
past weights. The right-hand side is restricted to the same time cell. -/
theorem weighted_walsh_increment_mul (W : WhiteNoise F) (g h : PredictableL2 F)
    {s t K : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {w : Ω → ℝ} (hm : Measurable[F.filtration s] w) (hb : ∀ ω, |w ω| ≤ K) :
    (∫ ω, w ω * (walshIncrement W g s t ω * walshIncrement W h s t ω) ∂P) =
      ∫ z in (univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ)),
        w z.1 * (g.val z * h.val z) ∂noiseProductMeasure P := by
  let ν := intensity.restrict (Ioc s t ×ˢ (univ : Set ℝ))
  let f (z : Ω × SpaceTime) := g.val z * h.val z
  let Q (ω : Ω) := ∫ p, f (ω, p) ∂ν
  let X (ω : Ω) := walshIncrement W g s t ω * walshIncrement W h s t ω
  have hprod (A : Set Ω) :
      (P.restrict A).prod ν = (noiseProductMeasure P).restrict (A ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))) :=
    Measure.prod_restrict _ _
  have hfi (A : Set Ω) : Integrable f ((P.restrict A).prod ν) := by
    rw [hprod]
    exact (g.squareIntegrable.integrable_mul h.squareIntegrable).integrableOn
  have hQi : Integrable Q P := by
    simpa only [Measure.restrict_univ] using (hfi univ).integral_prod_left
  have hXi : Integrable X P := (increment_memLp W g s t).integrable_mul (increment_memLp W h s t)
  have hset (A : Set Ω) (hA : MeasurableSet[F.filtration s] A) :
      (∫ ω in A, X ω ∂P) = ∫ ω in A, Q ω ∂P := by
    have hS : futureEvent A s ∩ timeCut Ω t = A ×ˢ (Ioc s t ×ˢ (univ : Set ℝ)) := by
      ext z
      simp only [futureEvent, timeCut, mem_inter_iff, mem_prod, mem_univ, Set.mem_Ioi, Set.mem_Ioc, and_true,
        true_and]
      constructor
      · rintro ⟨⟨hω, hr⟩, _, ht⟩
        exact ⟨hω, hr, ht⟩
      · rintro ⟨hω, hr, ht⟩
        exact ⟨⟨hω, hr⟩, hs.trans_lt hr, ht⟩
    change (∫ ω in A, X ω ∂P) = ∫ ω in A, Q ω ∂P
    rw [show (∫ ω in A, X ω ∂P) =
        ∫ z in futureEvent A s ∩ timeCut Ω t, f z ∂noiseProductMeasure P from
          W.setIntegral_mul_walsh_increment g h A hs hst hA, hS, ← hprod A,
      integral_prod _ (hfi A)]
  have he : P[Q | F.filtration s] =ᵐ[P] P[X | F.filtration s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (F.filtration.le s) hXi
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro A hA _
    rw [setIntegral_condExp (F.filtration.le s) hQi hA, hset A hA]
  have hw' := (hm.mono (F.filtration.le _) le_rfl).comp
    (measurable_fst : Measurable (fun z : Ω × SpaceTime => z.1))
  have hwi : Integrable (fun z => w z.1 * f z) ((P.restrict univ).prod ν) :=
    integrable_bounded_mul hw' (fun z => hb z.1) (hfi univ)
  calc
    _ = ∫ ω, w ω * P[X | F.filtration s] ω ∂P := integral_mul_condExp_eq hm hb hXi
    _ = ∫ ω, w ω * P[Q | F.filtration s] ω ∂P := integral_congr_ae
      (he.mono fun ω hω => congrArg (w ω * ·) hω.symm)
    _ = ∫ ω, w ω * Q ω ∂P := (integral_mul_condExp_eq hm hb hQi).symm
    _ = _ := by
      rw [← hprod univ, integral_prod _ hwi, Measure.restrict_univ]
      simp only [Q, integral_const_mul]


/-- The weighted difference between a gap increment and its left-point
frozen noise term. -/
noncomputable def frozenIncrement (W : WhiteNoise F) (g h : PredictableL2 F) (s t : ℝ)
    (u w : Ω → ℝ) (ω : Ω) : ℝ :=
  w ω * (walshIncrement W h s t ω - u ω * walshIncrement W g s t ω)

private theorem frozen_memLp (W : WhiteNoise F) (g h : PredictableL2 F) (s t : ℝ)
    {u w : Ω → ℝ} {U K : ℝ} (hum : Measurable u) (hwm : Measurable w)
    (hu : ∀ ω, |u ω| ≤ U) (hw : ∀ ω, |w ω| ≤ K) :
    MemLp (frozenIncrement W g h s t u w) 2 P :=
  memLp_bounded_mul hwm hw ((increment_memLp W h s t).sub
    (memLp_bounded_mul hum hu (increment_memLp W g s t)))

/-- Exact isometry for the frozen discrepancy on one cell. The energy
is that of the weighted predictable integrand error on this cell. -/
theorem integral_sq_frozenIncrement (W : WhiteNoise F) (g h : PredictableL2 F)
    {s t U K : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {u w : Ω → ℝ} (hum : Measurable[F.filtration s] u) (hwm : Measurable[F.filtration s] w)
    (hu : ∀ ω, |u ω| ≤ U) (hw : ∀ ω, |w ω| ≤ K) :
    (∫ ω, frozenIncrement W g h s t u w ω ^ 2 ∂P) =
      ∫ z in (univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ)),
        (w z.1 * (h.val z - u z.1 * g.val z)) ^ 2 ∂noiseProductMeasure P := by
  let a (ω : Ω) := w ω ^ 2
  let b (ω : Ω) := 2 * w ω ^ 2 * u ω
  let c (ω : Ω) := w ω ^ 2 * u ω ^ 2
  let M := walshIncrement W g s t
  let N := walshIncrement W h s t
  let J := (univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))
  have ha (ω : Ω) : |a ω| ≤ K ^ 2 := by
    dsimp [a]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (w ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw ω) 2
  have hb (ω : Ω) : |b ω| ≤ 2 * K ^ 2 * U := by
    dsimp only [b]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha ω) (by norm_num)) (hu ω)
      (abs_nonneg _) (by positivity)
  have hc (ω : Ω) : |c ω| ≤ K ^ 2 * U ^ 2 := by
    dsimp only [c]
    rw [abs_mul, abs_of_nonneg (sq_nonneg (u ω)), ← sq_abs (u ω)]
    exact mul_le_mul (ha ω) (pow_le_pow_left₀ (abs_nonneg _) (hu ω) 2)
      (sq_nonneg _) (sq_nonneg _)
  have ham : Measurable[F.filtration s] a := hwm.pow_const 2
  have hbm : Measurable[F.filtration s] b := (ham.const_mul 2).mul hum
  have hcm : Measurable[F.filtration s] c := ham.mul (hum.pow_const 2)
  have hai := integrable_bounded_mul (ham.mono (F.filtration.le _) le_rfl) ha
    ((increment_memLp W h s t).integrable_mul (increment_memLp W h s t))
  have hbi := integrable_bounded_mul (hbm.mono (F.filtration.le _) le_rfl) hb
    ((increment_memLp W h s t).integrable_mul (increment_memLp W g s t))
  have hci := integrable_bounded_mul (hcm.mono (F.filtration.le _) le_rfl) hc
    ((increment_memLp W g s t).integrable_mul (increment_memLp W g s t))
  have hA : IntegrableOn (fun z => a z.1 * (h.val z * h.val z)) J (noiseProductMeasure P) :=
    (integrable_bounded_mul ((ham.mono (F.filtration.le _) le_rfl).comp measurable_fst)
      (fun z => ha z.1) (h.squareIntegrable.integrable_mul h.squareIntegrable)).integrableOn
  have hB : IntegrableOn (fun z => b z.1 * (h.val z * g.val z)) J (noiseProductMeasure P) :=
    (integrable_bounded_mul ((hbm.mono (F.filtration.le _) le_rfl).comp measurable_fst)
      (fun z => hb z.1) (h.squareIntegrable.integrable_mul g.squareIntegrable)).integrableOn
  have hC : IntegrableOn (fun z => c z.1 * (g.val z * g.val z)) J (noiseProductMeasure P) :=
    (integrable_bounded_mul ((hcm.mono (F.filtration.le _) le_rfl).comp measurable_fst)
      (fun z => hc z.1) (g.squareIntegrable.integrable_mul g.squareIntegrable)).integrableOn
  have hleft (ω : Ω) : frozenIncrement W g h s t u w ω ^ 2 =
      a ω * (N ω * N ω) - b ω * (N ω * M ω) + c ω * (M ω * M ω) := by
    dsimp [frozenIncrement, a, b, c, N, M]; ring
  have hright (z : Ω × SpaceTime) : (w z.1 * (h.val z - u z.1 * g.val z)) ^ 2 =
      a z.1 * (h.val z * h.val z) - b z.1 * (h.val z * g.val z) + c z.1 * (g.val z * g.val z) := by
    dsimp [a, b, c]; ring
  simp_rw [hleft, hright]
  have e₁ := integral_add (hai.sub hbi) hci
  have e₂ := integral_add (hA.sub hB) hC
  simp only [Pi.sub_apply, Pi.mul_apply] at e₁ e₂
  have e₃ := integral_sub hai hbi
  simp only [Pi.mul_apply] at e₃
  rw [e₁, e₂, e₃, integral_sub hA hB]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (weighted_walsh_increment_mul W h h hs hst ham ha)
      (weighted_walsh_increment_mul W h g hs hst hbm hb))
    (weighted_walsh_increment_mul W g g hs hst hcm hc)


/-- A bounded left-measurable scalar multiplier can be taken out of
a Walsh increment when the product identity holds on the time cell.
In particular this identifies one simple Brownian-mode integral step. -/
theorem walshIncrement_of_frozen_multiplier (W : WhiteNoise F) (g h : PredictableL2 F)
    {s t U : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {u : Ω → ℝ} (hum : Measurable[F.filtration s] u) (hu : ∀ ω, |u ω| ≤ U)
    (hcell : ∀ᵐ z ∂noiseProductMeasure P,
      z.2.1 ∈ Ioc s t → h.val z = u z.1 * g.val z) :
    walshIncrement W h s t =ᵐ[P] u * walshIncrement W g s t := by
  let Z := frozenIncrement W g h s t u (fun _ => 1)
  have hZ : MemLp Z 2 P :=
    frozen_memLp W g h s t (K := 1) (hum.mono (F.filtration.le _) le_rfl)
      measurable_const hu (fun _ => by norm_num)
  have hi : (∫ ω, Z ω ^ 2 ∂P) = 0 := by
    rw [integral_sq_frozenIncrement W g h hs hst hum measurable_const hu
      (K := 1) (fun _ => by norm_num)]
    have hJ : MeasurableSet ((univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))) :=
      MeasurableSet.univ.prod (measurableSet_Ioc.prod MeasurableSet.univ)
    suffices he : (fun z : Ω × SpaceTime => ((fun _ : Ω => 1) z.1 *
        (h.val z - u z.1 * g.val z)) ^ 2) =ᵐ[
          (noiseProductMeasure P).restrict (univ ×ˢ (Ioc s t ×ˢ univ))] (fun _ => 0) by
      rw [integral_congr_ae he, integral_zero]
    filter_upwards [ae_restrict_mem hJ, hcell.filter_mono (ae_mono Measure.restrict_le_self)]
      with z hz he
    simp [he hz.2.1]
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq hZ.1).1 hZ)).1 hi
  filter_upwards [hz] with ω hω
  change Z ω ^ 2 = 0 at hω
  have he : Z ω = 0 := pow_eq_zero hω
  exact sub_eq_zero.mp (by simpa [Z, frozenIncrement, Pi.mul_apply] using he)

omit [IsProbabilityMeasure P] in
private theorem measurable_future_weight {s : ℝ} (hs : 0 ≤ s) {w : Ω → ℝ}
    (hw : Measurable[F.filtration s] w) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => if s < z.2.1 then w z.1 else 0) := by
  intro V hV
  let A := w ⁻¹' V
  have hA : MeasurableSet[F.filtration s] A := hw hV
  have hp := F.predictable_futureEvent A s hs hA
  have hU := F.predictable_futureEvent univ s hs MeasurableSet.univ
  by_cases h0 : (0 : ℝ) ∈ V
  · convert hp.union hU.compl using 1
    ext z
    by_cases hz : s < z.2.1 <;> simp [futureEvent, A, hz, h0]
  · convert hp using 1
    ext z
    by_cases hz : s < z.2.1 <;> simp [futureEvent, A, hz, h0]

omit [IsProbabilityMeasure P] in
/-- The cell energy in the frozen-increment isometry comes from a
predictable integrand, including the two left-point random weights. -/
theorem measurable_frozenIntegrand (g h : PredictableL2 F) {s t : ℝ}
    (hs : 0 ≤ s) {u w : Ω → ℝ}
    (hum : Measurable[F.filtration s] u) (hwm : Measurable[F.filtration s] w) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime =>
      if z.2.1 ∈ Ioc s t then w z.1 * (h.val z - u z.1 * g.val z) else 0) := by
  have hm := (measurable_future_weight hs hwm).mul
    (h.predictable.sub ((measurable_future_weight hs hum).mul g.predictable))
  have hcut := hm.indicator (F.predictable_timeCut t)
  convert hcut using 1
  funext z
  by_cases h₁ : s < z.2.1
  · have hp : 0 < z.2.1 := hs.trans_lt h₁
    by_cases h₂ : z.2.1 ≤ t <;> simp [timeCut, h₁, h₂, Set.indicator, hp]
  · by_cases h₂ : z.2.1 ≤ t <;> simp [timeCut, h₁, h₂, Set.indicator]

/-- The weighted sum of first-order discrepancies tends to zero in
mean square. The shared integrand is fixed across the time partitions,
and the error from freezing the adapted gap on each cell is dominated
by a bounded stopped-path modulus. -/
theorem frozenWalshSum_tendsto_sq (W : WhiteNoise F) (g h : PredictableL2 F)
    (d : Ω × SpaceTime → ℝ)
    (hlink : h.val =ᵐ[noiseProductMeasure P] fun z => d z * g.val z)
    {U K R : ℝ} (u w : ℕ → ℕ → Ω → ℝ) (t : ℕ → ℕ → ℝ) (l : ℕ → ℕ)
    (ht₀ : ∀ j, 0 ≤ t j 0) (ht : ∀ j, Monotone (t j))
    (hum : ∀ j i, i < l j → Measurable[F.filtration (t j i)] (u j i))
    (hwm : ∀ j i, i < l j → Measurable[F.filtration (t j i)] (w j i))
    (hu : ∀ j i, i < l j → ∀ ω, |u j i ω| ≤ U)
    (hw : ∀ j i, i < l j → ∀ ω, |w j i ω| ≤ K)
    (δ : ℕ → Ω → ℝ) (hδm : ∀ j, Measurable (δ j))
    (hδ : ∀ j ω, δ j ω ∈ Icc 0 R)
    (hδlim : ∀ᵐ ω ∂P, Tendsto (fun j => δ j ω) atTop (𝓝 0))
    (hmod : ∀ j i, i < l j → ∀ᵐ z ∂noiseProductMeasure P,
      z.2.1 ∈ Ioc (t j i) (t j (i + 1)) → |d z - u j i z.1| ≤ δ j z.1) :
    Tendsto (fun j => ∫ ω,
      (∑ i ∈ range (l j), frozenIncrement W g h (t j i) (t j (i + 1)) (u j i) (w j i) ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let B (j : ℕ) (z : Ω × SpaceTime) := K ^ 2 * δ j z.1 ^ 2 * g.val z ^ 2
  have hBm (j : ℕ) : Measurable (B j) := by
    exact (((hδm j).comp measurable_fst).pow_const 2 |>.const_mul (K ^ 2)).mul
      ((g.predictable.mono F.predictable_le le_rfl).pow_const 2)
  have hBb (j : ℕ) (z : Ω × SpaceTime) : B j z ≤ K ^ 2 * R ^ 2 * g.val z ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hδ j z.1).1 (hδ j z.1).2 2) (sq_nonneg _)) (sq_nonneg _)
  have hBi (j : ℕ) : Integrable (B j) (noiseProductMeasure P) := by
    apply (g.squareIntegrable.integrable_sq.const_mul (K ^ 2 * R ^ 2)).mono'
      (hBm j).aestronglyMeasurable
    exact ae_of_all _ fun z => (Real.norm_of_nonneg (by dsimp [B]; positivity)).trans_le (hBb j z)
  have hδprod : ∀ᵐ z ∂noiseProductMeasure P, Tendsto (fun j => δ j z.1) atTop (𝓝 0) := by
    change ∀ᵐ z ∂P.prod intensity, _
    exact (Measure.quasiMeasurePreserving_fst (μ := P) (ν := intensity)).ae hδlim
  have hlim : Tendsto (fun j => ∫ z, B j z ∂noiseProductMeasure P) atTop (𝓝 0) := by
    have hlim' := tendsto_integral_filter_of_dominated_convergence
      (fun z => K ^ 2 * R ^ 2 * g.val z ^ 2)
      (Eventually.of_forall fun j => (hBm j).aestronglyMeasurable)
      (Eventually.of_forall fun j => ae_of_all _ fun z =>
        (Real.norm_of_nonneg (by dsimp [B]; positivity)).trans_le (hBb j z))
      (g.squareIntegrable.integrable_sq.const_mul (K ^ 2 * R ^ 2))
      (hδprod.mono fun z hz => by simpa [B] using ((hz.pow 2).const_mul (K ^ 2)).mul_const (g.val z ^ 2))
    simpa using hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro j
  let G : Filtration ℕ mΩ := ⟨fun i => F.filtration (t j i), fun _ _ hi =>
    F.filtration.mono (ht j hi), fun _ => F.filtration.le _⟩
  let Z (i : ℕ) := frozenIncrement W g h (t j i) (t j (i + 1)) (u j i) (w j i)
  let J (i : ℕ) := (univ : Set Ω) ×ˢ (Ioc (t j i) (t j (i + 1)) ×ˢ (univ : Set ℝ))
  have hZi (i : ℕ) (hi : i < l j) : MemLp (Z i) 2 P :=
    frozen_memLp W g h _ _ ((hum j i hi).mono (F.filtration.le _) le_rfl)
      ((hwm j i hi).mono (F.filtration.le _) le_rfl) (hu j i hi) (hw j i hi)
  have hs (i : ℕ) (g' : PredictableL2 F) : StronglyMeasurable[G (i + 1)]
      (walshIncrement W g' (t j i) (t j (i + 1))) :=
    ((W.walshProcess_martingale g').1 _).sub
      (((W.walshProcess_martingale g').1 _).mono (F.filtration.mono (ht j (Nat.le_succ _))))
  have hZm (i : ℕ) (hi : i < l j) : StronglyMeasurable[G (i + 1)] (Z i) :=
    ((hwm j i hi).stronglyMeasurable.mono (G.mono (Nat.le_succ _))).mul
      ((hs i h).sub (((hum j i hi).stronglyMeasurable.mono (G.mono (Nat.le_succ _))).mul (hs i g)))
  have hcenter (i : ℕ) (g' : PredictableL2 F) :
      P[walshIncrement W g' (t j i) (t j (i + 1)) | G i] =ᵐ[P] 0 := by
    have hm := W.walshProcess_martingale g'
    have he := condExp_sub (hm.integrable (t j (i + 1))) (hm.integrable (t j i)) (G i)
    filter_upwards [he, hm.condExp_ae_eq (ht j (Nat.le_succ i)),
      hm.condExp_ae_eq (le_refl (t j i))] with ω h₁ h₂ h₃
    change P[W.walshProcess g' (t j (i + 1)) | G i] ω =
      W.walshProcess g' (t j i) ω at h₂
    change P[W.walshProcess g' (t j i) | G i] ω = W.walshProcess g' (t j i) ω at h₃
    exact h₁.trans (by rw [Pi.sub_apply, h₂, h₃, sub_self, Pi.zero_apply])
  have hZc (i : ℕ) (hi : i < l j) : P[Z i | G i] =ᵐ[P] 0 := by
    let M := walshIncrement W g (t j i) (t j (i + 1))
    let N := walshIncrement W h (t j i) (t j (i + 1))
    have hMi := (increment_memLp W g (t j i) (t j (i + 1))).integrable (by norm_num)
    have hNi := (increment_memLp W h (t j i) (t j (i + 1))).integrable (by norm_num)
    have hui : Integrable (u j i * M) P :=
      integrable_bounded_mul ((hum j i hi).mono (F.filtration.le _) le_rfl) (hu j i hi) hMi
    have huE := condExp_mul_of_stronglyMeasurable_left (hum j i hi).stronglyMeasurable hui hMi
    have hsub := condExp_sub hNi hui (G i)
    have hwE := condExp_mul_of_stronglyMeasurable_left (hwm j i hi).stronglyMeasurable
      ((hZi i hi).integrable (by norm_num)) (hNi.sub hui)
    filter_upwards [hcenter i g, hcenter i h, huE, hsub, hwE] with ω hM hN hU hS hW
    change P[M | G i] ω = 0 at hM
    change P[N | G i] ω = 0 at hN
    change P[Z i | G i] ω = 0
    change P[u j i * M | G i] ω = (u j i * P[M | G i]) ω at hU
    change P[N - u j i * M | G i] ω =
      (P[N | G i] - P[u j i * M | G i]) ω at hS
    change P[Z i | G i] ω = (w j i * P[N - u j i * M | G i]) ω at hW
    rw [hW, Pi.mul_apply, hS, Pi.sub_apply, hN, hU, Pi.mul_apply, hM, mul_zero, sub_zero, mul_zero]
  change (∫ ω, (∑ i ∈ range (l j), Z i ω) ^ 2 ∂P) ≤ _
  rw [integral_sq_sum_centered G hZm hZi hZc]
  have hcell (i : ℕ) (hi : i < l j) : (∫ ω, Z i ω ^ 2 ∂P) ≤ ∫ z in J i, B j z ∂noiseProductMeasure P := by
    rw [integral_sq_frozenIncrement W g h
      ((ht₀ j).trans (ht j (Nat.zero_le i))) (ht j (Nat.le_succ i)) (hum j i hi) (hwm j i hi)
      (hu j i hi) (hw j i hi)]
    let μ := (noiseProductMeasure P).restrict (J i)
    have hjm : MeasurableSet (J i) := MeasurableSet.univ.prod (measurableSet_Ioc.prod MeasurableSet.univ)
    have hbnd : ∀ᵐ z ∂μ, (w j i z.1 * (h.val z - u j i z.1 * g.val z)) ^ 2 ≤ B j z := by
      filter_upwards [ae_restrict_mem hjm, hlink.filter_mono (ae_mono Measure.restrict_le_self),
        (hmod j i hi).filter_mono (ae_mono Measure.restrict_le_self)] with z hz he hz'
      have hδ₂ := pow_le_pow_left₀ (abs_nonneg _) (hz' hz.2.1) 2
      have hw₂ := pow_le_pow_left₀ (abs_nonneg _) (hw j i hi z.1) 2
      rw [he, ← sub_mul, mul_pow, mul_pow, ← mul_assoc, ← sq_abs (w j i z.1), ← sq_abs (d z - u j i z.1)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hw₂ hδ₂ (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hI : Integrable (fun z => (w j i z.1 * (h.val z - u j i z.1 * g.val z)) ^ 2) μ := by
      have hup := ((hum j i hi).mono (F.filtration.le _) le_rfl).comp
        (measurable_fst : Measurable (fun z : Ω × SpaceTime => z.1))
      have hwp := ((hwm j i hi).mono (F.filtration.le _) le_rfl).comp
        (measurable_fst : Measurable (fun z : Ω × SpaceTime => z.1))
      have hf := (hwp.mul ((h.predictable.mono F.predictable_le le_rfl).sub
        (hup.mul (g.predictable.mono F.predictable_le le_rfl)))).pow_const (2 : ℕ)
      apply (hBi j).integrableOn.mono' hf.aestronglyMeasurable
      exact hbnd.mono fun z hz => (Real.norm_of_nonneg (sq_nonneg _)).trans_le hz
    exact integral_mono_ae hI (hBi j).integrableOn hbnd
  refine (sum_le_sum fun i hi => hcell i (mem_range.mp hi)).trans ?_
  have hJm (i : ℕ) : MeasurableSet (J i) :=
    MeasurableSet.univ.prod (measurableSet_Ioc.prod MeasurableSet.univ)
  have hdisj : (↑(Finset.range (l j)) : Set ℕ).PairwiseDisjoint J := by
    intro i hi k hk hik
    apply Set.disjoint_left.mpr
    intro z hzi hzk
    rcases lt_or_gt_of_ne hik with h | h
    · exact (not_lt_of_ge (hzi.2.1.2.trans (ht j (Nat.succ_le_of_lt h)))) hzk.2.1.1
    · exact (not_lt_of_ge (hzk.2.1.2.trans (ht j (Nat.succ_le_of_lt h)))) hzi.2.1.1
  rw [← integral_biUnion_finset (range (l j)) (fun i _ => hJm i) hdisj (fun _ _ => (hBi j).integrableOn)]
  exact setIntegral_le_integral (hBi j) (ae_of_all _ fun z => by dsimp [B]; positivity)


end SBM.SelectionWalshFrozenGap

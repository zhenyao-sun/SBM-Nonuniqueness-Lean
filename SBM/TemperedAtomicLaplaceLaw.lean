import SBM.FinitePointBackwardPairingLimit
import SBM.TemperedConditionalLaplaceLaw
import SBM.PointSourceMild

open MeasureTheory ProbabilityTheory Set Filter Topology
open SBM.SelectionFinitePointMild SBM.SelectionLimit

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

private noncomputable def positiveSpatialPairing (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) (t : ℝ) (ψ : ℝ → ℝ) (q : TemperedLimitSample μ) : ℝ :=
  ∫ x, ψ x * max 0 ((temperedJointField j q).testedValue t x)

private theorem measurable_positiveSpatialPairing (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable[(temperedLimitBasis μ).filtration t] (positiveSpatialPairing μ j t ψ) := by
  let Ω := TemperedLimitSample μ
  let m : MeasurableSpace Ω := (temperedLimitBasis μ).filtration t
  let H (x : ℝ) (q : Ω) := max 0 ((temperedJointField j q).testedValue t x)
  have hm (x : ℝ) : Measurable[m] (H x) :=
    measurable_const.max (measurable_temperedLimit_observations μ t (.inl (j, ⟨t, ht, le_rfl⟩, x)))
  have hc (q : Ω) : Continuous (fun x => H x q) :=
    continuous_const.max (TemperedPathSpace.continuous_testedValue.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  letI : MeasurableSpace Ω := m
  have h : Measurable (fun z : Ω × ℝ => ψ z.2 * H z.2 z.1) :=
    (hψ.comp measurable_snd).mul
      ((measurable_uncurry_of_continuous_of_measurable hc hm).comp measurable_swap)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem positiveSpatialPairing_nonneg (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) (t : ℝ) {ψ : ℝ → ℝ} (hψ : ∀ x, 0 ≤ ψ x) (q : TemperedLimitSample μ) :
    0 ≤ positiveSpatialPairing μ j t ψ q :=
  integral_nonneg fun x => mul_nonneg (hψ x) (le_max_left _ _)

private theorem exists_testedValue_growth (u : TemperedPathSpace) {t : ℝ} (ht : 0 ≤ t) :
    ∃ B ≥ (0 : ℝ), ∀ x, |u.testedValue t x| ≤ B * Real.exp (|x| / 2) := by
  obtain ⟨B, hB, hb⟩ := u.uniformGrowth_toSurface.bound t
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨B, hB, fun x => ?_⟩
  have hh := hb u.toSurface (mem_singleton _) (⟨t, ht⟩, x) le_rfl
  have he : u.testedValue t x = u.toSurface (⟨t, ht⟩, x) := by
    simpa only [TemperedPathSpace.testedValue] using u.toSurface.asPath_of_nonneg ht x
  change Real.exp (-(1 / 2 : ℝ) * |x|) * |u.toSurface (⟨t, ht⟩, x)| ≤ B at hh
  rw [← he] at hh
  have h := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg ((1 / 2 : ℝ) * |x|))
  rw [mul_right_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul,
    show (1 / 2 : ℝ) * |x| = |x| / 2 by ring] at h
  exact h

private theorem testedValue_profile_bound (u : TemperedPathSpace) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (range fun x => Real.exp (-|x|) * |u.testedValue t x|) := by
  obtain ⟨B, hB, hb⟩ := exists_testedValue_growth u ht
  refine ⟨B, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine (mul_le_mul_of_nonneg_left (hb x) (Real.exp_nonneg _)).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x]))

set_option maxHeartbeats 1500000 in
/-- The actual tent limit has the conditional log-Laplace transform
for any finite nonnegative atomic terminal measure and every positive lag. -/
theorem HasTentPointwiseMildEquations.tentLimit_conditionalLaplace_atomic
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {ι : Type*} [Fintype ι] {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {u : ℝ × ℝ → ℝ} (hu : IsFinitePointLimit m z u)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T) :
    μ.completion[(fun q => Real.exp (-(∑ i, m i * tentLimitField μ j q T (z i)))) |
      (temperedLimitBasis μ).filtration s] =ᵐ[μ.completion]
      fun q => Real.exp (-(∫ x, u (T - s, x) * tentLimitField μ j q s x)) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let Ω := TemperedLimitSample μ
  let F := (temperedLimitBasis μ).filtration
  have hT := hs.trans hsT.le
  have hr := sub_pos.mpr hsT
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU using fun n => exists_isRegularizedFinitePoints (m := m) (z := z) hm (hε n)
  let A (n : ℕ) (q : Ω) := Real.exp (-positiveSpatialPairing μ j T (finiteHeat m z (ε n)) q)
  let B (n : ℕ) (q : Ω) := Real.exp (-positiveSpatialPairing μ j s (fun x => U n (T - s, x)) q)
  let a (q : Ω) := Real.exp (-(∑ i, m i * tentLimitField μ j q T (z i)))
  let b (q : Ω) := Real.exp (-positiveSpatialPairing μ j s (fun x => u (T - s, x)) q)
  have hAm (n : ℕ) : Measurable[F T] (A n) :=
    ((measurable_positiveSpatialPairing μ j hT (finiteHeat_measurable m z (hε n))).neg).exp
  have hBm (n : ℕ) : Measurable[F s] (B n) :=
    ((measurable_positiveSpatialPairing μ j hs ((hU n).1.comp
      (measurable_const.prodMk measurable_id))).neg).exp
  have hbm : Measurable[F s] b :=
    ((measurable_positiveSpatialPairing μ j hs (hu.1.comp
      (measurable_const.prodMk measurable_id))).neg).exp
  have hAb (n : ℕ) (q : Ω) : ‖A n q‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    exact positiveSpatialPairing_nonneg μ j T (finiteHeat_nonneg hm _) q
  have hBb (n : ℕ) (q : Ω) : ‖B n q‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    exact positiveSpatialPairing_nonneg μ j s (fun x => ((hU n).2 _ hr.le x).1) q
  have hbb (q : Ω) : ‖b q‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    exact positiveSpatialPairing_nonneg μ j s (fun x => (hu.2.1 _ hr x).1) q
  have hAi (n : ℕ) : Integrable (A n) μ.completion :=
    (integrable_const (1 : ℝ)).mono' ((hAm n).mono (F.le T) le_rfl).aestronglyMeasurable (ae_of_all _ (hAb n))
  have hBi (n : ℕ) : Integrable (B n) μ.completion :=
    (integrable_const (1 : ℝ)).mono' ((hBm n).mono (F.le s) le_rfl).aestronglyMeasurable (ae_of_all _ (hBb n))
  have hbi : Integrable b μ.completion :=
    (integrable_const (1 : ℝ)).mono' (hbm.mono (F.le s) le_rfl).aestronglyMeasurable (ae_of_all _ hbb)
  have hValues : ∀ᵐ q : Ω ∂μ.completion, ∀ t, 0 ≤ t → ∀ x,
      max 0 ((temperedJointField j q).testedValue t x) = tentLimitField μ j q t x := by
    filter_upwards [hNonneg, ae_tentLimitField_eq μ j hInit] with q hn he
    exact fun t ht x => (max_eq_right (hn t ht x)).trans (he t ht x).symm
  have hEq (n : ℕ) : μ.completion[A n | F s] =ᵐ[μ.completion] μ.completion[B n | F s] := by
    obtain ⟨M, C, hC, hTest, hEnv⟩ := IsRegularizedFinitePoints.backward_test hm (hε n) (hU n) hT
    have h := hMild.tentLimit_conditionalLaplace_of_backward_absorption j hInit hNonneg
      hTest hT hC hEnv s ⟨hs, hsT.le⟩
    have hL : A n =ᵐ[μ.completion] fun q => Real.exp (-(∫ x,
        finiteHeat m z (ε n) x * tentLimitField μ j q T x)) := by
      filter_upwards [hValues] with q hq
      simp only [A, positiveSpatialPairing, hq T hT]
    have hR : B n =ᵐ[μ.completion] fun q => Real.exp (-(∫ x,
        backwardAbsorptionTest T (U n) (s, x) * tentLimitField μ j q s x)) := by
      filter_upwards [hValues] with q hq
      simp only [B, positiveSpatialPairing, backwardAbsorptionTest, hq s hs]
    rw [condExp_of_stronglyMeasurable (F.le s) (hBm n).stronglyMeasurable (hBi n)]
    exact (condExp_congr_ae hL).trans (h.trans hR.symm)
  have hALim : ∀ᵐ q : Ω ∂μ.completion, Tendsto (fun n => A n q) atTop (𝓝 (a q)) := by
    filter_upwards [hValues, hNonneg] with q hq hq₀
    let v := temperedJointField j q
    have hv : Continuous (v.testedValue T) :=
      TemperedPathSpace.continuous_testedValue.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    let w := weightedProfile (v.testedValue T) hv (testedValue_profile_bound v hT)
    have he (x : ℝ) : fieldValue w x = v.testedValue T x :=
      fieldValue_weightedProfile _ _ _ (hq₀ T hT) x
    have hh := Real.continuous_exp.continuousAt.tendsto.comp
      (finiteHeat_pairing_tendsto_atoms m z hε hε₀ w).neg
    simp only [he] at hh
    simpa only [A, a, positiveSpatialPairing, max_eq_right (hq₀ T hT _), hq T hT,
      show ∀ x, tentLimitField μ j q T x = v.testedValue T x from fun x =>
        (hq T hT x).symm.trans (max_eq_right (hq₀ T hT x))] using hh
  have hBLim : ∀ᵐ q : Ω ∂μ.completion, Tendsto (fun n => B n q) atTop (𝓝 (b q)) := by
    exact ae_of_all _ fun q => by
      let v := temperedJointField j q
      have hv : Continuous (fun x => max 0 (v.testedValue s x)) :=
        continuous_const.max (TemperedPathSpace.continuous_testedValue.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      obtain ⟨C, _, hc⟩ := exists_testedValue_growth v hs
      have hBound (x : ℝ) : |max 0 (v.testedValue s x)| ≤ C * Real.exp (|x| / 2) :=
        (abs_of_nonneg (le_max_left _ _)).le.trans ((max_le (abs_nonneg _) (le_abs_self _)).trans (hc x))
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (IsFinitePointLimit.tendsto_tested_regularization hm hu hε hε₀ hU hr hv.measurable hBound).neg
  have he := tendsto_condExp_unique (m := F s) A B a b hAi hBi hALim hBLim
    (fun _ => 1) (integrable_const _) (fun _ => 1) (integrable_const _)
    (fun n => ae_of_all _ (hAb n)) (fun n => ae_of_all _ (hBb n)) hEq
  rw [condExp_of_stronglyMeasurable (F.le s) hbm.stronglyMeasurable hbi] at he
  exact he.trans (by
    filter_upwards [hValues] with q hq
    simp only [b, positiveSpatialPairing, hq s hs])


/-- The finite atomic one-time transform against the deterministic tent. -/
theorem HasTentPointwiseMildEquations.tentLimit_laplace_atomic
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {ι : Type*} [Fintype ι] {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {u : ℝ × ℝ → ℝ} (hu : IsFinitePointLimit m z u) {T : ℝ} (hT : 0 < T) :
    (∫ q : TemperedLimitSample μ, Real.exp (-(∑ i, m i * tentLimitField μ j q T (z i))) ∂μ.completion) =
      Real.exp (-(∫ x, u (T, x) * tent x)) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let f (q : TemperedLimitSample μ) := Real.exp (-(∑ i, m i * tentLimitField μ j q T (z i)))
  have he := hMild.tentLimit_conditionalLaplace_atomic j hInit hNonneg hm hu (s := 0) le_rfl hT
  change μ.completion[f | (temperedLimitBasis μ).filtration 0] =ᵐ[μ.completion] _ at he
  calc
    _ = ∫ q, (μ.completion[f | (temperedLimitBasis μ).filtration 0]) q ∂μ.completion :=
      (integral_condExp ((temperedLimitBasis μ).filtration.le 0)).symm
    _ = _ := (integral_congr_ae he).trans (by
      simp only [sub_zero, tentLimitField, lt_irrefl, if_false, le_refl, if_true]
      simp)


/-- The single-pole profile is the cardinality-one case of the
finite atomic absorption potential. -/
theorem IsPointSourceLimit.isFinitePointLimit_singleton {q y : ℝ} (hq : 0 ≤ q)
    {u : ℝ × ℝ → ℝ} (hu : IsPointSourceLimit q y u) :
    IsFinitePointLimit (fun _ : Unit => q) (fun _ : Unit => y) u := by
  have hf (r x : ℝ) : finiteHeat (fun _ : Unit => q) (fun _ : Unit => y) r x =
      q * heatKernel r (x - y) := by simp [finiteHeat]
  refine ⟨hu.1, fun r hr x => ⟨(hu.2.1 r hr x).1, ?_, ?_⟩, ?_⟩
  · rw [hf]
    exact (hu.2.1 r hr x).2
  · rw [hf]
    exact hu.mild hq hr x
  · intro r hr d hd
    obtain ⟨η, hη, h⟩ := hu.2.2 r hr d hd
    refine ⟨η, hη, fun {ε v} hε hεη hv => h hε hεη ?_⟩
    have hf' : finiteHeat (fun _ : Unit => q) (fun _ : Unit => y) ε =
        fun z => q * heatKernel ε (z - y) := funext (hf ε)
    simpa only [IsRegularizedFinitePoints, hf', hf, IsRegularizedPointSource] using hv

/-- The positive-lag conditional one-pole transform used by the proposal grid. -/
theorem HasTentPointwiseMildEquations.tentLimit_conditionalLaplace_point
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {q y : ℝ} (hq : 0 ≤ q) {u : ℝ × ℝ → ℝ} (hu : IsPointSourceLimit q y u)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T) :
    μ.completion[(fun ω => Real.exp (-(q * tentLimitField μ j ω T y))) |
      (temperedLimitBasis μ).filtration s] =ᵐ[μ.completion]
      fun ω => Real.exp (-(∫ x, u (T - s, x) * tentLimitField μ j ω s x)) := by
  simpa using hMild.tentLimit_conditionalLaplace_atomic j hInit hNonneg
    (fun _ : Unit => hq) (hu.isFinitePointLimit_singleton hq) hs hsT

end SBM

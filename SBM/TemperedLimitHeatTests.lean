import SBM.TemperedLimitPathMoments
import SBM.WalshTestedField
import SBM.WalshMovingHeatTest

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace SBM

open private tentLimitField_mild_all_nonnegative from SBM.TemperedLimitPointMoments

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- The common-noise limit coefficient is defined on the completed
sample space, including the deterministic initial slice. -/
noncomputable def tentLimitCoefficient (μ : Measure TemperedJointLawSpace) (j : Fin 2)
    (z : TemperedLimitSample μ × SpaceTime) : ℝ :=
  Real.sqrt (tentLimitField μ j z.1 z.2.1 z.2.2)

theorem predictable_tentLimitCoefficient (μ : Measure TemperedJointLawSpace) (j : Fin 2) :
    Measurable[(temperedLimitBasis μ).predictable] (tentLimitCoefficient μ j) :=
  Real.continuous_sqrt.measurable.comp (predictable_tentLimitField μ j)

/-- The coefficient's pointwise second moments are uniformly at most
one on the whole time line, directly from the exact first moments. -/
theorem HasTentPointwiseMildEquations.tentLimitCoefficient_secondMoment
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    (p : SpaceTime) :
    Integrable (fun q => tentLimitCoefficient μ j (q, p) ^ 2) μ.completion ∧
    (∫ q, tentLimitCoefficient μ j (q, p) ^ 2 ∂μ.completion) ≤ 1 := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  rcases lt_trichotomy p.1 0 with h | h | h
  · simp [tentLimitCoefficient, tentLimitField, h.not_gt, h.not_ge]
  · have e (q : TemperedLimitSample μ) : tentLimitCoefficient μ j (q, p) ^ 2 = tent p.2 := by
      simp [tentLimitCoefficient, tentLimitField, h, Real.sq_sqrt (tent_nonneg _)]
    simp only [e, integrable_const, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, true_and]
    exact tent_le_one _
  · obtain ⟨hi, he⟩ := hMild.firstMoment j h p.2
    have heq : (fun q => tentLimitCoefficient μ j (q, p) ^ 2) =ᵐ[μ.completion]
        fun q => (temperedJointField j q).testedValue p.1 p.2 :=
      hNonneg.mono fun q hq => by
        simp [tentLimitCoefficient, tentLimitField, h, Real.sq_sqrt (hq p.1 h.le p.2)]
    exact ⟨hi.congr heq.symm, ((integral_congr_ae heq).trans he).trans_le (heatFlow_tent_bounds h p.2).2⟩

/-- Every bounded continuous integrable test of the actual mild field
has the explicit spatially tested heat kernel as its Walsh integrand. -/
theorem HasTentPointwiseMildEquations.tentLimit_remainder_testedHeat
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hi : Integrable φ) {K : ℝ} (hK : ∀ x, |φ x| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    ∃ g : PredictableL2 (temperedLimitBasis μ),
      (g.val = fun z => testedHeatKernel φ t z.2 * tentLimitCoefficient μ j z) ∧
      (W.walshIntegral.integral g : TemperedLimitSample μ → ℝ) =ᵐ[μ.completion]
        fun q => ∫ x, φ x * (tentLimitField μ j q t x - heatFlow tent t x) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let c := tentLimitCoefficient μ j
  have hc := predictable_tentLimitCoefficient μ j
  have hci (p : SpaceTime) := (hMild.tentLimitCoefficient_secondMoment j hNonneg p).1
  have hcb (p : SpaceTime) := (hMild.tentLimitCoefficient_secondMoment j hNonneg p).2
  let G (x : ℝ) := PredictableL2.ofHeatWeight ht x c hc hci hcb
  have hG (x : ℝ) (z : TemperedLimitSample μ × SpaceTime) :
      (G x).val z = convolutionKernel t x z.2 * c z := rfl
  have he (x : ℝ) :
      (W.walshIntegral.integral (G x) : TemperedLimitSample μ → ℝ) =ᵐ[μ.completion]
        fun q => tentLimitField μ j q t x - heatFlow tent t x := by
    obtain ⟨g, hVal, hEq⟩ := tentLimitField_mild_all_nonnegative hMild j ht x
    have hSame : W.walshIntegral.integral g = W.walshIntegral.integral (G x) := by
      simpa only [one_smul, zero_smul, add_zero] using
        W.walshIntegral.linear 1 0 (G x) (G x) g
          (ae_of_all _ fun z => by
            change g.val z = 1 * (G x).val z + 0 * (G x).val z
            rw [hVal, hG]
            simp [c, tentLimitCoefficient])
    rw [← hSame]
    filter_upwards [hEq] with q hq
    rw [hq]
    ring
  have hS : Measurable (Function.uncurry (fun q x =>
      tentLimitField μ j q t x - heatFlow tent t x)) := by
    have hU := (predictable_tentLimitField μ j).mono (temperedLimitBasis μ).predictable_le le_rfl
    exact (hU.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).sub
      ((measurable_heatFlow_pair continuous_tent.measurable).comp (measurable_const.prodMk measurable_snd))
  exact ⟨_, rfl, W.testedField_ae_eq_walshTestedHeat hφ hi hK ht c hc hci hcb G hG hS he⟩

/-- Moving space tests of the actual mild field can be integrated in
time and identified by their single averaged Walsh heat kernel. -/
theorem HasTentPointwiseMildEquations.tentLimit_remainder_movingHeat
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    (φ : ℝ≥0 → ℝ → ℝ) (hφ : Continuous (fun p : ℝ≥0 × ℝ => φ p.1 p.2))
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ t x, |φ t x| ≤ D x)
    {B : ℝ} (hB : ∀ t x, |φ t x| ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (g : PredictableL2 (temperedLimitBasis μ))
    (hg : g.val = fun z => (∫ s in a..b, testedHeatKernel (φ s.toNNReal) s.toNNReal z.2) *
      tentLimitCoefficient μ j z) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    (W.walshIntegral.integral g : TemperedLimitSample μ → ℝ) =ᵐ[μ.completion]
      fun q => ∫ s in a..b, ∫ x, φ s.toNNReal x * (tentLimitField μ j q s x - heatFlow tent s x) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let c := tentLimitCoefficient μ j
  have hc := predictable_tentLimitCoefficient μ j
  have hci (p : SpaceTime) := (hMild.tentLimitCoefficient_secondMoment j hNonneg p).1
  have hcb (p : SpaceTime) := (hMild.tentLimitCoefficient_secondMoment j hNonneg p).2
  have hφC (t : ℝ≥0) : Continuous (φ t) := hφ.comp (continuous_const.prodMk continuous_id)
  have hφI (t : ℝ≥0) : Integrable (φ t) := hD.mono'
    (hφC t).aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφD t x))
  let G (s : ℝ) := PredictableL2.ofTestedHeat (φ s.toNNReal) (hφC _).measurable (hφI _) (hB _)
    s.toNNReal c hc hci hcb
  let U (s : ℝ) := W.walshIntegral.integral (G s)
  have hInt : W.walshIntegral.integral g = ∫ s in a..b, U s :=
    W.integral_walshMovingTestedHeat φ hφ hD hφD hB c hc zero_le_one hci hcb hab g hg
  have hUC : Continuous U :=
    (W.continuous_walshMovingTestedHeat φ hφ hD hφD hB c hc zero_le_one hci hcb).comp continuous_real_toNNReal
  let ν := volume.restrict (Ioc a b)
  have hUI : Integrable U ν := (hUC.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let S (p : ℝ × TemperedLimitSample μ) :=
    ∫ x, φ p.1.toNNReal x * (tentLimitField μ j p.2 p.1 x - heatFlow tent p.1 x)
  have hS : Measurable S := by
    have hs : Measurable (fun z : (ℝ × TemperedLimitSample μ) × ℝ => z.1.1) := measurable_fst.fst
    have hx : Measurable (fun z : (ℝ × TemperedLimitSample μ) × ℝ => z.2) := measurable_snd
    have hΦ := hφ.measurable.comp ((continuous_real_toNNReal.measurable.comp hs).prodMk hx)
    have hU := ((predictable_tentLimitField μ j).mono (temperedLimitBasis μ).predictable_le le_rfl).comp
      (measurable_fst.snd.prodMk (hs.prodMk hx))
    have hHeat := (measurable_heatFlow_pair continuous_tent.measurable).comp (hs.prodMk hx)
    exact ((hΦ.mul (hU.sub hHeat)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hRep : ∀ᵐ s ∂ν, (U s : TemperedLimitSample μ → ℝ) =ᵐ[μ.completion] fun q => S (s, q) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with s hs
    have hs₀ : 0 ≤ s := ha.trans hs.1.le
    obtain ⟨k, hk, hkEq⟩ := hMild.tentLimit_remainder_testedHeat j hNonneg
      (hφC s.toNNReal) (hφI s.toNNReal) (hB s.toNNReal) hs₀
    have hSame : W.walshIntegral.integral k = U s := by
      simpa only [one_smul, zero_smul, add_zero] using W.walshIntegral.linear 1 0 (G s) (G s) k
        (ae_of_all _ fun z => by
          change k.val z = 1 * (testedHeatKernel (φ s.toNNReal) s.toNNReal z.2 * c z) +
            0 * (testedHeatKernel (φ s.toNNReal) s.toNNReal z.2 * c z)
          rw [hk]
          simp [c, Real.coe_toNNReal _ hs₀])
    rw [hSame] at hkEq
    exact hkEq
  have h := coeFn_lpTwo_integral_of_representatives U hUI S hS.aestronglyMeasurable hRep
  rw [hInt, intervalIntegral.integral_of_le hab]
  simpa only [intervalIntegral.integral_of_le hab, ν, S] using h

/-- A deterministic heat restart identity lifts to a Walsh equation
for the two endpoint pairings of the actual heat-centered field. -/
theorem HasTentPointwiseMildEquations.tentLimit_remainder_backward
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (huI : Integrable u) (hvI : Integrable v)
    {Bu Bv : ℝ} (hBu : ∀ x, |u x| ≤ Bu) (hBv : ∀ x, |v x| ≤ Bv)
    (φ : ℝ≥0 → ℝ → ℝ) (hφ : Continuous (fun p : ℝ≥0 × ℝ => φ p.1 p.2))
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ t x, |φ t x| ≤ D x)
    {B : ℝ} (hB : ∀ t x, |φ t x| ≤ B)
    (k : PredictableL2 (temperedLimitBasis μ)) (K : SpaceTime → ℝ)
    (hk : k.val = fun z => K z.2 * tentLimitCoefficient μ j z)
    (hRestart : ∀ z : SpaceTime, testedHeatKernel v b z - testedHeatKernel u a z - K z =
      ∫ s in a..b, testedHeatKernel (φ s.toNNReal) s.toNNReal z) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      (∫ x, v x * (tentLimitField μ j q b x - heatFlow tent b x)) -
        (∫ x, u x * (tentLimitField μ j q a x - heatFlow tent a x)) =
        W.walshIntegral.integral k q +
          ∫ s in a..b, ∫ x, φ s.toNNReal x * (tentLimitField μ j q s x - heatFlow tent s x) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  obtain ⟨gₐ, hgₐ, heₐ⟩ := hMild.tentLimit_remainder_testedHeat j hNonneg hu huI hBu ha
  obtain ⟨gᵦ, hgᵦ, heᵦ⟩ := hMild.tentLimit_remainder_testedHeat j hNonneg hv hvI hBv (ha.trans hab)
  let G : PredictableL2 (temperedLimitBasis μ) :=
    ⟨gᵦ.val - gₐ.val - k.val,
      (gᵦ.predictable.sub gₐ.predictable).sub k.predictable,
      (gᵦ.squareIntegrable.sub gₐ.squareIntegrable).sub k.squareIntegrable⟩
  have hG : G.val = fun z =>
      (∫ s in a..b, testedHeatKernel (φ s.toNNReal) s.toNNReal z.2) * tentLimitCoefficient μ j z := by
    funext z
    change gᵦ.val z - gₐ.val z - k.val z = _
    rw [hgᵦ, hgₐ, hk, ← hRestart]
    ring
  let H : PredictableL2 (temperedLimitBasis μ) :=
    ⟨gᵦ.val - gₐ.val, gᵦ.predictable.sub gₐ.predictable, gᵦ.squareIntegrable.sub gₐ.squareIntegrable⟩
  have hH : W.walshIntegral.integral H = W.walshIntegral.integral gᵦ - W.walshIntegral.integral gₐ := by
    simpa [sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) gᵦ gₐ H
      (ae_of_all _ fun z => by simp [H, sub_eq_add_neg])
  have hSplit : W.walshIntegral.integral H = W.walshIntegral.integral k + W.walshIntegral.integral G := by
    simpa only [one_smul] using W.walshIntegral.linear 1 1 k G H
      (ae_of_all _ fun z => by change gᵦ.val z - gₐ.val z = 1 * k.val z + 1 * (gᵦ.val z - gₐ.val z - k.val z); ring)
  have hEval := Lp.coeFn_sub (W.walshIntegral.integral gᵦ) (W.walshIntegral.integral gₐ)
  have hAdd := Lp.coeFn_add (W.walshIntegral.integral k) (W.walshIntegral.integral G)
  rw [← hH] at hEval
  rw [← hSplit] at hAdd
  have hTime := hMild.tentLimit_remainder_movingHeat j hNonneg φ hφ hD hφD hB ha hab G hG
  filter_upwards [heₐ, heᵦ, hTime, hEval, hAdd] with q hqa hqb hqG hqEval hqAdd
  change W.walshIntegral.integral H q =
    W.walshIntegral.integral gᵦ q - W.walshIntegral.integral gₐ q at hqEval
  change W.walshIntegral.integral H q = W.walshIntegral.integral k q + W.walshIntegral.integral G q at hqAdd
  rw [hqb, hqa] at hqEval
  rw [hqG] at hqAdd
  exact hqEval.symm.trans hqAdd

end SBM

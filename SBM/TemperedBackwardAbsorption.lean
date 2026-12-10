import SBM.TemperedLimitHeatTests
import SBM.BackwardAbsorptionLogLaplaceTest

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace SBM

open private PredictableL2.ofDeterministicWeight from SBM.WalshTestedHeat

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The squared absorption test, extended by the endpoint values in
time so that the moving-test integrals have a fixed domain. -/
noncomputable def backwardQuadraticTest (G : ℝ × ℝ → ℝ) (T : ℝ) (s : ℝ≥0) (x : ℝ) : ℝ :=
  (1 / 2) * G (clampTime T s, x) ^ 2

/-- The actual deterministic restart equation is the kernel identity
for the stochastic backward test. -/
theorem BackwardAbsorptionLogLaplaceTest.testedHeatKernel_restart
    {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M : ℝ}
    (h : BackwardAbsorptionLogLaplaceTest f G T M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : SpaceTime) :
    testedHeatKernel (fun x => G (t, x)) t z - testedHeatKernel (fun x => G (0, x)) 0 z -
      (if 0 < z.1 ∧ z.1 < t then G (z.1, z.2) else 0) =
      ∫ s in 0..t, testedHeatKernel (backwardQuadraticTest G T s.toNNReal) s.toNNReal z := by
  have hz₀ : ¬ (0 < z.1 ∧ z.1 < (0 : ℝ)) := fun h => (not_lt_of_ge h.1.le) h.2
  by_cases hz : 0 < z.1 ∧ z.1 < t
  · have hRestart := h.restart z.1 ⟨hz.1.le, hz.2.le.trans ht.2⟩ t ht hz.2.le z.2
    simp only [testedHeatKernel, if_pos hz, if_neg hz₀, sub_zero]
    have hI : (∫ s in 0..t,
        if 0 < z.1 ∧ z.1 < (s.toNNReal : ℝ) then
          heatFlow (backwardQuadraticTest G T s.toNNReal) ((s.toNNReal : ℝ) - z.1) z.2
        else 0) =
        (1 / 2 : ℝ) * ∫ s in z.1..t, heatFlow (fun y => G (s, y) ^ 2) (s - z.1) z.2 := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hz.2.le,
        ← integral_const_mul]
      let H (s : ℝ) := (1 / 2 : ℝ) * heatFlow (fun y => G (s, y) ^ 2) (s - z.1) z.2
      have he :
          (∫ s in Ioc (0 : ℝ) t,
            if 0 < z.1 ∧ z.1 < (s.toNNReal : ℝ) then
              heatFlow (backwardQuadraticTest G T s.toNNReal) ((s.toNNReal : ℝ) - z.1) z.2
            else 0) = ∫ s in Ioc (0 : ℝ) t, (Ioi z.1).indicator H s := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with s hs
        rw [Real.coe_toNNReal s hs.1.le]
        by_cases hsz : z.1 < s
        · rw [if_pos ⟨hz.1, hsz⟩, indicator_of_mem (show s ∈ Ioi z.1 from hsz)]
          have hφ : backwardQuadraticTest G T s.toNNReal = fun y => (1 / 2 : ℝ) * G (s, y) ^ 2 := by
            funext y
            simp only [backwardQuadraticTest, Real.coe_toNNReal s hs.1.le,
              clampTime_eq_self (show s ∈ Icc 0 T from ⟨hs.1.le, hs.2.trans ht.2⟩)]
          rw [hφ, heatFlow_const_mul]
        · rw [if_neg (fun h => hsz h.2), indicator_of_notMem (show s ∉ Ioi z.1 from hsz)]
      have hSet : Ioc (0 : ℝ) t ∩ Ioi z.1 = Ioc z.1 t := by
        ext s
        constructor
        · exact fun hs => ⟨hs.2, hs.1.2⟩
        · exact fun hs => ⟨⟨hz.1.trans hs.1, hs.2⟩, hs.1⟩
      rw [he, setIntegral_indicator measurableSet_Ioi, hSet]
    rw [hI]
    linarith
  · rw [if_neg hz]
    have hZ (s : ℝ) (hs : s ∈ Icc 0 t) :
        testedHeatKernel (backwardQuadraticTest G T s.toNNReal) s.toNNReal z = 0 := by
      have he : ¬ (0 < z.1 ∧ z.1 < (s.toNNReal : ℝ)) := by
        rw [Real.coe_toNNReal _ hs.1]
        exact fun h' => hz ⟨h'.1, h'.2.trans_le hs.2⟩
      simp only [testedHeatKernel, if_neg he]
    rw [show (∫ s in 0..t, testedHeatKernel (backwardQuadraticTest G T s.toNNReal) s.toNNReal z) = 0 from by
      rw [intervalIntegral.integral_of_le ht.1]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => hZ s (Ioc_subset_Icc_self hs)]
    simp [testedHeatKernel, hz, hz₀]

/-- The backward test noise has integrand (G sqrt u), and its
heat-centered drift pairing has integrand (G^2/2). -/
theorem HasTentPointwiseMildEquations.tentLimit_absorption_backward_centered
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M : ℝ} (h : BackwardAbsorptionLogLaplaceTest f G T M)
    {D : ℝ → ℝ} (hD : Integrable D)
    (hGD : ∀ t ∈ Icc 0 T, ∀ x, G (t, x) ≤ D x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    ∃ k : PredictableL2 (temperedLimitBasis μ),
      (k.val = fun z => (if 0 < z.2.1 ∧ z.2.1 < t then G z.2 else 0) * tentLimitCoefficient μ j z) ∧
      ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
        (∫ x, G (t, x) * (tentLimitField μ j q t x - heatFlow tent t x)) -
          (∫ x, G (0, x) * (tentLimitField μ j q 0 x - tent x)) =
          W.walshIntegral.integral k q +
            ∫ s in 0..t, ∫ x,
              ((1 / 2 : ℝ) * G (s, x) ^ 2) * (tentLimitField μ j q s x - heatFlow tent s x) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  have hT := ht.1.trans ht.2
  have hCt : Continuous (fun p : ℝ × ℝ => G (clampTime T p.1, p.2)) :=
    h.spatial.value_continuous.comp_continuous (((continuous_clampTime T).comp continuous_fst).prodMk
      continuous_snd) (fun p => ⟨clampTime_mem_Icc hT p.1, mem_univ _⟩)
  have hG (s : ℝ) (hs : s ∈ Icc 0 T) : Continuous (fun x => G (s, x)) :=
    (h.spatial.slices s hs).continuous
  have hG₀ (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : 0 ≤ G (s, x) :=
    (h.nonneg_bounded (s, x) ⟨hs, mem_univ _⟩).1
  have hGM (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : |G (s, x)| ≤ M :=
    (abs_of_nonneg (hG₀ s hs x)).trans_le (h.nonneg_bounded (s, x) ⟨hs, mem_univ _⟩).2
  have hGI (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (fun x => G (s, x)) :=
    hD.mono' (hG s hs).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hG₀ s hs x)]
      exact hGD s hs x)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hGM t ht 0)
  let K (z : SpaceTime) := if 0 < z.1 ∧ z.1 < t then G z else 0
  have hK : Measurable K := by
    have he : K = fun z => if 0 < z.1 ∧ z.1 < t then G (clampTime T z.1, z.2) else 0 := by
      funext z
      by_cases hz : 0 < z.1 ∧ z.1 < t
      · simp [K, hz, clampTime_eq_self (show z.1 ∈ Icc 0 T from ⟨hz.1.le, hz.2.le.trans ht.2⟩)]
      · simp [K, hz]
    rw [he]
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)) hCt.measurable measurable_const
  have hKi : Integrable (fun p => K p ^ 2) intensity := by
    have hR : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 t) := integrableOn_const (by simp [Real.volume_Ioo])
    have hb : IntegrableOn (fun z : SpaceTime => M * D z.2) (Ioo 0 t ×ˢ (univ : Set ℝ))
        ((volume : Measure ℝ).prod volume) := by
      rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ]
      simpa only [one_mul] using
        (hR.mul_prod (hD.const_mul M))
    have hI : Integrable ((Ioo 0 t ×ˢ (univ : Set ℝ)).indicator (fun z : SpaceTime => M * D z.2))
        ((volume : Measure ℝ).prod volume) :=
      (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).mpr hb
    apply (hI.mono_measure Measure.restrict_le_self).mono' (hK.pow_const 2).aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (sq_nonneg (K p))]
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · have hpT : p.1 ∈ Icc 0 T := ⟨hp.1.le, hp.2.le.trans ht.2⟩
      rw [show K p = G p from if_pos hp, indicator_of_mem (show p ∈ Ioo 0 t ×ˢ (univ : Set ℝ) from ⟨hp, mem_univ _⟩)]
      simpa only [pow_two] using mul_le_mul
        ((le_abs_self _).trans (hGM p.1 hpT p.2)) (hGD p.1 hpT p.2) (hG₀ p.1 hpT p.2) hM
    · simp [K, hp]
  let c := tentLimitCoefficient μ j
  let k := PredictableL2.ofDeterministicWeight hK (fun p hp => by simp [K, hp.not_gt]) hKi c
    (predictable_tentLimitCoefficient μ j)
    (fun p => (hMild.tentLimitCoefficient_secondMoment j hNonneg p).1)
    (fun p => (hMild.tentLimitCoefficient_secondMoment j hNonneg p).2)
  have hφ : Continuous (fun q : ℝ≥0 × ℝ => backwardQuadraticTest G T q.1 q.2) :=
    (continuous_const (y := (1 / 2 : ℝ))).mul
      ((hCt.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).pow 2)
  have hφD (s : ℝ≥0) (x : ℝ) : |backwardQuadraticTest G T s x| ≤ (M / 2) * D x := by
    let a := clampTime T s
    have ha := clampTime_mem_Icc hT (s : ℝ)
    have hGa := hG₀ a ha x
    have hGaM := hGM a ha x
    have hGaD := hGD a ha x
    have he : G (a, x) ^ 2 ≤ M * D x := by
      rw [pow_two]
      exact mul_le_mul ((le_abs_self _).trans hGaM) hGaD hGa hM
    rw [abs_of_nonneg (by unfold backwardQuadraticTest; positivity)]
    dsimp only [backwardQuadraticTest, a] at *
    linarith
  have hφB (s : ℝ≥0) (x : ℝ) : |backwardQuadraticTest G T s x| ≤ M ^ 2 / 2 := by
    have hGaM := hGM (clampTime T s) (clampTime_mem_Icc hT _) x
    have he := pow_le_pow_left₀ (abs_nonneg _) hGaM 2
    rw [sq_abs] at he
    rw [abs_of_nonneg (by unfold backwardQuadraticTest; positivity)]
    unfold backwardQuadraticTest
    linarith
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hEq := hMild.tentLimit_remainder_backward j hNonneg le_rfl ht.1
    (hG 0 h₀) (hG t ht) (hGI 0 h₀) (hGI t ht) (hGM 0 h₀) (hGM t ht)
    (backwardQuadraticTest G T) hφ (hD.const_mul _) hφD hφB k K rfl (h.testedHeatKernel_restart ht)
  refine ⟨k, rfl, ?_⟩
  filter_upwards [hEq] with q hq
  rw [show (∫ s in 0..t, ∫ x, backwardQuadraticTest G T s.toNNReal x *
      (tentLimitField μ j q s x - heatFlow tent s x)) =
      ∫ s in 0..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) *
        (tentLimitField μ j q s x - heatFlow tent s x) from by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    simp only [backwardQuadraticTest, Real.coe_toNNReal _ hs.1, clampTime_eq_self
      (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]] at hq
  simpa only [heatFlow, lt_irrefl, if_false] using hq

end SBM

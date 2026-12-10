import SBM.TemperedLimitWhiteNoise
import SBM.PredictableContinuousField

open MeasureTheory Set Filter Function Topology

namespace SBM

attribute [local irreducible] TemperedPathSpace.testedValue

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- Either field of a joint tempered law. -/
def temperedJointField (j : Fin 2) (q : TemperedJointLawSpace) : TemperedPathSpace :=
  if j = 0 then q.1 else q.2.1

theorem continuous_temperedJointField (j : Fin 2) : Continuous (temperedJointField j) := by
  fin_cases j
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd

/-- The completed joint limit has a predictable positive-time field
given by either path projection. -/
theorem predictable_temperedJointField (μ : Measure TemperedJointLawSpace) (j : Fin 2) :
    Measurable[(temperedLimitBasis μ).predictable]
      (fun z : TemperedLimitSample μ × SpaceTime =>
        if 0 < z.2.1 then (temperedJointField j z.1).testedValue z.2.1 z.2.2 else 0) := by
  apply (temperedLimitBasis μ).predictable_continuousField
    (fun q t x => (temperedJointField j q).testedValue t x)
  · intro t ht x
    exact measurable_temperedLimit_observations μ t (.inl (j, ⟨t, ht, le_rfl⟩, x))
  · intro q x
    have h : Continuous (fun t : ℝ => (temperedJointField j q, t, x)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact (TemperedPathSpace.continuous_testedValue.comp h).continuousOn
  · intro q t
    have h : Continuous (fun x : ℝ => (temperedJointField j q, t, x)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact TemperedPathSpace.continuous_testedValue.comp h

/-- A fixed deterministic initial profile is preserved at every spatial
point simultaneously when the joint tempered laws converge weakly. -/
theorem ae_temperedJointField_initial_at_weak_limit
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {μ : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 μ)) (f : ℝ → ℝ) (hf : Continuous f) (j : Fin 2)
    (hInit : ∀ n (x : ℚ), ∀ᵐ q ∂(P n : Measure TemperedJointLawSpace),
      (temperedJointField j q).testedValue 0 x = f x) :
    ∀ᵐ q ∂(μ : Measure TemperedJointLawSpace), ∀ x, (temperedJointField j q).testedValue 0 x = f x := by
  have hAt (x : ℚ) : ∀ᵐ q ∂(μ : Measure TemperedJointLawSpace),
      (temperedJointField j q).testedValue 0 x = f x := by
    let z (q : TemperedJointLawSpace) := (temperedJointField j q).testedValue 0 x - f x
    have hz : Continuous z := by
      have h : Continuous (fun q : TemperedJointLawSpace => (temperedJointField j q, (0 : ℝ), (x : ℝ))) :=
        (continuous_temperedJointField j).prodMk continuous_const
      exact (TemperedPathSpace.continuous_testedValue.comp h).sub continuous_const
    let G : BoundedContinuousFunction TemperedJointLawSpace ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun q => min |z q| 1)
        (hz.abs.min continuous_const) 1 (fun q => by
          rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
          exact min_le_right _ _)
    have hn (n : ℕ) : (∫ q, G q ∂(P n : Measure TemperedJointLawSpace)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hInit n x] with q hq
      change min |(temperedJointField j q).testedValue 0 x - f x| 1 = 0
      simp [hq]
    have hf' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak G
    have h0 : (∫ q, G q ∂(μ : Measure TemperedJointLawSpace)) = 0 :=
      tendsto_nhds_unique hf' (by simp only [hn]; exact tendsto_const_nhds)
    have hNull := (integral_eq_zero_iff_of_nonneg
      (fun q => show 0 ≤ min |z q| 1 from le_min (abs_nonneg _) zero_le_one) (G.integrable _)).mp h0
    filter_upwards [hNull] with q hq
    change min |z q| (1 : ℝ) = 0 at hq
    rcases min_choice |z q| (1 : ℝ) with h | h
    · rw [h] at hq
      exact sub_eq_zero.mp (abs_eq_zero.mp hq)
    · rw [h] at hq
      norm_num at hq
  filter_upwards [ae_all_iff.mpr hAt] with q hq
  have hArg : Continuous (fun x : ℝ => (temperedJointField j q, (0 : ℝ), x)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hCont : Continuous (fun x : ℝ => (temperedJointField j q).testedValue 0 x) :=
    TemperedPathSpace.continuous_testedValue.comp hArg
  have he := Rat.isDenseEmbedding_coe_real.dense.equalizer hCont hf (funext hq)
  exact congrFun he

end SBM

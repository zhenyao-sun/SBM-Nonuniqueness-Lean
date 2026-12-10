import SBM.TemperedAtomicLaplaceLaw
import SBM.SelectionTentGridRetainedLaw
import SBM.SelectionLimitPath

open MeasureTheory Set Filter Topology
open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionSampler

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- Weight-one profile at a deterministic nonnegative time. -/
noncomputable def TemperedPathSpace.profileAt (u : TemperedPathSpace) (t : Ici (0 : ℝ)) :
    WeightedProfile :=
  temperedWeightedPath u.testedValue u.temperedPath t

@[simp] theorem TemperedPathSpace.profileAt_apply (u : TemperedPathSpace) (t : Ici (0 : ℝ)) (x : ℝ) :
    u.profileAt t x = Real.exp (-|x|) * u.testedValue t x := rfl

theorem TemperedPathSpace.fieldValue_profileAt (u : TemperedPathSpace) (t : Ici (0 : ℝ))
    (h : ∀ x, 0 ≤ u.testedValue t x) (x : ℝ) :
    fieldValue (u.profileAt t) x = u.testedValue t x := by
  rw [fieldValue, profileAt_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul, max_eq_left (h x)]

theorem continuous_temperedProfileAt (t : Ici (0 : ℝ)) :
    Continuous (fun u : TemperedPathSpace => u.profileAt t) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  have hₙ : temperedPathExponent n ≤ 1 := by
    unfold temperedPathExponent
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let z (x : ℝ) : TemperedSlab n := (⟨t, t.property, hn⟩, x)
  have hEval (u : TemperedPathSpace) (x : ℝ) :
      u.eval (t, x) = u.testedValue t x := by
    simpa only [TemperedPathSpace.testedValue] using
      (u.toSurface.asPath_of_nonneg t.property x).symm
  have hDist (u v : TemperedPathSpace) :
      dist (u.profileAt t) (v.profileAt t) ≤ dist (u.val n).toBCF (v.val n).toBCF := by
    rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro x
    rw [TemperedPathSpace.profileAt_apply, TemperedPathSpace.profileAt_apply, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]
    have he (u : TemperedPathSpace) :
        Real.exp (-(temperedPathExponent n) * |x|) * u.testedValue t x = u.val n (z x) := by
      rw [← hEval]
      exact u.weighted_eval_eq_coordinate n (z x)
    calc
      _ ≤ Real.exp (-(temperedPathExponent n) * |x|) *
          |u.testedValue t x - v.testedValue t x| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hₙ) (abs_nonneg x)]
      _ = dist (u.val n (z x)) (v.val n (z x)) := by
        rw [Real.dist_eq, ← he u, ← he v, ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ _ := BoundedContinuousFunction.dist_coe_le_dist (f := (u.val n).toBCF) (g := (v.val n).toBCF) (z x)
  rw [continuous_iff_continuousAt]
  intro u
  have hCoord : Continuous (fun v : TemperedPathSpace => (v.val n).toBCF) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
      ((continuous_apply n : Continuous fun g : TemperedSlabSequence => g n).comp continuous_subtype_val)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun v => hDist v u)
    (tendsto_iff_dist_tendsto_zero.mp hCoord.continuousAt)

private noncomputable def TemperedPathSpace.freezeAt (u : TemperedPathSpace) (t : Ici (0 : ℝ)) :
    TemperedPathSpace :=
  (show TemperedPath (fun _ : ℝ => u.testedValue t) from
    ⟨fun _ _ => u.temperedPath.1 t t.property,
      fun _ _ η hη => u.temperedPath.2.1 t t.property η hη,
      fun _ _ η _ ε hε => ⟨1, zero_lt_one, fun _ _ _ _ => by simp [weight, hε.le]⟩⟩).toPathSpace

private theorem TemperedPathSpace.eval_freezeAt (u : TemperedPathSpace) (t : Ici (0 : ℝ))
    (z : TemperedSurfaceDomain) : (u.freezeAt t).eval z = u.testedValue t z.2 := by
  rw [freezeAt, TemperedPath.eval_toPathSpace]

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]

/-- The weighted spatial slice is measurable in the joint past
at its own time. Countable evaluations of the frozen tempered path
suffice for this measurability. -/
theorem measurable_temperedLimit_profileAt (μ : Measure TemperedJointLawSpace) (j : Fin 2)
    (t : Ici (0 : ℝ)) :
    Measurable[(temperedLimitBasis μ).filtration t] (fun q : TemperedLimitSample μ =>
      (temperedJointField j q).profileAt t) := by
  let S (q : TemperedLimitSample μ) := (temperedJointField j q).freezeAt t
  have hS : Measurable[(temperedLimitBasis μ).filtration t] S := by
    obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq TemperedSurfaceDomain
    letI : MeasurableSpace (TemperedLimitSample μ) := (temperedLimitBasis μ).filtration t
    apply (TemperedPathSpace.measurable_iff_eval_dense hz).mpr
    intro n
    simpa only [S, TemperedPathSpace.eval_freezeAt] using
      (measurable_temperedLimit_observations μ t (.inl (j, ⟨t, t.property, le_rfl⟩, (z n).2)))
  have hEq (q : TemperedLimitSample μ) : (S q).profileAt t = (temperedJointField j q).profileAt t := by
    ext x
    simp only [TemperedPathSpace.profileAt_apply]
    congr 1
    have h := TemperedPathSpace.eval_freezeAt (temperedJointField j q) t (t, x)
    simpa only [S, TemperedPathSpace.testedValue,
      (S q).toSurface.asPath_of_nonneg t.property x] using h
  have hm : Measurable[(temperedLimitBasis μ).filtration t] (fun q => (S q).profileAt t) :=
    (continuous_temperedProfileAt t).measurable.comp hS
  rwa [show (fun q => (S q).profileAt t) = _ from funext hEq] at hm

/-- Restrict a tempered path to one archived dyadic proposal grid. -/
noncomputable def temperedPathTentGrid (N : ℕ) (u : TemperedPathSpace) :
    FieldGrid (tentGridSize N) :=
  fun i => u.profileAt
    (proposalTimes (tentGridSize N) (m := dyadicRadius N) (Real.rpow_nonneg (by norm_num) _) i)

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
theorem continuous_temperedPathTentGrid (N : ℕ) : Continuous (temperedPathTentGrid N) :=
  continuous_pi fun i => continuous_temperedProfileAt
    (proposalTimes (tentGridSize N) (m := dyadicRadius N) (Real.rpow_nonneg (by norm_num) _) i)

/-- Restrict one field of a joint replay to the proposal grid. -/
noncomputable def temperedTentGrid (N : ℕ) (j : Fin 2) (q : TemperedJointLawSpace) :
    FieldGrid (tentGridSize N) :=
  temperedPathTentGrid N (temperedJointField j q)

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
theorem continuous_temperedTentGrid (N : ℕ) (j : Fin 2) :
    Continuous (temperedTentGrid N j) :=
  (continuous_temperedPathTentGrid N).comp (continuous_temperedJointField j)

end SBM

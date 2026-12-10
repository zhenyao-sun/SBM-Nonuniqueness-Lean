import SBM.OrnsteinUhlenbeckHilbertSemigroup

open MeasureTheory Set

namespace SBM

/-- The stationary killed OU operators for all nonnegative times, with
the identity at time zero. -/
noncomputable def ouKilledL2Semigroup {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (t : NNReal) : GaussianL2 →L[ℝ] GaussianL2 :=
  if ht : 0 < (t : ℝ) then ouKilledL2Operator hF hFB ht else ContinuousLinearMap.id ℝ GaussianL2

@[simp] theorem ouKilledL2Semigroup_zero {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) :
    ouKilledL2Semigroup hF hFB 0 = ContinuousLinearMap.id ℝ GaussianL2 := by
  simp [ouKilledL2Semigroup]

theorem ouKilledL2Semigroup_of_pos {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : NNReal} (ht : 0 < (t : ℝ)) :
    ouKilledL2Semigroup hF hFB t = ouKilledL2Operator hF hFB ht := by
  rw [ouKilledL2Semigroup, dif_pos ht]

theorem ouKilledL2Semigroup_add {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (s t : NNReal) :
    ouKilledL2Semigroup hF hFB (s + t) =
      (ouKilledL2Semigroup hF hFB s).comp (ouKilledL2Semigroup hF hFB t) := by
  rcases eq_or_lt_of_le s.2 with hs | hs
  · have h : s = 0 := Subtype.ext hs.symm
    simp [h]
  rcases eq_or_lt_of_le t.2 with ht | ht
  · have h : t = 0 := Subtype.ext ht.symm
    simp [h]
  have hst : 0 < ((s + t : NNReal) : ℝ) := add_pos hs ht
  rw [ouKilledL2Semigroup_of_pos hF hFB hs, ouKilledL2Semigroup_of_pos hF hFB ht,
    ouKilledL2Semigroup_of_pos hF hFB hst]
  exact (ouKilledL2Operator_comp hF hFB hs ht).symm

end SBM

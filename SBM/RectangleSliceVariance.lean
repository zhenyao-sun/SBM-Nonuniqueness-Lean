import SBM.RectangleTimePartition
import SBM.WhiteNoiseSpatialWeight

open MeasureTheory Set

namespace SBM

/-- The variance of a finite rectangle combination is the sum of the
spatial energies times the lengths of the disjoint time cells. -/
theorem rectangleCovariance_quadratic_eq_timeSlices {n N : ℕ} (R : Fin n → Rectangle)
    (a : Fin n → ℝ) {clock : ℕ → ℝ} (hc : Monotone clock) (h₀ : 0 ≤ clock 0)
    (hs : ∀ j, ∃ i ≤ N, clock i = (R j).start)
    (he : ∀ j, ∃ i ≤ N, clock i = (R j).stop) :
    (∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)) =
      ∑ i ∈ Finset.range N, (clock (i + 1) - clock i) *
        ∫ y, rectangleSliceWeight R a (clock i) (clock (i + 1)) y ^ 2 := by
  classical
  let w (i : ℕ) := rectangleSliceWeight R a (clock i) (clock (i + 1))
  let f (i : ℕ) := spatialWeightIntegrand (w i) (clock i) (clock (i + 1))
  have hp (i j : ℕ) (hij : i ≠ j) (z : SpaceTime) : f i z * f j z = 0 := by
    by_cases hi : z.1 ∈ Ioc (clock i) (clock (i + 1))
    · have hj : z.1 ∉ Ioc (clock j) (clock (j + 1)) := by
        intro h
        rcases lt_or_gt_of_ne hij with hij | hij
        · exact (not_lt_of_ge (hi.2.trans (hc (Nat.succ_le_of_lt hij)))) h.1
        · exact (not_lt_of_ge (h.2.trans (hc (Nat.succ_le_of_lt hij)))) hi.1
      simp [f, spatialWeightIntegrand, hj]
    · simp [f, spatialWeightIntegrand, hi]
  have heq (z : SpaceTime) :
      (∑ i ∈ Finset.range N, f i z) ^ 2 = ∑ i ∈ Finset.range N, f i z ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => hp i j (Ne.symm hji) z), pow_two]
  rw [rectangleCovariance_quadratic_eq_integral]
  calc
    _ = ∫ z, ∑ i ∈ Finset.range N, f i z ^ 2 ∂intensity := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change (∑ i, (R i).region.indicator (fun _ => a i) z) ^ 2 = _
        rw [rectangle_sum_eq_timeSlices R a hc hs he]
        exact heq z
    _ = ∑ i ∈ Finset.range N, ∫ z, f i z ^ 2 ∂intensity := by
      apply integral_finset_sum
      intro i _
      exact integrable_sq_spatialWeightIntegrand (memLp_rectangleSliceWeight R a _ _) _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_sq_spatialWeightIntegrand (h₀.trans (hc (Nat.zero_le i))) (hc i.le_succ)

end SBM

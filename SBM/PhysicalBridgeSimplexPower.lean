import SBM.PhysicalBridgeOrderedMeshIntegral
import SBM.PhysicalBridgeOrderedTimeIntegral
import Mathlib.Algebra.BigOperators.Fin

open MeasureTheory Set
open scoped Nat BigOperators

namespace SBM

/-- A product of one-dimensional integrable time caps dominates on the
ordered mesh. The cap may diverge at an endpoint. -/
theorem integrableOn_physicalBridgeOrderedMesh_of_bound {n : ℕ} {a s : ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioo a s))
    (h : ∀ t ∈ physicalBridgeOrderedMesh n a s, |f t| ≤ ∏ i, |b (t i)|) :
    IntegrableOn f (physicalBridgeOrderedMesh n a s) := by
  have hI : Integrable (fun t : Fin n → ℝ => ∏ i, (Ioo a s).indicator (fun r => |b r|) (t i)) :=
    Integrable.fin_nat_prod (fun _ => (integrable_indicator_iff measurableSet_Ioo).mpr hb.abs)
  refine hI.integrableOn.mono' hf.aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_physicalBridgeOrderedMesh n a s)).mono fun t ht => ?_)
  have hcoords : ∀ i, t i ∈ Ioo a s := ht.1
  simpa only [Real.norm_eq_abs, indicator_of_mem (hcoords _)] using h t ht

/-- The integral of a product of a signed integrable path coefficient
over the ordered simplex equals the associated power divided by the
factorial of the number of times. -/
theorem integral_physicalBridgeOrderedMesh_prod {f : ℝ → ℝ} (hm : Measurable f)
    {a s : ℝ} (has : a ≤ s) (hf : IntegrableOn f (Ioo a s)) (n : ℕ) :
    (∫ t in physicalBridgeOrderedMesh n a s, ∏ i, f (t i)) =
      (∫ r in Ioo a s, f r) ^ n / (n ! : ℝ) := by
  induction n generalizing s with
  | zero =>
    have hS : physicalBridgeOrderedMesh 0 a s = univ := by
      ext t
      simp only [physicalBridgeOrderedMesh, mem_univ, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [hS, setIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, measureReal_def, smul_eq_mul, mul_one]
    rw [MeasureTheory.volume_pi, Measure.pi_empty_univ]
    rfl
  | succ n ih =>
    have hi : IntegrableOn (fun t : Fin (n + 1) → ℝ => ∏ i, f (t i))
        (physicalBridgeOrderedMesh (n + 1) a s) :=
      integrableOn_physicalBridgeOrderedMesh_of_bound
        (Finset.measurable_prod _ fun i _ => hm.comp (measurable_pi_apply i)) hf
        (fun t _ => by rw [Finset.abs_prod])
    rw [integral_physicalBridgeOrderedMesh_succ hi]
    have h (r : ℝ) (hr : r ∈ Ioo a s) :
        (∫ p in physicalBridgeOrderedMesh n a r, ∏ i, f ((@Fin.snoc n (fun _ => ℝ) p r) i)) =
          (f r * (∫ t in Ioo a r, f t) ^ n) / (n ! : ℝ) := by
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [integral_mul_const, ih hr.1.le (hf.mono_set (Ioo_subset_Ioo_right hr.2.le))]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo h, integral_div, integral_mul_primitive_pow hm has hf,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp

end SBM

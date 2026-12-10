import SBM.SelectionLimit
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.Instances.Rat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set

namespace SBM.SelectionWeightedBackwardEnvelope

open SBM.SelectionLimit

/-- A weighted profile's norm is determined by its values on the rational grid. -/
theorem norm_eq_iSup_rat (w : WeightedProfile) :
    ‖w‖ = ⨆ q : ℚ, ‖w (q:ℝ)‖ := by
  let f (q : ℚ) := ‖w (q:ℝ)‖
  have hf : BddAbove (range f) := ⟨‖w‖,fun _ ⟨q,hq⟩ => hq ▸ w.norm_coe_le_norm _⟩
  have h0 : 0 ≤ ⨆ q, f q := (norm_nonneg (w ((0:ℚ):ℝ))).trans (le_ciSup hf 0)
  refine le_antisymm ((w.norm_le h0).mpr fun x => ?_) (ciSup_le fun q => w.norm_coe_le_norm _)
  have hw : Continuous (fun x : ℝ => ‖w x‖) := w.continuous.norm
  apply le_on_closure _ hw.continuousOn continuousOn_const (Rat.denseRange_cast x)
  rintro _ ⟨q,rfl⟩
  exact le_ciSup hf q

/-- Measurability of the weighted norm needs only the countably many point
evaluations, even when the full bounded-continuous profile space is not separable. -/
theorem measurable_weighted_norm {Ω : Type*} [MeasurableSpace Ω] {W : Ω → WeightedProfile}
    (hW : ∀ q : ℚ, Measurable (fun ω => W ω (q:ℝ))) :
    Measurable (fun ω => ‖W ω‖) := by
  simp_rw [norm_eq_iSup_rat]
  exact Measurable.iSup fun q => (hW q).norm

/-- Pairing any measurable test with a weighted profile is bounded by the
profile norm times an integrable weighted absolute envelope. -/
theorem weighted_pairing_abs_le (w : WeightedProfile) {k e : ℝ → ℝ}
    (hk : Measurable k) (he : Integrable (fun x => Real.exp |x| * e x))
    (hke : ∀ x, |k x| ≤ e x) :
    Integrable (fun x => k x * fieldValue w x) ∧
    |∫ x, k x * fieldValue w x| ≤ (∫ x, Real.exp |x| * e x) * ‖w‖ := by
  have hm : Measurable (fun x => k x * fieldValue w x) :=
    hk.mul (continuous_fieldValue.comp (continuous_const.prodMk continuous_id)).measurable
  have hb (x : ℝ) : ‖k x * fieldValue w x‖ ≤ Real.exp |x| * e x * ‖w‖ := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (fieldValue_nonneg _ _)]
    exact (mul_le_mul (hke x) (fieldValue_le w x) (fieldValue_nonneg _ _)
      ((abs_nonneg _).trans (hke x))).trans_eq (by ring)
  have hi := (he.mul_const ‖w‖).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hi, abs_integral_le_integral_abs.trans
    ((integral_mono hi.abs (he.mul_const ‖w‖) (fun x => ?_)).trans_eq ?_)⟩
  · simpa only [Real.norm_eq_abs] using hb x
  · exact integral_mul_const _ _

/-- The explicit continuous adapted bracket-density envelope. Both exact
quadratic and cross densities fit the same bound. -/
theorem weighted_backward_envelope {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (F : Filtration ℝ m₀) (W : ℝ → Ω → WeightedProfile)
    (hWm : ∀ t (q : ℚ), Measurable[F t] (fun ω => W t ω (q:ℝ)))
    (hWc : ∀ ω, Continuous (fun t => W t ω))
    {s : Set ℝ} {v d : ℝ → ℝ → ℝ} {e : ℝ → ℝ} {C : ℝ}
    (hm : ∀ t ∈ s, Measurable (v t) ∧ Measurable (d t))
    (he : Integrable (fun x => Real.exp |x| * e x))
    (hC : (∫ x, Real.exp |x| * e x) ≤ C)
    (hb : ∀ t ∈ s, ∀ x, v t x^2 ≤ e x ∧ |v t x*d t x| ≤ e x) :
    Adapted F (fun t ω => C*‖W t ω‖) ∧
    (∀ ω, Continuous (fun t => C*‖W t ω‖)) ∧
    ∀ t ∈ s, ∀ ω,
      (∫ x, v t x^2 * fieldValue (W t ω) x) ∈ Icc 0 (C*‖W t ω‖) ∧
      |∫ x, (v t x*d t x)*fieldValue (W t ω) x| ≤ C*‖W t ω‖ := by
  refine ⟨fun t => ((@measurable_weighted_norm Ω (F t) (W t) (hWm t)).const_mul C).stronglyMeasurable,
    fun ω => continuous_const.mul (hWc ω).norm,?_⟩
  intro t ht ω
  have hv := weighted_pairing_abs_le (W t ω) ((hm t ht).1.pow_const 2) he
    (fun x => (abs_of_nonneg (sq_nonneg _)).trans_le (hb t ht x).1)
  have hc := weighted_pairing_abs_le (W t ω) ((hm t ht).1.mul (hm t ht).2) he
    (fun x => (hb t ht x).2)
  have hnon : 0 ≤ ∫ x, v t x^2 * fieldValue (W t ω) x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (fieldValue_nonneg _ _)
  have hmul := mul_le_mul_of_nonneg_right hC (norm_nonneg (W t ω))
  exact ⟨⟨hnon,(le_abs_self _).trans (hv.2.trans hmul)⟩,hc.2.trans hmul⟩

end SBM.SelectionWeightedBackwardEnvelope

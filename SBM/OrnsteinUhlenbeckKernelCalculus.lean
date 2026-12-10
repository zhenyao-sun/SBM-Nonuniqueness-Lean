import SBM.OrnsteinUhlenbeckKillingSeries

open MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- Nonnegative kernels relative to the standard Gaussian reference measure. -/
abbrev OUENNKernel := ℝ → ℝ → ℝ≥0∞

/-- Spatial composition with the intermediate point integrated against the
standard Gaussian. -/
noncomputable def ouNNComp (K L : OUENNKernel) : OUENNKernel :=
  fun x y => ∫⁻ z, K x z * L z y ∂pointSourceStandardGaussian

/-- Integrate a time-dependent kernel over a fixed time set. -/
noncomputable def ouNNTime (S : Set ℝ) (K : ℝ → OUENNKernel) : OUENNKernel :=
  fun x y => ∫⁻ r in S, K r x y

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

theorem measurable_ouNNComp_param {α : Type*} [MeasurableSpace α]
    {K L : α → OUENNKernel}
    (hK : Measurable (fun p : α × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (hL : Measurable (fun p : α × ℝ × ℝ => L p.1 p.2.1 p.2.2)) :
    Measurable (fun p : α × ℝ × ℝ => ouNNComp (K p.1) (L p.1) p.2.1 p.2.2) := by
  have hk : Measurable (fun p : (α × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1, p.2)) := by fun_prop
  have hl : Measurable (fun p : (α × ℝ × ℝ) × ℝ => (p.1.1, p.2, p.1.2.2)) := by fun_prop
  exact ((hK.comp hk).mul (hL.comp hl)).lintegral_prod_right'

theorem measurable_ouNNTime (S : Set ℝ) {K : ℝ → OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ => ouNNTime S K p.1 p.2) := by
  have hmap : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1)) := by fun_prop
  exact (hK.comp hmap).lintegral_prod_right'

theorem ouNNComp_assoc {K L M : OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hL : Measurable (fun p : ℝ × ℝ => L p.1 p.2))
    (hM : Measurable (fun p : ℝ × ℝ => M p.1 p.2)) :
    ouNNComp (ouNNComp K L) M = ouNNComp K (ouNNComp L M) := by
  funext x y
  have hk : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun z => M z y) := hM.comp (measurable_id.prodMk measurable_const)
  have hmeas : Measurable (fun p : ℝ × ℝ => (K x p.2 * L p.2 p.1) * M p.1 y) :=
    ((hk.comp measurable_snd).mul (hL.comp measurable_swap)).mul (hm.comp measurable_fst)
  unfold ouNNComp
  calc
    _ = ∫⁻ w, ∫⁻ z, (K x z * L z w) * M w y ∂pointSourceStandardGaussian
          ∂pointSourceStandardGaussian := by
      apply lintegral_congr
      intro w
      have hl : Measurable (fun z => L z w) :=
        hL.comp (measurable_id.prodMk (measurable_const (a := w)))
      exact (lintegral_mul_const (μ := pointSourceStandardGaussian) (M w y) (hk.mul hl)).symm
    _ = ∫⁻ z, ∫⁻ w, (K x z * L z w) * M w y ∂pointSourceStandardGaussian
          ∂pointSourceStandardGaussian := lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      simp_rw [mul_assoc]
      have hl : Measurable (L z) := hL.comp ((measurable_const (a := z)).prodMk measurable_id)
      exact lintegral_const_mul (μ := pointSourceStandardGaussian) (K x z) (hl.mul hm)

theorem ouNNComp_time_left (S : Set ℝ) {K : ℝ → OUENNKernel} {L : OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (hL : Measurable (fun p : ℝ × ℝ => L p.1 p.2)) :
    ouNNComp (ouNNTime S K) L = ouNNTime S (fun r => ouNNComp (K r) L) := by
  funext x y
  have hm : Measurable (fun p : ℝ × ℝ => K p.2 x p.1 * L p.1 y) := by
    have ha : Measurable (fun p : ℝ × ℝ => (p.2, x, p.1)) := by fun_prop
    have hb : Measurable (fun p : ℝ × ℝ => (p.1, y)) := by fun_prop
    exact (hK.comp ha).mul (hL.comp hb)
  unfold ouNNComp ouNNTime
  calc
    _ = ∫⁻ z, ∫⁻ r in S, K r x z * L z y ∂volume ∂pointSourceStandardGaussian := by
      apply lintegral_congr
      intro z
      have hz : Measurable (fun r : ℝ => (r, x, z)) := by fun_prop
      exact (lintegral_mul_const (μ := volume.restrict S) (L z y) (hK.comp hz)).symm
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

theorem ouNNComp_time_right (S : Set ℝ) {K : OUENNKernel} {L : ℝ → OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hL : Measurable (fun p : ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2)) :
    ouNNComp K (ouNNTime S L) = ouNNTime S (fun r => ouNNComp K (L r)) := by
  funext x y
  have hm : Measurable (fun p : ℝ × ℝ => K x p.1 * L p.2 p.1 y) := by
    have ha : Measurable (fun p : ℝ × ℝ => (x, p.1)) := by fun_prop
    have hb : Measurable (fun p : ℝ × ℝ => (p.2, p.1, y)) := by fun_prop
    exact (hK.comp ha).mul (hL.comp hb)
  unfold ouNNComp ouNNTime
  calc
    _ = ∫⁻ z, ∫⁻ r in S, K x z * L r z y ∂volume ∂pointSourceStandardGaussian := by
      apply lintegral_congr
      intro z
      have hz : Measurable (fun r : ℝ => (r, z, y)) := by fun_prop
      exact (lintegral_const_mul (μ := volume.restrict S) (K x z) (hL.comp hz)).symm
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- A spatial bonus is inserted at the right endpoint of a kernel. -/
noncomputable def ouNNBonus (A : ℝ → ℝ≥0∞) (K : OUENNKernel) : OUENNKernel :=
  fun x y => K x y * A y

theorem ouNNComp_bonus_right (A : ℝ → ℝ≥0∞) {K L : OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hL : Measurable (fun p : ℝ × ℝ => L p.1 p.2)) :
    ouNNBonus A (ouNNComp K L) = ouNNComp K (ouNNBonus A L) := by
  funext x y
  unfold ouNNBonus ouNNComp
  have hm : Measurable (fun z => K x z * L z y) :=
    (hK.comp ((measurable_const (a := x)).prodMk measurable_id)).mul
      (hL.comp (measurable_id.prodMk (measurable_const (a := y))))
  simpa only [mul_assoc] using (lintegral_mul_const (μ := pointSourceStandardGaussian) (A y) hm).symm

theorem ou_lintegral_Ioo_split {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioo 0 (t + s), f r) =
      (∫⁻ r in Ioo 0 s, f r) + ∫⁻ r in Ioo s (t + s), f r := by
  rw [← Ioc_union_Ioo_eq_Ioo hs.le (by linarith), lintegral_union measurableSet_Ioo]
  · rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := s)
      (μ := volume))]
  · exact disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂.1

theorem ou_lintegral_Ioo_translate (s t : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioo s (t + s), f r) = ∫⁻ r in Ioo 0 t, f (s + r) := by
  have hm : MeasurePreserving (MeasurableEquiv.addLeft s) volume (volume : Measure ℝ) :=
    measurePreserving_add_left volume s
  have he : (MeasurableEquiv.addLeft s) ⁻¹' Ioo s (t + s) = Ioo 0 t := by
    ext r
    change (s < s + r ∧ s + r < t + s) ↔ 0 < r ∧ r < t
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have hr := hm.restrict_preimage (measurableSet_Ioo (a := s) (b := t + s))
  rw [he] at hr
  exact hr.lintegral_map_equiv f

theorem ou_lintegral_Ioo_reverse (t : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioo 0 t, f r) = ∫⁻ r in Ioo 0 t, f (t - r) := by
  have hm : MeasurePreserving (MeasurableEquiv.subLeft t) volume (volume : Measure ℝ) :=
    volume.measurePreserving_sub_left t
  have he : (MeasurableEquiv.subLeft t) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext r
    change (0 < t - r ∧ t - r < t) ↔ 0 < r ∧ r < t
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have hr := hm.restrict_preimage (measurableSet_Ioo (a := (0 : ℝ)) (b := t))
  rw [he] at hr
  exact hr.lintegral_map_equiv f

/-- Equality at every time in the integration set suffices for a time
integral of kernels. -/
theorem ouNNTime_congr {S : Set ℝ} (hS : MeasurableSet S)
    {K L : ℝ → OUENNKernel} (h : ∀ r ∈ S, K r = L r) :
    ouNNTime S K = ouNNTime S L := by
  funext x y
  apply lintegral_congr_ae
  exact (ae_restrict_iff' hS).mpr (ae_of_all _ fun r hr => congrFun (congrFun (h r hr) x) y)

theorem ouNNTime_finset_sum {ι : Type*} (I : Finset ι) (S : Set ℝ)
    {K : ι → ℝ → OUENNKernel}
    (hK : ∀ i ∈ I, Measurable (fun p : ℝ × ℝ × ℝ => K i p.1 p.2.1 p.2.2)) :
    ouNNTime S (fun r => ∑ i ∈ I, K i r) = ∑ i ∈ I, ouNNTime S (K i) := by
  funext x y
  simp only [ouNNTime, Finset.sum_apply]
  apply lintegral_finset_sum
  intro i hi
  have hm : Measurable (fun r : ℝ => (r, x, y)) := by fun_prop
  exact (hK i hi).comp hm

theorem ouNNComp_finset_sum_right {ι : Type*} (I : Finset ι)
    {K : OUENNKernel} {L : ι → OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hL : ∀ i ∈ I, Measurable (fun p : ℝ × ℝ => L i p.1 p.2)) :
    ouNNComp K (∑ i ∈ I, L i) = ∑ i ∈ I, ouNNComp K (L i) := by
  funext x y
  simp only [ouNNComp, Finset.sum_apply, Finset.mul_sum]
  apply lintegral_finset_sum
  intro i hi
  exact (hK.comp ((measurable_const (a := x)).prodMk measurable_id)).mul
    ((hL i hi).comp (measurable_id.prodMk (measurable_const (a := y))))

theorem ouNNComp_tsum (K L : ℕ → OUENNKernel)
    (hK : ∀ n, Measurable (fun p : ℝ × ℝ => K n p.1 p.2))
    (hL : ∀ n, Measurable (fun p : ℝ × ℝ => L n p.1 p.2)) (x y : ℝ) :
    ouNNComp (fun x y => ∑' n, K n x y) (fun x y => ∑' n, L n x y) x y =
      ∑' p : ℕ × ℕ, ouNNComp (K p.1) (L p.2) x y := by
  have hmK (n : ℕ) : Measurable (fun z => K n x z) :=
    (hK n).comp ((measurable_const (a := x)).prodMk measurable_id)
  have hmL (n : ℕ) : Measurable (fun z => L n z y) :=
    (hL n).comp (measurable_id.prodMk (measurable_const (a := y)))
  have hh (z : ℝ) :
      (∑' n, K n x z) * (∑' n, L n z y) = ∑' p : ℕ × ℕ, K p.1 x z * L p.2 z y := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    simp_rw [ENNReal.tsum_mul_left]
  unfold ouNNComp
  simp_rw [hh]
  exact lintegral_tsum (fun p => ((hmK p.1).mul (hmL p.2)).aemeasurable)

end SBM

import SBM.OrnsteinUhlenbeckSeriesConcatenation

open MeasureTheory Set Filter
open scoped ENNReal Nat Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- Apply a nonnegative relative OU kernel to a nonnegative density. -/
noncomputable def ouNNApply (K : OUENNKernel) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, K x y * f y ∂pointSourceStandardGaussian

/-- The positive time insertion in the OU mild equation. -/
noncomputable def ouNNVolterra (A : ℝ → ℝ≥0∞) (u : ℝ → ℝ → ℝ≥0∞) (t x : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo 0 t, ouNNApply (ouNNBonus A (ouNNFree (t - r))) (u r) x

theorem measurable_ouNNApply_param {ι : Type*} [MeasurableSpace ι]
    {K : ι → OUENNKernel} {f : ι → ℝ → ℝ≥0∞}
    (hK : Measurable (fun p : ι × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (hf : Measurable (fun p : ι × ℝ => f p.1 p.2)) :
    Measurable (fun p : ι × ℝ => ouNNApply (K p.1) (f p.1) p.2) := by
  have harg₁ : Measurable (fun p : (ι × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) := by fun_prop
  have harg₂ : Measurable (fun p : (ι × ℝ) × ℝ => (p.1.1, p.2)) := by fun_prop
  exact ((hK.comp harg₁).mul (hf.comp harg₂)).lintegral_prod_right'

theorem measurable_free_bonus_slice {A : ℝ → ℝ≥0∞} (hA : Measurable A) (t x : ℝ) :
    Measurable (fun p : ℝ × ℝ => ouNNBonus A (ouNNFree (t - p.1)) x p.2) := by
  have harg : Measurable (fun p : ℝ × ℝ => (t - p.1, x, p.2)) := by fun_prop
  exact (measurable_ouNNFree.comp harg).mul (hA.comp measurable_snd)

theorem measurable_ouNNVolterra_integrand {A : ℝ → ℝ≥0∞}
    (hA : Measurable A) {u : ℝ → ℝ → ℝ≥0∞}
    (hu : Measurable (fun p : ℝ × ℝ => u p.1 p.2)) (t x : ℝ) :
    Measurable (fun r => ouNNApply (ouNNBonus A (ouNNFree (t - r))) (u r) x) :=
  ((measurable_free_bonus_slice hA t x).mul hu).lintegral_prod_right'

theorem ouNNVolterra_add {A : ℝ → ℝ≥0∞} (hA : Measurable A)
    {u v : ℝ → ℝ → ℝ≥0∞}
    (hu : Measurable (fun p : ℝ × ℝ => u p.1 p.2))
    (t x : ℝ) :
    ouNNVolterra A (fun r y => u r y + v r y) t x =
      ouNNVolterra A u t x + ouNNVolterra A v t x := by
  unfold ouNNVolterra
  have he (r : ℝ) : ouNNApply (ouNNBonus A (ouNNFree (t - r))) (fun y => u r y + v r y) x =
      ouNNApply (ouNNBonus A (ouNNFree (t - r))) (u r) x +
      ouNNApply (ouNNBonus A (ouNNFree (t - r))) (v r) x := by
    unfold ouNNApply
    simp_rw [mul_add]
    have ha : Measurable (fun z : ℝ => (r, z)) := measurable_const.prodMk measurable_id
    have hm := (measurable_free_bonus_slice hA t x).comp ha
    exact lintegral_add_left (hm.mul (hu.comp ha)) _
  simp_rw [he]
  exact lintegral_add_left (measurable_ouNNVolterra_integrand hA hu t x) _

theorem ouNNVolterra_mono {A : ℝ → ℝ≥0∞} {u v : ℝ → ℝ → ℝ≥0∞} {t x : ℝ}
    (h : ∀ r ∈ Ioo 0 t, ∀ y, u r y ≤ v r y) :
    ouNNVolterra A u t x ≤ ouNNVolterra A v t x := by
  unfold ouNNVolterra
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
  exact lintegral_mono fun y => mul_le_mul_left' (h r hr y) _

theorem ouNNApply_comp {K L : OUENNKernel} {f : ℝ → ℝ≥0∞}
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hL : Measurable (fun p : ℝ × ℝ => L p.1 p.2)) (hf : Measurable f) (x : ℝ) :
    ouNNApply (ouNNComp K L) f x = ouNNApply K (ouNNApply L f) x := by
  have h := ouNNComp_assoc (M := fun y _ => f y) hK hL
    (hf.comp measurable_fst : Measurable (fun p : ℝ × ℝ => f p.1))
  exact congrFun (congrFun h x) 0

/-- Free OU actions compose on any measurable nonnegative initial density. -/
theorem ouNNApply_free_comp {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ouNNApply (ouNNFree s) (ouNNApply (ouNNFree t) f) x = ouNNApply (ouNNFree (s + t)) f x := by
  rw [← ouNNApply_comp
    (measurable_ouNNFree.comp (measurable_const.prodMk measurable_id))
    (measurable_ouNNFree.comp (measurable_const.prodMk measurable_id)) hf x, ouNNFree_comp hs ht]

end SBM

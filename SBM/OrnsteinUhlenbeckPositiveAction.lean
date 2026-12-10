import SBM.OrnsteinUhlenbeckPositiveVolterra
import SBM.PointSourceLogarithmicIntegratingFactor

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- Apply the free OU kernel to a real Gaussian density. -/
noncomputable def ouFreeAction (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, freeOUReferenceKernel t x y * f y ∂pointSourceStandardGaussian

theorem measurable_ouFreeAction {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ => ouFreeAction f p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) := by fun_prop
  have h := (measurable_freeOUReferenceKernel.comp hm).mul (hf.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_freeOU_mul_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f pointSourceStandardGaussian) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => freeOUReferenceKernel t x y * f y) pointSourceStandardGaussian := by
  have ha : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
  have hm : Continuous (fun y : ℝ => freeOUReferenceKernel t x y) := by
    change Continuous ((fun p : ℝ × ℝ => freeOUReferenceKernel t p.1 p.2) ∘ (fun y => (x, y)))
    exact (continuous_freeOUReferenceKernel ht).comp ha
  exact hf.bdd_mul' hm.aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (freeOUReferenceKernel_pos ht x y).le]
      exact freeOUReferenceKernel_le_compact_start ht (le_rfl : |x| ≤ |x|) y)

theorem ofReal_ouFreeAction {f : ℝ → ℝ}
    (hf : Integrable f pointSourceStandardGaussian) (hf₀ : 0 ≤ᵐ[pointSourceStandardGaussian] f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ENNReal.ofReal (ouFreeAction f t x) = ouNNApply (ouNNFree t) (fun y => ENNReal.ofReal (f y)) x := by
  unfold ouFreeAction ouNNApply
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_freeOU_mul_of_integrable hf ht x)
    (hf₀.mono fun y hy => mul_nonneg (freeOUReferenceKernel_pos ht x y).le hy)]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (freeOUReferenceKernel_pos ht x y).le

theorem ouFreeAction_nonneg {f : ℝ → ℝ} (hf₀ : 0 ≤ᵐ[pointSourceStandardGaussian] f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ ouFreeAction f t x :=
  integral_nonneg_of_ae (hf₀.mono fun y hy => mul_nonneg (freeOUReferenceKernel_pos ht x y).le hy)

/-- Integrability and the free action composition law for nonnegative
integrable densities. -/
theorem ouFreeAction_comp {f : ℝ → ℝ} (hf : Measurable f)
    (hfi : Integrable f pointSourceStandardGaussian) (hf₀ : ∀ x, 0 ≤ f x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => freeOUReferenceKernel s x y * ouFreeAction f t y) pointSourceStandardGaussian ∧
      ouFreeAction (ouFreeAction f t) s x = ouFreeAction f (s + t) x := by
  have hpos (y : ℝ) : 0 ≤ freeOUReferenceKernel s x y * ouFreeAction f t y :=
    mul_nonneg (freeOUReferenceKernel_pos hs x y).le (ouFreeAction_nonneg (ae_of_all _ hf₀) ht y)
  have hmeas : Measurable (ouFreeAction f t) := by
    change Measurable ((fun p : ℝ × ℝ => ouFreeAction f p.1 p.2) ∘ fun y => (t, y))
    exact (measurable_ouFreeAction hf).comp (measurable_const.prodMk measurable_id)
  have hn : (∫⁻ y, ENNReal.ofReal (freeOUReferenceKernel s x y * ouFreeAction f t y)
      ∂pointSourceStandardGaussian) = ENNReal.ofReal (ouFreeAction f (s + t) x) := by
    have he (y : ℝ) :
        ENNReal.ofReal (freeOUReferenceKernel s x y * ouFreeAction f t y) =
          ouNNFree s x y * ouNNApply (ouNNFree t) (fun z => ENNReal.ofReal (f z)) y := by
      rw [ENNReal.ofReal_mul (freeOUReferenceKernel_pos hs x y).le,
        ofReal_ouFreeAction hfi (ae_of_all _ hf₀) ht y]
      rfl
    simp_rw [he]
    exact (ouNNApply_free_comp hf.ennreal_ofReal hs ht x).trans
      (ofReal_ouFreeAction hfi (ae_of_all _ hf₀) (add_pos hs ht) x).symm
  have hInt : Integrable (fun y => freeOUReferenceKernel s x y * ouFreeAction f t y)
      pointSourceStandardGaussian := by
    refine ⟨(((measurable_freeOUReferenceKernel.comp (by fun_prop : Measurable
      (fun y : ℝ => (s, x, y)))).mul hmeas).aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hpos), hn]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  have he := (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hpos)).trans hn
  have h₀ : 0 ≤ ouFreeAction (ouFreeAction f t) s x := integral_nonneg hpos
  exact (ENNReal.ofReal_eq_ofReal_iff h₀ (ouFreeAction_nonneg (ae_of_all _ hf₀) (add_pos hs ht) x)).mp he

theorem ofReal_ouKilledAction {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B) {f : ℝ → ℝ}
    (hf : MemLp f 2 pointSourceStandardGaussian) (hf₀ : 0 ≤ᵐ[pointSourceStandardGaussian] f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ENNReal.ofReal (∫ y, ouKilledReferenceKernel F B t x y * f y ∂pointSourceStandardGaussian) =
      ouNNApply (ouNNKilled F B t) (fun y => ENNReal.ofReal (f y)) x := by
  have hk (y : ℝ) : 0 ≤ ouKilledReferenceKernel F B t x y :=
    (mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos ht x y).le).trans
      (ouKilledReferenceKernel_bounds hF hFB ht x y).1
  unfold ouNNApply
  have hkf : Integrable (fun y => ouKilledReferenceKernel F B t x y * f y) pointSourceStandardGaussian :=
    (ouKilledReferenceKernel_row_memLp_two hF hFB ht x).integrable_mul hf
  rw [ofReal_integral_eq_lintegral_ofReal hkf
    (hf₀.mono fun y hy => mul_nonneg (hk y) hy)]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (hk y)

end SBM

import SBM.SelectionPhysicalScreenFeynmanKac
import SBM.SelectionScreenReferenceMoment
import SBM.SelectionProposalPhysicalMoments

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SBM.SelectionPhysicalScreenMoment

open SBM SBM.SelectionPacking SBM.SelectionLimit SBM.SelectionScreenInitialEnvelope
open SBM.SelectionScreenReferenceMoment SBM.SelectionProposalPhysicalMoments
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionPhysicalScreenFeynmanKac
open SBM.SelectionFiniteKernelComparison SBM.SelectionScreenedVariance

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]

/-- Feed the physical perturbation and its signed kernel into the
screen-moment bound. The probabilistic input is the terminal signed
test inequality on the reference field law. -/
theorem physical_reference_screen_lintegral (W : PhysicalBridgeDrivingLaw ν)
    (Q : Measure WeightedProfile) {q ell C b tilt A ζ t x : ℝ}
    (hq : 0 < q) (hell : 0 ≤ ell) (hC : 0 ≤ C) (hb : 0 < b)
    (htilt : 0 ≤ tilt) (hA : 0 ≤ A) (hζ : 0 < ζ) (ht : 1 ≤ t) (ht₂ : t ≤ 2)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (usePrefix : Bool) (k : ℕ)
    {f : ℝ → ℝ} (hfm : Measurable f) (hf : Integrable f) (hf₀ : ∀ y, 0 ≤ f y)
    {V H : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q x V)
    (hH : IsPhysicalScreenPerturbation V H
      (if usePrefix then prefixTest b k x else gaussianTest b (dyadicRadius k) x)
      (dyadicRadius k) (if usePrefix then 0 else ζ) x tilt A)
    (hSigned :
      let G := if usePrefix then prefixTest b k x else gaussianTest b (dyadicRadius k) x
      (∫⁻ w, ENNReal.ofReal (baseDensity q ell w x *
        Real.exp (tilt * ∫ y, G y * fieldValue w y)) ∂Q) ≤ ENNReal.ofReal
          (q^(2*ell) * Real.exp (-(∫ y, f y * (V-H) (t,y))) *
            (∫ y, f y * finitePointSourceKilledHeatKernel (V-H) 0 t x y))) :
    let E := C * (∫ y, f y) * Real.exp (A*tilt*(∫ y, f y)+A*tilt/ζ)
    let L := (A*tilt) * Real.log 3
    let B (w : WeightedProfile) := if usePrefix then
      ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) w x
      else gaussianAverage b (dyadicRadius k) w x
    (∫⁻ w, ENNReal.ofReal (baseDensity q ell w x * Real.exp (tilt * B w)) ∂Q) ≤
      ENNReal.ofReal (E * Real.exp (if usePrefix then L*(k+1) else 0)) := by
  let a := dyadicRadius k
  let z := if usePrefix then (0 : ℝ) else ζ
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _
  have hz : 0 ≤ z := by cases usePrefix <;> simp [z,hζ.le]
  have ht₀ : 0 < t := by linarith
  let D (y : ℝ) := finitePointSourceKilledHeatKernel (V-H) 0 t x y
  let Db (y : ℝ) := finitePointSourceKilledHeatKernel V 0 t x y
  have hD : Measurable D := by
    have h := measurable_perturbed_screen_kernelOn W hq ha hz htilt hA hV hH
      (measurable_const (a := 0)) (measurable_const (a := t))
      (measurable_const (a := x)) measurable_id
    simpa only [D,kernelOn_eq le_rfl ht₀] using h
  have hDb : Measurable Db := by
    have h := measurable_kernelOn W hV.1
      (fun _ hr y => point_source_invSqrt_envelope hq.le hV hr y)
      (measurable_const (a := 0)) (measurable_const (a := t))
      (measurable_const (a := x)) measurable_id
    simpa only [Db,kernelOn_eq le_rfl ht₀] using h
  have hVt : Measurable (fun y => V (t,y)) := hV.1.comp (measurable_const.prodMk measurable_id)
  have hVi : Integrable (fun y => f y * V (t,y)) := by
    refine (hf.mul_const (q*heatKernel t 0)).mono'
      (hfm.mul hVt).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    obtain ⟨h₀,h₁⟩ := hV.2.1 t ht₀ y
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ y) h₀)]
    exact mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero ht₀ _) hq.le)) (hf₀ y)
  have hCmp (y : ℝ) := physical_screen_killed_comparison W hq ha hz htilt hA hV hH ht₀ x y
  have hDbBd (y : ℝ) : 0 ≤ Db y ∧ Db y ≤ C*t^(-(1/2 : ℝ)) *
      min 1 ((q^2*t)^(-ell)) * Real.exp (-((1/3)*(y-x)^2/t)) := by
    refine ⟨(hCmp y).1.le, ?_⟩
    simpa only [Db,kernelOn_eq le_rfl ht₀] using hEnv.centered hq ht₀ hV y
  exact reference_screen_lintegral Q hq hell hC hb (mul_nonneg hA htilt) hζ ht ht₂ usePrefix k
    hfm hf hf₀ hVi (fun y => (hV.2.1 t ht₀ y).1)
    (hH.measurable.comp (measurable_const.prodMk measurable_id))
    (hH.nonneg t) hD hDb hDbBd (hH.envelope t ht₀.le) (fun y => (hCmp y).2) hSigned

end SBM.SelectionPhysicalScreenMoment

import SBM.NonstationaryPointMassHeatSeries
import SBM.PointSourcePhysicalStationaryKernel

open MeasureTheory Set

namespace SBM

/-- Exact conjugation of each stationary OU insertion into a physical
heat insertion with the self-similar coefficient `D(x/√t)/t`. -/
theorem pointMassHeatTerm_selfSimilar_eq_ouKernelTerm (D : ℝ → ℝ)
    (n : ℕ) {a s : ℝ} (ha : 0 < a) (has : a < s) (y x : ℝ) :
    Real.sqrt s *
      pointMassHeatTerm (fun p => D (p.2 / Real.sqrt p.1) / p.1)
        a y n s (Real.sqrt s * x) / heatKernel 1 x =
      ouKernelTerm D n (Real.log s - Real.log a) x (y / Real.sqrt a) := by
  have hs := ha.trans has
  have hS := Real.sqrt_pos.mpr hs
  induction n generalizing s x with
  | zero =>
    have h := freeOUReferenceKernel_physical ha has y (Real.sqrt s * x)
    rw [mul_div_cancel_left₀ _ hS.ne'] at h
    simp only [pointMassHeatTerm, ouKernelTerm]
    rw [← h]
    field_simp [(heatKernel_pos zero_lt_one x).ne', hS.ne']
  | succ n ih =>
    rw [pointMassHeatTerm, heatDuhamel_logarithmic_conjugation _ ha has,
      ouKernelTerm, ouKernelInsertion]
    let l := Real.log a
    let t := Real.log s - l
    let g (r : ℝ) := ∫ z,
      freeOUReferenceKernel (Real.log s - r) x z * D z *
        ouKernelTerm D n (r - l) z (y / Real.sqrt a) ∂pointSourceStandardGaussian
    have ht : 0 < t := sub_pos.mpr (Real.log_lt_log ha has)
    have hshift : (∫ r in Ioo l (Real.log s), g r) = ∫ r in Ioo 0 t, g (r + l) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (Real.log_le_log ha has.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
    calc
      _ = ∫ r in Ioo l (Real.log s), g r := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        unfold g
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          have har : a < Real.exp r := (Real.log_lt_iff_lt_exp ha).mp hr.1
          have hr₀ := Real.exp_pos r
          have hz := ih har z hr₀ (Real.sqrt_pos.mpr hr₀)
          rw [Real.log_exp] at hz
          simp only [logarithmicHeatProfile, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hr₀).ne']
          rw [← hz]
          field_simp [(heatKernel_pos zero_lt_one z).ne', hr₀.ne']
      _ = _ := by
        rw [hshift]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
        simp only [g, add_sub_cancel_right, show Real.log s - (r + l) = t - r by dsimp [t]; ring]
        rfl

/-- The stationary physical kernel is the exponentially damped series with
the positive bonus `(B-F(x/√t))/t`. The term conversion incorporates the
physical heat-kernel normalization and the logarithmic time Jacobian. -/
theorem pointSourcePhysicalStationaryKernel_eq_dampedSeries (F : ℝ → ℝ)
    {B a s : ℝ} (ha : 0 < a) (has : a < s) (y z : ℝ) :
    pointSourcePhysicalStationaryKernel F B a s y z =
      Real.exp (-(B * (Real.log s - Real.log a))) *
        pointMassHeatSeries (fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1) a y s z := by
  have hS := Real.sqrt_pos.mpr (ha.trans has)
  let x := z / Real.sqrt s
  have hx : Real.sqrt s * x = z := by dsimp [x]; field_simp
  have h (n : ℕ) :
      pointMassHeatTerm (fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1) a y n s z =
        (heatKernel 1 x / Real.sqrt s) *
          ouKernelTerm (fun z => B - F z) n (Real.log s - Real.log a) x (y / Real.sqrt a) := by
    have hh := pointMassHeatTerm_selfSimilar_eq_ouKernelTerm (fun z => B - F z) n ha has y x
    rw [hx] at hh
    rw [← hh]
    field_simp [hS.ne', (heatKernel_pos zero_lt_one x).ne']
  simp only [pointSourcePhysicalStationaryKernel, ouKilledReferenceKernel, pointMassHeatSeries,
    h, tsum_mul_left, x]
  ring

end SBM

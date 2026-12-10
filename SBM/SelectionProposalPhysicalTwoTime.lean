import SBM.SelectionProposalPhysicalMoments
import SBM.SelectionProposalTemperedPairing

open MeasureTheory Set
open SBM SBM.SelectionFinitePointMild SBM.SelectionFiniteKernelComparison SBM.SelectionScreenedVariance

namespace SBM.SelectionProposalPhysicalMoments

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

open SBM.SelectionTwoTimeLaplace SBM.SelectionLimit

private theorem measurable_profile_field {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]
    {Z : Ω → WeightedProfile} (hZ : Measurable Z) :
    Measurable (fun p : Ω × ℝ => fieldValue (Z p.1) p.2) := by
  have hMap : Measurable (fun p : Ω × ℝ => (Z p.1,p.2)) :=
    (hZ.comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_apply] using continuous_fieldValue.measurable.comp hMap

private theorem measurable_profile_value {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]
    {Z : Ω → WeightedProfile} (hZ : Measurable Z) (z : ℝ) :
    Measurable (fun p => fieldValue (Z p) z) := by
  have hm : Measurable (fun w : WeightedProfile => fieldValue w z) :=
    (continuous_fieldValue.comp (continuous_id.prodMk continuous_const)).measurable
  simpa only [Function.comp_apply] using hm.comp hZ

set_option maxHeartbeats 600000 in
/-- The earlier mixed estimate and the future Laplace law give the
physical two-time bound with the same kernel exponent. The future
logarithm uses the actual field profile as its test, and the Gaussian
weighted bound justifies differentiation for that profile. -/
theorem physical_two_time_proposal_upper (W : PhysicalBridgeDrivingLaw ν)
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace WeightedProfile]
    [OpensMeasurableSpace WeightedProfile] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Z : Ω → WeightedProfile} (hmZ : @Measurable Ω WeightedProfile m _ Z)
    {Y : Ω → ℝ} (hY : @Measurable Ω ℝ m₀ _ Y) (hYi : Integrable Y μ) (hY₀ : 0 ≤ᵐ[μ] Y)
    {t u q ell C x y : ℝ} (ht : 1 ≤ t) (hu : 0 < u) (hq : 0 < q)
    (hell : 1/2 < ell) (hC : 0 ≤ C) (hEnv : PhysicalSingleProposalEnvelope ell C)
    {f : ℝ → ℝ} (hf : Integrable f) (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B)
    (hZi : Integrable (fun p => fieldValue (Z p) x) μ)
    (hZZ : ∀ z, Integrable (fun p => fieldValue (Z p) x * fieldValue (Z p) z) μ)
    {U : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ z r, 0 ≤ r → ∀ s ≥ 0, IsFinitePointLimit
      (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s)
      (fun b => if b then z else x) (U z r s))
    (hEarly : ∀ z r, q ≤ r → ∀ s ≥ 0,
      (∫ p, Real.exp (-(r * fieldValue (Z p) x + s * fieldValue (Z p) z)) ∂μ) =
        Real.exp (-(∫ w, f w * U z r s (t,w))))
    {T : ℝ → ℝ × ℝ → ℝ} (hT : ∀ r ≥ q, IsPointSourceLimit r y (T r))
    (hFuture : ∀ r ≥ q, μ[(fun p => Real.exp (-(r * Y p))) | m] =ᵐ[μ]
      fun p => Real.exp (-(∫ z, fieldValue (Z p) z * T r (u,z))))
    :
    let L := fun p => q ^ (2*ell) * fieldValue (Z p) x * Real.exp (-(q*fieldValue (Z p) x))
    let Cmix := C * (∫ z, f z) * C * ((∫ z, f z) + (2 + 1/(ell-1/2)))
    (∫ p, L p * (q ^ (2*ell) * Y p * Real.exp (-(q*Y p))) ∂μ) ≤
      ((C * Real.sqrt (Real.pi / (1/3))) * u^(-ell)) *
        (Cmix * (q⁻¹ + |x-y| + Real.sqrt (u/(2*(1/3))))) := by
  letI : MeasurableSpace Ω := m₀
  let X (p : Ω) := fieldValue (Z p) x
  let Q := q ^ (2*ell)
  let L (p : Ω) := Q * X p * Real.exp (-(q*X p))
  let Cmix := C * (∫ z, f z) * C * ((∫ z, f z) + (2 + 1/(ell-1/2)))
  let k (z : ℝ) := kernelOn (T q) 0 u y z
  let V (r : ℝ) (p : Ω) := ∫ z, fieldValue (Z p) z * T r (u,z)
  let D (p : Ω) := ∫ z, k z * fieldValue (Z p) z
  have hmField : @Measurable (Ω × ℝ) ℝ (@Prod.instMeasurableSpace _ _ m _) _
      (fun p => fieldValue (Z p.1) p.2) :=
    @measurable_profile_field Ω m _ _ Z hmZ
  have hmX (z : ℝ) : @Measurable Ω ℝ m _ (fun p => fieldValue (Z p) z) :=
    @measurable_profile_value Ω m _ _ Z hmZ z
  have hZm : @Measurable Ω WeightedProfile m₀ _ Z := hmZ.mono hm le_rfl
  have hField : @Measurable (Ω × ℝ) ℝ (@Prod.instMeasurableSpace _ _ m₀ _) _
      (fun p => fieldValue (Z p.1) p.2) := @measurable_profile_field Ω m₀ _ _ Z hZm
  have hLm : StronglyMeasurable[m] L := by
    letI : MeasurableSpace Ω := m
    exact (((hmX x).const_mul Q).mul ((hmX x).const_mul q).neg.exp).stronglyMeasurable
  have hL₀ (p : Ω) : 0 ≤ L p :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hq.le _) (fieldValue_nonneg ..)) (Real.exp_pos _).le
  have hLB (p : Ω) : L p ≤ Q/q := by
    have h : q * X p ≤ Real.exp (q * X p) := by linarith [Real.add_one_le_exp (q * X p)]
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(q * X p))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
    apply (le_div_iff₀ hq).mpr
    calc
      L p * q = Q * (q * X p * Real.exp (-(q * X p))) := by dsimp [L]; ring
      _ ≤ Q * 1 := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hq.le _)
      _ = Q := mul_one _
  have hmk : Measurable k := by
    refine measurable_kernelOn W (hT q le_rfl).1 (B := q*kernelConstant) ?_
      measurable_const measurable_const measurable_const measurable_id
    intro r hr z
    rw [abs_of_nonneg ((hT q le_rfl).2.1 r hr z).1, mul_assoc]
    change T q (r,z) ≤ q * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹)
    rw [← finiteHeat_kernel_zero_invSqrt hr]
    exact ((hT q le_rfl).2.1 r hr z).2.trans
      (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq.le)
  have hD : @Measurable Ω ℝ m _ D := by
    letI : MeasurableSpace Ω := m
    exact ((hmk.comp measurable_snd).mul hmField).stronglyMeasurable.integral_prod_right'.measurable
  have hV (r : ℝ) (hr : q ≤ r) : @Measurable Ω ℝ m _ (V r) := by
    letI : MeasurableSpace Ω := m
    exact (hmField.mul ((hT r hr).1.comp
      (measurable_const.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hV₀ : 0 ≤ᵐ[μ] V q := ae_of_all _ fun p =>
    integral_nonneg fun z => mul_nonneg (fieldValue_nonneg ..) ((hT q le_rfl).2.1 u hu z).1
  have hik (z : ℝ) : 0 ≤ k z ∧ k z ≤ C * u ^ (-(1/2 : ℝ)) *
      min 1 ((q^2*u)^(-ell)) * Real.exp (-((1/3) * (y-z)^2/u)) := by
    have hb := hEnv.centered hq hu (hT q le_rfl) z
    rw [show (z-y)^2 = (y-z)^2 by ring] at hb
    refine ⟨?_, hb⟩
    rw [show k z = finitePointSourceKilledHeatKernel (T q) 0 u y z from kernelOn_eq le_rfl hu y z]
    have hcV : IsPointSourceLimit q 0 (heatCoordinateShift 0 y (T q)) := by
      simpa only [sub_self] using (hT q le_rfl).spatial_shift y
    have hp := finitePointSourceKilledHeatKernel_mem_Icc_free hq.le le_rfl hu hcV 0 (z-y)
    rw [finitePointSourceKilledHeatKernel_coordinate_shift, add_zero, add_zero, zero_add, sub_add_cancel] at hp
    exact hp.1
  have hearly (z : ℝ) :
      Integrable (fun p => L p * fieldValue (Z p) z) μ ∧
      (∫ p, L p * fieldValue (Z p) z ∂μ) ≤ Cmix * (q⁻¹+|z-x|) := by
    have hu' (r : ℝ) (hr : 0 ≤ r) (s : ℝ) (hs : 0 ≤ s) := hU z r hr s hs
    have h := atomic_one_point_upper W ((hmX x).mono hm le_rfl) ((hmX z).mono hm le_rfl)
      (ae_of_all _ fun p => fieldValue_nonneg (Z p) x) (ae_of_all _ fun p => fieldValue_nonneg (Z p) z)
      hZi (hZZ z) (show false ≠ true by decide) ht hq hell hC hu' hf hfm hf₀ hfB (hEarly z) hEnv
    exact h.2
  have hTemperedTest : ∀ᵐ p ∂μ, HasDerivWithinAt (fun r => V r p) (D p) (Ici q) q :=
    ae_of_all _ (fun p => pointSource_tempered_test_derivative hq.le hu hT (Z p))
  have hInt : 0 ≤ ∫ z, f z := integral_nonneg (fun z => hf₀ z)
  have hDen : 0 < ell-1/2 := sub_pos.mpr hell
  exact two_time_density_le (V := V) (D := D) (k := k)
    (U := fun p z => fieldValue (Z p) z) (x := x) (y := y) (ell := ell) (C := Cmix) (K := C) hm hY hYi hY₀ hLm hL₀ hLB hq hu (by norm_num : 0 < (1/3 : ℝ))
    hC (by dsimp [Cmix]; positivity) hV hV₀ hD hFuture hTemperedTest hField
    (fun p z => fieldValue_nonneg (Z p) z) hik (ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun p => integrable_heatKernel_fieldValue (Z p) (by positivity) y)
    (fun z => (hearly z).1) (fun z => (hearly z).2)

end SBM.SelectionProposalPhysicalMoments

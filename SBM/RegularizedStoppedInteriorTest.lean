import SBM.RegularizedResponseMovingTest
import SBM.StoppedMovingTestExpectation
import SBM.StoppedSpatialPrimitive

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 3000000 in
/-- The stopped moving cutoff on the actual four-field comparison
has the source and generator expectation under the reference selected law. -/
theorem PrescribedRegularizedMildOn.stopped_moving_response_le
    {η a t T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t) (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c d e u v w y : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (X : PrescribedRegularizedMildOn W η T f d w) (Y : PrescribedRegularizedMildOn W η T f e y)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2))
    (he : Measurable[F.predictable] (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hdi : Integrable (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2) (P.prod intensity))
    (hei : Integrable (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2) (P.prod intensity))
    {ψ ψt : ℝ → ℝ → ℝ}
    (hψ : Continuous (fun p : SpaceTime => ψ p.1 p.2))
    (hψt : Continuous (fun p : SpaceTime => ψt p.1 p.2))
    (hLap : Continuous (fun p : SpaceTime => deriv (deriv (ψ p.1)) p.2))
    (hDiff : ∀ r, ContDiff ℝ 2 (ψ r))
    (hTime : ∀ r x, HasDerivAt (fun s => ψ s x) (ψt r x) r)
    {B BD L K R : ℝ} (hB : ∀ r x, |ψ r x| ≤ B) (hD : ∀ r x, |ψt r x| ≤ BD)
    (hL : ∀ r x, |deriv (ψ r) x| ≤ L) (hK : ∀ r x, |deriv (deriv (ψ r)) x| ≤ K)
    (hSupport : ∀ r x, R < |x| → ψ r x = 0 ∧ ψt r x = 0 ∧ deriv (deriv (ψ r)) x = 0)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτa : ∀ ω, a ≤ τ ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0) :
    let P₀ := P[|E]
    let G (r x : ℝ) := ψt r x + deriv (deriv (ψ r)) x / 2
    let D (ω : Ω) (r x : ℝ) := (u ω r x - v ω r x) + (w ω r x - y ω r x)
    let S (ω : Ω) (r x : ℝ) := (b ω r x - c ω r x) + (d ω r x - e ω r x)
    let J (r : ℝ) (ω : Ω) := ∫ x, ψ r x * D ω r x
    (∀ r x, 0 ≤ ψ r x) →
    (∀ r ∈ Icc a t, ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 0 ≤ D ω r x) →
    (∀ᵐ ω ∂P₀, ∀ᵐ x ∂volume, D ω a x = 0) →
    let ν := volume.restrict (Ioc a t)
    Integrable (fun z : Ω × SpaceTime => ψ z.2.1 z.2.2 * S z.1 z.2.1 z.2.2) (P.prod (ν.prod volume)) ∧
    Integrable (fun z : Ω × SpaceTime => G z.2.1 z.2.2 * D z.1 z.2.1 z.2.2) (P.prod (ν.prod volume)) ∧
    Integrable ({ω | t < τ ω}.indicator (J t)) P₀ ∧
      (∫ ω in {ω | t < τ ω}, J t ω ∂P₀) ≤
        (∫ ω, (∫ r in a..t, if r ≤ τ ω then ∫ x, ψ r x * S ω r x else 0) ∂P₀) +
        ∫ ω, (∫ r in a..t, if r ≤ τ ω then ∫ x, G r x * D ω r x else 0) ∂P₀ := by
  intro P₀ G D S J hψ₀ hPos hZero ν
  have haT := hat.trans htT
  obtain ⟨g, hg, hRI, hJ⟩ := U.exists_response_moving_test_process hη ha haT hf hfI
    V X Y hb hc hd he hbi hci hdi hei hψ hψt hLap hDiff hTime hB hD hL hK hSupport
  have hG₀ (p : Ω × SpaceTime) (hp : p.2.1 < a) : g.val p = 0 := by
    rw [hg]
    change movingHeatTestMultiplier ψ a T p.2 * _ = _
    unfold movingHeatTestMultiplier
    rw [indicator_of_notMem, zero_mul]
    exact fun h => hp.not_ge h.1.1.1
  let s (p : Ω × SpaceTime) := ψ p.2.1 p.2.2 * S p.1 p.2.1 p.2.2
  let q (p : Ω × SpaceTime) := G p.2.1 p.2.2 * D p.1 p.2.1 p.2.2
  have hI : Integrable s (P.prod (ν.prod volume)) := by
    have hμ : intensity.restrict (Ioc a t ×ˢ (univ : Set ℝ)) = ν.prod volume :=
      intensity_restrict_interval ha.le
    have hS : Integrable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) (P.prod intensity) :=
      (hbi.sub hci).add (hdi.sub hei)
    have hProd : Integrable s (P.prod intensity) :=
      hS.bdd_mul (hψ.measurable.comp measurable_snd).aestronglyMeasurable
        ⟨B, fun z => by simpa only [Real.norm_eq_abs] using hB z.2.1 z.2.2⟩
    rw [← hμ]
    have hdom : P.prod (intensity.restrict (Ioc a t ×ˢ (univ : Set ℝ))) ≤ P.prod intensity :=
      Measure.le_iff.mpr fun A hA => by
        rw [Measure.prod_apply hA, Measure.prod_apply hA]
        exact lintegral_mono fun _ => Measure.restrict_le_self _
    exact hProd.mono_measure hdom
  let Bgen (x : ℝ) : ℝ := (Icc (-R) R).indicator (fun _ => BD + K / 2) x
  have hBi : Integrable Bgen := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp [Real.volume_Icc]))
  have hGm : Continuous (fun p : SpaceTime => G p.1 p.2) := hψt.add (hLap.div_const _)
  have hBound (r x : ℝ) : |G r x| ≤ Bgen x := by
    by_cases hx : x ∈ Icc (-R) R
    · rw [show Bgen x = BD + K / 2 from indicator_of_mem hx _]
      refine (abs_add_le _ _).trans (add_le_add (hD r x) ?_)
      rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact div_le_div_of_nonneg_right (hK r x) (by norm_num)
    · have hx' := lt_of_not_ge fun h => hx (abs_le.mp h)
      have he := hSupport r x hx'
      simp [Bgen, hx, G, he.2.1, he.2.2]
  have hQ : Integrable q (P.prod (ν.prod volume)) := by
    have hA {z v : Field Ω} (hv : PrescribedRegularizedMildOn W η T f z v) :
        Integrable (fun p : Ω × SpaceTime => G p.2.1 p.2.2 * v p.1 p.2.1 p.2.2)
          (P.prod (ν.prod volume)) :=
      hv.integrable_moving_pairing_prod ha.le htT hGm.measurable hBi (fun p => hBound p.1 p.2)
    refine (((hA U).sub (hA V)).add ((hA X).sub (hA Y))).congr (ae_of_all _ fun p => ?_)
    simp only [q, D, Pi.add_apply, Pi.sub_apply]
    ring
  have hτm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hSource := integrable_stopped_spatial_primitive hat hτm hEP hI
  have hGenerator := integrable_stopped_spatial_primitive hat hτm hEP hQ
  have hP₀P : P₀ ≪ P := cond_absolutelyContinuous
  refine ⟨hI, hQ, ?_⟩
  apply W.integral_surviving_moving_test_le ha.le hat htT hτ hτa hE hEP g hG₀ J
    (fun ω r => ∫ x, s (ω,r,x) + q (ω,r,x))
  · filter_upwards [hRI] with ω hω
    exact hω.mono_set (by rw [uIcc_of_le hat, uIcc_of_le haT]; exact Icc_subset_Icc_right htT)
  · intro r hr
    exact hJ r ⟨hr.1, hr.2.trans htT⟩
  · intro r hr
    filter_upwards [hPos r hr] with ω hw
    exact integral_nonneg_of_ae (hw.mono fun x hx => mul_nonneg (hψ₀ r x) hx)
  · filter_upwards [hZero] with ω hw
    exact (integral_congr_ae (hw.mono fun x hx => by
      change ψ a x * D ω a x = 0
      rw [hx, mul_zero])).trans (integral_zero _ _)
  · exact hSource
  · exact hGenerator
  · exact hP₀P.ae_le (stopped_spatial_primitive_add hat hτm hI hQ)

end SBM

import SBM.PredictableOccupation
import SBM.PredictableStopping

open MeasureTheory ProbabilityTheory Filter Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Fixed-site almost-sure agreement up to a stopping time gives
simultaneous agreement of the accumulated occupation rates through
that stopping time. The spatial and temporal exceptional sets are
removed by Fubini. -/
theorem StochasticBasis.occupationPrimitive_ae_eq_throughStoppingTime_randomWeight
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    {s T : ℝ} (hs : 0 ≤ s) (hτT : ∀ ω, τ ω ≤ T)
    {u v : Field Ω}
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hv : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (he : ∀ r > 0, r ≤ T → ∀ y, ∀ᵐ ω ∂P, r ≤ τ ω → u ω r y = v ω r y)
    (η : ℝ) (w : Ω → ℝ → ℝ) {G H : Ω → ℝ → ℝ}
    (hG : ∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, w ω y * regularizedCoeff η (u ω r y))
    (hH : ∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, w ω y * regularizedCoeff η (v ω r y)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc s (τ ω), (∫ r in s..t, G ω r) = ∫ r in s..t, H ω r := by
  let μ : Measure ℝ := volume.restrict (Ioc s T)
  let ν : Measure SpaceTime := μ.prod volume
  let R (z : Ω × SpaceTime) : Prop := z.2.1 ≤ τ z.1 → u z.1 z.2.1 z.2.2 = v z.1 z.2.1 z.2.2
  have hRm : MeasurableSet {z | R z} := by
    have hstop : MeasurableSet {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} :=
      F.predictable_le _ (F.predictable_throughStoppingTime hτ hτ₀)
    rw [show {z | R z} = {z | z.2.1 ≤ τ z.1}ᶜ ∪
      {z | u z.1 z.2.1 z.2.2 = v z.1 z.2.1 z.2.2} from by
        ext z
        exact imp_iff_not_or]
    exact hstop.compl.union (measurableSet_eq_fun (hu.mono F.predictable_le le_rfl)
      (hv.mono F.predictable_le le_rfl))
  have hp : ∀ᵐ p ∂ν, p.1 ∈ Ioc s T := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).mpr
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => ae_of_all _ fun _ => hr
  have hR : ∀ᵐ z ∂P.prod ν, R z := by
    apply (Measure.ae_prod_iff_ae_ae hRm).mpr
    exact (Measure.ae_ae_comm hRm).mpr
      (hp.mono fun p hr => he p.1 (hs.trans_lt hr.1) hr.2 p.2)
  have houter := (Measure.ae_prod_iff_ae_ae hRm).mp hR
  filter_upwards [houter, hG, hH] with ω hω hGω hHω
  have hsect : MeasurableSet {p : SpaceTime | R (ω, p)} :=
    measurable_prodMk_left hRm
  have inner := (Measure.ae_prod_iff_ae_ae hsect).mp hω
  intro t ht
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  have hinner := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (ht.2.trans (hτT ω))) inner
  filter_upwards [hinner, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
    with r hr hrt
  rw [hGω, hHω]
  apply integral_congr_ae
  exact hr.mono fun y h => by
    change r ≤ τ ω → u ω r y = v ω r y at h
    exact congrArg (fun value => w ω y * regularizedCoeff η value) (h (hrt.2.trans ht.2))


/-- Fixed-site stopped agreement transfers to the primitive of a
deterministic spatial occupation weight. -/
theorem StochasticBasis.occupationPrimitive_ae_eq_throughStoppingTime
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    {s T : ℝ} (hs : 0 ≤ s) (hτT : ∀ ω, τ ω ≤ T)
    {u v : Field Ω}
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hv : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (he : ∀ r > 0, r ≤ T → ∀ y, ∀ᵐ ω ∂P, r ≤ τ ω → u ω r y = v ω r y)
    (η : ℝ) (w : ℝ → ℝ) {G H : Ω → ℝ → ℝ}
    (hG : ∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, w y * regularizedCoeff η (u ω r y))
    (hH : ∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, w y * regularizedCoeff η (v ω r y)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc s (τ ω), (∫ r in s..t, G ω r) = ∫ r in s..t, H ω r :=
  F.occupationPrimitive_ae_eq_throughStoppingTime_randomWeight hτ hτ₀ hs hτT hu hv he η
    (fun _ => w) hG hH

end SBM

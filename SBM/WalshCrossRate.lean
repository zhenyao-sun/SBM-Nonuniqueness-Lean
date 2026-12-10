import SBM.WalshEnergy
import SBM.PredictableConvolution

open MeasureTheory Set Function Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Spatially integrated cross product at a deterministic time. -/
noncomputable def PredictableL2.crossRate (g h : PredictableL2 F) (ω : Ω) (r : ℝ) : ℝ :=
  ∫ y : ℝ, g.val (ω, r, y) * h.val (ω, r, y)

omit [IsProbabilityMeasure P] in
theorem PredictableL2.measurable_crossRate (g h : PredictableL2 F) :
    Measurable (uncurry (g.crossRate h)) := by
  have hm : Measurable (fun z : (Ω × ℝ) × ℝ => (z.1.1, z.1.2, z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hp := ((g.predictable.mul h.predictable).mono F.predictable_le le_rfl).comp hm
  exact hp.stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure P] in
theorem PredictableL2.measurable_crossRate_eval (g h : PredictableL2 F) {r : ℝ} (hr : 0 < r) :
    Measurable[F.filtration r] (fun ω => g.crossRate h ω r) := by
  have hm := (g.restrictTime_measurable_prod r).mul (h.restrictTime_measurable_prod r)
  let G := g.val
  let H := h.val
  letI : MeasurableSpace Ω := F.filtration r
  have hmap : Measurable (fun p : Ω × ℝ => (p.1, r, p.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hprod : Measurable (fun p : Ω × ℝ => G (p.1, r, p.2) * H (p.1, r, p.2)) := by
    convert hm.comp hmap using 1
    funext p
    have hs : (p.1, r, p.2) ∈ timeCut Ω r := ⟨mem_univ _, ⟨hr, le_rfl⟩, mem_univ _⟩
    simp only [Function.comp_apply, PredictableL2.restrictTime, PredictableL2.restrict, Set.indicator_of_mem hs, G, H]
  change Measurable (fun ω => ∫ y : ℝ, G (ω, r, y) * H (ω, r, y))
  exact hprod.stronglyMeasurable.integral_prod_right'.measurable

private theorem intensity_restrict_interval {s t : ℝ} (hs : 0 ≤ s) :
    intensity.restrict (Ioc s t ×ˢ (univ : Set ℝ)) = (volume.restrict (Ioc s t)).prod volume := by
  rw [intensity_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Ioc]
  rw [inter_eq_left.mpr (show Ioc s t ⊆ Ioi 0 from fun _ hp => hs.trans_lt hp.1)]

theorem PredictableL2.integrable_crossRate (g h : PredictableL2 F) {s t : ℝ} (hs : 0 ≤ s) :
    Integrable (uncurry (g.crossRate h)) (P.prod (volume.restrict (Ioc s t))) := by
  let ν : Measure ℝ := volume.restrict (Ioc s t)
  have hI : Integrable (fun z => g.val z * h.val z) (P.prod (ν.prod volume)) := by
    have hμ : P.prod (ν.prod volume) =
        (P.prod intensity).restrict ((univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, intensity_restrict_interval hs]
    rw [hμ]
    exact (g.squareIntegrable.integrable_mul h.squareIntegrable).integrableOn
  have hcomp := (measurePreserving_prodAssoc P ν (volume : Measure ℝ)).integrable_comp_of_integrable hI
  exact hcomp.integral_prod_left

theorem PredictableL2.crossEnergy_ae_eq_integral_crossRate (g h : PredictableL2 F) {t : ℝ}
    (ht : 0 ≤ t) : g.crossEnergy h t =ᵐ[P] fun ω => ∫ r in (0 : ℝ)..t, g.crossRate h ω r := by
  have hI := g.squareIntegrable.integrable_mul h.squareIntegrable
  filter_upwards [hI.prod_right_ae] with ω hω
  let f (p : SpaceTime) := g.val (ω, p) * h.val (ω, p)
  let S := Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ)
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hMeas : IntegrableOn f S intensity := hω.integrableOn
  have hEq : g.crossEnergy h t ω = ∫ p in S, f p ∂intensity := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    by_cases hp : p ∈ S
    · have hx : (ω, p) ∈ timeCut Ω t := ⟨mem_univ _, hp⟩
      simp [PredictableL2.restrictTime, PredictableL2.restrict, Set.indicator_of_mem hx,
        Set.indicator_of_mem hp, f]
    · have hx : (ω, p) ∉ timeCut Ω t := fun hh => hp hh.2
      simp [PredictableL2.restrictTime, PredictableL2.restrict, Set.indicator_of_notMem hx,
        Set.indicator_of_notMem hp]
  rw [hEq, intervalIntegral.integral_of_le ht]
  change (∫ p, f p ∂intensity.restrict S) = _
  rw [intensity_restrict_interval (s := 0) (t := t) le_rfl]
  apply integral_prod
  rw [← intensity_restrict_interval (s := 0) (t := t) le_rfl]
  exact hMeas

end SBM

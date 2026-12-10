import SBM.CriticalGapEntropyTest
import SBM.FrozenShiftedScalarTest

open MeasureTheory Filter Set Function

namespace SBM
open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Apply the entropy test to deterministic observations of a frozen
scalar pairing, with only an almost-sure initial bound. -/
theorem WhiteNoise.expected_frozen_critical_entropy (W : WhiteNoise F)
    {a T K₀ ν H : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hK : 0 ≤ K₀) (hν : 0 < ν)
    (g : PredictableL2 F) (X E b v : ℝ → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable[F.filtration (a + t)] (X t))
    (hE : Adapted (reindexFiltration F.filtration (frozenSlabTime a T) (monotone_frozenSlabTime a T)) E)
    (hEc : ∀ ω, Continuous (fun t => E t ω))
    (hInit : ∀ᵐ ω ∂P, |X 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀)
    (hbm : Measurable (uncurry b)) (hvm : Measurable (uncurry v))
    (hb : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hv : Integrable (fun z : Ω × ℝ => v z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hCap : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E r ω ∧ v r ω ∈ Icc 0 (E r ω))
    (hEq : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      X t ω = X 0 ω + (W.walshProcess g (a + t) ω - W.walshProcess g a ω) +
        ∫ s in Ioc 0 t, b s ω)
    (hBracket : ∀ t ∈ Icc 0 T,
      (fun ω => g.crossEnergy g (a + t) ω - g.crossEnergy g a ω) =ᵐ[P]
        fun ω => ∫ s in Ioc 0 t, v s ω) :
    (∫ ω, criticalEntropyTest ν H (X T ω) ∂P) =
      (∫ ω, criticalEntropyTest ν H (X 0 ω) ∂P) +
      ∫ r in Ioc 0 T, ∫ ω, criticalEntropySlope ν H (X r ω) * b r ω +
        criticalEntropyCurvature ν H (X r ω) * v r ω / 2 ∂P := by
  obtain ⟨Y, M, A, hYa, hM, hA, hYc, hMc, hAc, hZeros, hYe, _, hPath⟩ :=
    W.exists_frozen_shifted_scalar_test ha hT g X b v hX hb hv hEq hBracket
  let F' := reindexFiltration F.filtration (frozenSlabTime a T) (monotone_frozenSlabTime a T)
  let S := {ω | |X 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀}
  have hS : ∀ᵐ ω ∂P, ω ∈ S := hInit
  have hFS (t : ℝ) : MeasurableSet[F' t] S := by
    have hAt : a ≤ frozenSlabTime a T t := le_add_of_nonneg_right (le_min hT (le_max_left _ _))
    have hXm₀ := (hX 0 ⟨le_rfl, hT⟩)
    rw [add_zero] at hXm₀
    have hEm₀ : Measurable[F.filtration a] (E 0) := by
      simpa [F', reindexFiltration, frozenSlabTime, min_eq_right hT] using (hE 0).measurable
    have hmX : Measurable[F' t] (fun ω => |X 0 ω|) :=
      continuous_abs.measurable.comp (hXm₀.mono (F.filtration.mono hAt) le_rfl)
    have hmE : Measurable[F' t] (E 0) := hEm₀.mono (F.filtration.mono hAt) le_rfl
    exact (measurableSet_le hmX measurable_const).inter (measurableSet_le hmE measurable_const)
  let Y' (t : ℝ) := S.indicator (Y t)
  let E' (t : ℝ) := S.indicator (E t)
  have hY'a : Adapted F' Y' := fun t => ((hYa t).measurable.indicator (hFS t)).stronglyMeasurable
  have hE'a : Adapted F' E' := fun t => ((hE t).measurable.indicator (hFS t)).stronglyMeasurable
  have hY'c (ω : Ω) : Continuous (fun t => Y' t ω) := by
    by_cases hω : ω ∈ S <;> simp [Y', hω, hYc ω, continuous_const]
  have hE'c (ω : Ω) : Continuous (fun t => E' t ω) := by
    by_cases hω : ω ∈ S <;> simp [E', hω, hEc ω, continuous_const]
  have hY'₀ (ω : Ω) : M 0 ω = 0 ∧ |Y' 0 ω| ≤ K₀ ∧ E' 0 ω ≤ K₀ := by
    refine ⟨(hZeros ω).2.1, ?_⟩
    by_cases hω : ω ∈ S
    · simpa only [Y', E', indicator_of_mem hω, (hZeros ω).1] using hω
    · simp [Y', E', hω, hK]
  have hY'e (t : ℝ) (ht : t ∈ Icc 0 T) : Y' t =ᵐ[P] X t := by
    filter_upwards [hS, hYe t ht] with ω hω hEq
    simpa only [Y', indicator_of_mem hω] using hEq
  have hCap' : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E' r ω ∧ v r ω ∈ Icc 0 (E' r ω) := by
    filter_upwards [hS, hCap] with ω hω h
    simpa only [E', indicator_of_mem hω] using h
  have hPath' : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      Y' t ω = Y' 0 ω + M t ω + (∫ r in Ioc 0 t, b r ω) ∧ A t ω = ∫ r in Ioc 0 t, v r ω := by
    filter_upwards [hS, hPath] with ω hω h
    simpa only [Y', indicator_of_mem hω] using h
  have h := expected_criticalEntropyTest_ito (H := H) hT hν hK Y' M A E' b v hY'a hE'a hM hA hY'c hMc hAc hE'c hY'₀
    hbm hvm hb hv hCap' hPath'
  have hEnd (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ ω, criticalEntropyTest ν H (Y' t ω) ∂P) = ∫ ω, criticalEntropyTest ν H (X t ω) ∂P :=
    integral_congr_ae ((hY'e t ht).mono fun ω hω => by simp only [hω])
  have hDrift : (∫ r in Ioc 0 T, ∫ ω, criticalEntropySlope ν H (Y' r ω) * b r ω +
        criticalEntropyCurvature ν H (Y' r ω) * v r ω / 2 ∂P) =
      ∫ r in Ioc 0 T, ∫ ω, criticalEntropySlope ν H (X r ω) * b r ω +
        criticalEntropyCurvature ν H (X r ω) * v r ω / 2 ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with r hr
    exact integral_congr_ae ((hY'e r (Ioc_subset_Icc_self hr)).mono fun ω hω => by simp only [hω])
  simpa only [hEnd T ⟨hT, le_rfl⟩, hEnd 0 ⟨le_rfl, hT⟩, hDrift] using h

end SBM

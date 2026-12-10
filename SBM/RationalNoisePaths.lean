import SBM.GlobalSpatialNoiseProcess
import SBM.ShiftedRectangleValue
import SBM.TemperedJointLawTightness
import SBM.AuxiliaryNoiseProduct

open MeasureTheory Set Function TopologicalSpace

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

noncomputable instance : MeasurableSpace C(Ici (0 : ℝ), ℝ) := borel _

instance : BorelSpace C(Ici (0 : ℝ), ℝ) := ⟨rfl⟩

/-- A map to a continuous nonnegative-time path is measurable when
all its time evaluations are measurable. -/
theorem measurable_continuousNoisePath_of_eval {Ω : Type} [MeasurableSpace Ω]
    (f : Ω → C(Ici (0 : ℝ), ℝ)) (hf : ∀ t, Measurable (fun ω => f ω t)) : Measurable f := by
  letI : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, mem_Ici.mpr le_rfl⟩⟩
  let d := denseSeq (Ici (0 : ℝ))
  let read (u : C(Ici (0 : ℝ), ℝ)) (n : ℕ) := u (d n)
  have hRead : Continuous read := continuous_pi fun n => continuous_eval_const (d n)
  have hInjective : Injective read := by
    intro u v h
    ext t
    have hClosed : IsClosed {p | u p = v p} := isClosed_eq u.continuous v.continuous
    have hRange : range d ⊆ {p | u p = v p} := by
      rintro _ ⟨n, rfl⟩
      exact congrFun h n
    exact (closure_minimal hRange hClosed) (denseRange_denseSeq _ t)
  exact (hRead.measurableEmbedding hInjective).measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => hf (d n))

/-- Enumerate all pairs of rational endpoints, independently of the
noise probability space. -/
noncomputable def rationalSpatialEndpoints : ℕ → ℚ × ℚ := (exists_surjective_nat (ℚ × ℚ)).choose

theorem surjective_rationalSpatialEndpoints : Surjective rationalSpatialEndpoints :=
  (exists_surjective_nat (ℚ × ℚ)).choose_spec

/-- The space-time rectangle at times `(s,t]` over the enumerated
rational spatial interval. -/
noncomputable def rationalSpatialRectangle (k : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : Rectangle where
  start := s
  stop := t
  nonneg_start := hs
  start_le_stop := hst
  spatial := Ioc ((rationalSpatialEndpoints k).1 : ℝ) ((rationalSpatialEndpoints k).2 : ℝ)
  measurable_spatial := measurableSet_Ioc
  finite_spatial := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A measurable continuous-path representation of all rational
spatial rectangle increments on the common noise basis. -/
def WhiteNoise.HasRationalSpatialNoisePaths (W : WhiteNoise F) (B : Ω → BrownianCoordinatePathSpace) : Prop :=
  Measurable B ∧
    (∀ k (t : Ici (0 : ℝ)), Measurable[F.filtration t] (fun ω => B ω k t)) ∧
    (∀ ω k, B ω k ⟨0, mem_Ici.mpr le_rfl⟩ = 0) ∧
    ∀ k s t (hs : 0 ≤ s) (hst : s ≤ t),
      (fun ω => B ω k ⟨t, hs.trans hst⟩ - B ω k ⟨s, hs⟩) =ᵐ[P]
        W.value (rationalSpatialRectangle k s t hs hst)

/-- Every white noise has a measurable countable continuous-path
representation of all rational spatial rectangle coordinates. -/
theorem WhiteNoise.exists_rationalSpatialNoisePaths (W : WhiteNoise F) :
    ∃ B : Ω → BrownianCoordinatePathSpace, W.HasRationalSpatialNoisePaths B := by
  let r (k : ℕ) := rationalSpatialRectangle k 0 0 le_rfl le_rfl
  choose Y hYm hYc hY₀ hYi using fun k => W.exists_global_spatialWeightProcess
    (r k).measurable_spatialWeight (r k).memLp_spatialWeight
  let B (ω : Ω) (k : ℕ) : C(Ici (0 : ℝ), ℝ) :=
    ⟨fun t => Y k t ω, continuousOn_iff_continuous_restrict.mp (hYc k ω)⟩
  refine ⟨B, measurable_pi_lambda _ (fun k => measurable_continuousNoisePath_of_eval _ ?_),
    fun k t => hYm k t t.property, fun ω k => hY₀ k ω, ?_⟩
  · intro t
    exact (hYm k t t.property).mono (F.filtration.le t) le_rfl
  · intro k s t hs hst
    let q := rationalSpatialRectangle k s t hs hst
    have he := hYi k s hs t hst
    change (fun ω => Y k t ω - Y k s ω) =ᵐ[P] (W.walshIntegral.integral q.predictableIndicator : Ω → ℝ) at he
    refine he.trans ?_
    have hIndicator : (q.predictableIndicator (F := F)).val =ᵐ[noiseProductMeasure P]
        (univ ×ˢ q.region).indicator (fun _ => 1) := ae_of_all _ fun z => by
      rw [q.predictableIndicator_val]
      by_cases hz : z.2 ∈ q.region
      · have hz' : z ∈ (univ : Set Ω) ×ˢ q.region := ⟨mem_univ _, hz⟩
        rw [indicator_of_mem hz, indicator_of_mem hz']
      · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz h.2]
    simpa only [indicator_univ] using W.walshIntegral.elementary q univ q.predictableIndicator MeasurableSet.univ hIndicator

/-- Pulling back the noise paths to the enlarged replay basis keeps
their exact adapted increments and their common marginal law. -/
theorem WhiteNoise.HasRationalSpatialNoisePaths.withAuxiliary {W : WhiteNoise F}
    {B : Ω → BrownianCoordinatePathSpace} (hB : W.HasRationalSpatialNoisePaths B)
    {Seed : Type} [MeasurableSpace Seed] (ν : Measure Seed) [IsProbabilityMeasure ν] :
    (W.withAuxiliary ν).HasRationalSpatialNoisePaths (B ∘ auxiliaryFst) ∧
      (auxiliaryMeasure P ν).map (B ∘ auxiliaryFst) = P.map B := by
  obtain ⟨hMeas, hAdapted, hZero, hIncrement⟩ := hB
  let hp := measurePreserving_auxiliary_fst (P := P) (ν := ν)
  refine ⟨⟨hMeas.comp hp.measurable,
    fun k t => (hAdapted k t).comp (F.measurable_auxiliary_fst_filtration t),
    fun ω k => hZero (auxiliaryFst ω) k, ?_⟩, ?_⟩
  · intro k s t hs hst
    exact hp.quasiMeasurePreserving.tendsto_ae.eventually (hIncrement k s t hs hst)
  · rw [← Measure.map_map hMeas hp.measurable, hp.map_eq]

end SBM

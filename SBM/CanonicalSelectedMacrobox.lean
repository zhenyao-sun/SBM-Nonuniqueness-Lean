import SBM.CanonicalSelectedScreen
import SBM.SelectedMacroboxMoments
import SBM.SelectedUnforcedSpatialMass
import SBM.RegularizedReferenceNonnegative

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSampler SBM.SelectionScreenedVariance

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] canonicalRegularizedTent canonicalTemperedReference
  TemperedPathSpace.testedValue

variable {Seed : Type} [MeasurableSpace Seed] {ν : Measure Seed} [IsProbabilityMeasure ν]

/-- The spatially continuous nonnegative version of the canonical
regularized reference on the sampling space. -/
noncomputable def canonicalSelectedReference {η : ℝ} (hη : 0 < η) :
    Field (AuxiliarySample gaussianNoiseMeasure ν) :=
  fun ω t x => max ((canonicalTemperedReference hη (auxiliaryFst ω)).testedValue t x) 0

theorem measurable_canonicalSelectedReference {η : ℝ} (hη : 0 < η) :
    Measurable (fun z : AuxiliarySample gaussianNoiseMeasure ν × SpaceTime =>
      canonicalSelectedReference hη z.1 z.2.1 z.2.2) := by
  unfold canonicalSelectedReference
  exact (TemperedPathSpace.continuous_testedValue.measurable.comp
    ((((canonicalTemperedReference_spec hη).1.comp measurePreserving_auxiliary_fst.measurable).comp
      measurable_fst).prodMk measurable_snd)).max measurable_const

theorem canonicalSelectedReference_ae_eq {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (fun ω : AuxiliarySample gaussianNoiseMeasure ν => canonicalSelectedReference hη ω t x)
      =ᵐ[auxiliaryMeasure gaussianNoiseMeasure ν]
    fun ω => max (canonicalRegularizedTent hη (auxiliaryFst ω) t x) 0 := by
  have h := (canonicalTemperedReference_spec hη).2 t ht.le x
  exact (measurePreserving_auxiliary_fst (P := gaussianNoiseMeasure) (ν := ν)).quasiMeasurePreserving.ae
    (h.mono fun ω hw => by simpa only [canonicalSelectedReference, if_pos ht] using congrArg (max · 0) hw)

/-- Clipping the canonical regularized reference preserves its actual
Walsh equation, predictability and moments on the completed seed space. -/
theorem canonical_regularized_clipped_spec {η : ℝ} (hη : 0 < η) :
    let P := auxiliaryMeasure gaussianNoiseMeasure ν
    let F := gaussianNoiseBasis.withAuxiliary ν
    let W := canonicalWhiteNoise.withAuxiliary ν
    let Ω := AuxiliarySample gaussianNoiseMeasure ν
    let v : Field Ω := fun ω t x => max (canonicalRegularizedTent hη (auxiliaryFst ω) t x) 0
    Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) ∧
    (∀ ω x, v ω 0 x = tent x) ∧
    (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
    (∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η v t x ∧
      ∀ᵐ ω ∂P, v ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) := by
  intro P F W Ω v
  let u : Field Ω := canonicalRegularizedTent hη ∘ auxiliaryFst
  obtain ⟨hu, hzero, hMom, hMild, _⟩ := canonicalRegularizedTent_spec hη
  obtain ⟨hu', hzero', hMom', hMild'⟩ := canonicalWhiteNoise.regularized_tent_withAuxiliary (ν := ν)
    (canonicalRegularizedTent hη) hu hzero hMom hMild
  have hv : Measurable[F.predictable]
      (fun p : AuxiliarySample gaussianNoiseMeasure ν × SpaceTime => v p.1 p.2.1 p.2.2) :=
    hu'.max measurable_const
  have hvm := hv.mono F.predictable_le le_rfl
  have he (q x : ℝ) (hq : 0 < q) : (fun ω => v ω q x) =ᵐ[P] fun ω => u ω q x :=
    ((measurePreserving_auxiliary_fst (P := gaussianNoiseMeasure) (ν := ν)).quasiMeasurePreserving.ae
      (canonicalWhiteNoise.ae_nonnegative_tent_reference hη
        (canonicalRegularizedTent hη) hu (fun T => let ⟨M, _, h⟩ := hMom T; ⟨M,h⟩) hMild hq x)).mono
        fun _ hw => max_eq_left hw
  have hMv (T : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M := by
    obtain ⟨M, hM, hMb⟩ := hMom' T
    refine ⟨M, hM, fun p hp => ?_⟩
    have hDom (ω : AuxiliarySample gaussianNoiseMeasure ν) : v ω p.1 p.2 ^ 2 ≤ u ω p.1 p.2 ^ 2 := by
      change max (u ω p.1 p.2) 0 ^ 2 ≤ u ω p.1 p.2 ^ 2
      rcases le_total (u ω p.1 p.2) 0 with h | h
      · rw [max_eq_right h, zero_pow (by norm_num)]
        exact sq_nonneg _
      · rw [max_eq_left h]
    have hI := (hMb p hp).1.mono'
      ((hvm.comp (measurable_id.prodMk (measurable_const (a := p)))).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hDom ω))
    exact ⟨hI, (integral_mono hI (hMb p hp).1 hDom).trans (hMb p hp).2⟩
  have hMildV (q : ℝ) (hq : 0 < q) (x : ℝ) : ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η v q x ∧
      ∀ᵐ ω ∂P, v ω q x = heatFlow tent q x + W.walshIntegral.integral g ω := by
    obtain ⟨g, hg, hv'⟩ := hMild' q hq x
    refine ⟨g, hg.trans ?_, (he q x hq).trans hv'⟩
    funext z
    simp only [regularizedConvolutionIntegrand, v, u, Function.comp_apply, regularizedCoeff, max_assoc, max_self]
  refine ⟨hv, ?_, hMv, hMildV⟩
  intro ω x
  change max ((canonicalRegularizedTent hη ∘ auxiliaryFst) ω 0 x) 0 = tent x
  rw [hzero' ω x, max_eq_left (tent_nonneg x)]

set_option maxHeartbeats 2400000 in
/-- For the canonical unforced field, the actual incoming mass and
Gaussian screens imply the rescaled occupation moments uniformly in
the mesh and regularization. -/
theorem canonical_selected_macrobox_moments {η : ℝ} (hη : 0 < η)
    {s m r y : ℝ} (hs : 0 < s) (hm : 0 < m) (hr : r ∈ Ioc (0 : ℝ) 1) (hy : |y| ≤ 2)
    {E : Set (AuxiliarySample gaussianNoiseMeasure ν)}
    (hE : MeasurableSet[(gaussianNoiseBasis.withAuxiliary ν).filtration s] E)
    (hEP : auxiliaryMeasure gaussianNoiseMeasure ν E ≠ 0)
    {X : AuxiliarySample gaussianNoiseMeasure ν → ℝ}
    (hX : Measurable[(gaussianNoiseBasis.withAuxiliary ν).filtration s] X)
    {R : ℝ} (hRX : ∀ ω, |X ω| ≤ R)
    {b l C : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8) (hC : 0 ≤ C)
    (hStart : ∀ᵐ ω ∂(auxiliaryMeasure gaussianNoiseMeasure ν)[|E],
      l * m ≤ rowLocalMass m (canonicalRegularizedTent hη (auxiliaryFst ω) s) (X ω) ∧
      rowGaussianAverage b m (canonicalRegularizedTent hη (auxiliaryFst ω) s) (X ω) ≤ C) :
    let Q := (auxiliaryMeasure gaussianNoiseMeasure ν)[|E]
    let V' := fun ω => canonicalSelectedReference hη ω (s+m*r) (X ω + Real.sqrt m * y) / Real.sqrt m
    let A := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * b)) * C
    let L := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)) * l
    Integrable V' Q ∧ (∫ ω, V' ω ∂Q) ≤ A * r ^ (-(1 / 2 : ℝ)) ∧
    ((1 / 2 : ℝ) ≤ r → MemLp V' 2 Q ∧ (∫ ω, V' ω ^ 2 ∂Q) ≤ 8 * A ^ 2 + 8 * kernelConstant * A) ∧
    ((1 / 2 : ℝ) ≤ r → |y| ≤ 1 → L ≤ ∫ ω, V' ω ∂Q) := by
  intro Q V' A L
  let P := auxiliaryMeasure gaussianNoiseMeasure ν
  let F := gaussianNoiseBasis.withAuxiliary ν
  let W := canonicalWhiteNoise.withAuxiliary ν
  let u : Field (AuxiliarySample gaussianNoiseMeasure ν) := canonicalRegularizedTent hη ∘ auxiliaryFst
  let v : Field (AuxiliarySample gaussianNoiseMeasure ν) := fun ω t x => max (u ω t x) 0
  let t := s + m*r
  have ht : 0 < t := add_pos hs (mul_pos hm hr.1)
  obtain ⟨hv₀, _, hMomV, hMildV⟩ := canonical_regularized_clipped_spec (ν := ν) hη
  obtain ⟨M, hM, hMv⟩ := hMomV t
  have hv := hv₀.mono F.predictable_le le_rfl
  have hInit : Integrable (fun p : AuxiliarySample gaussianNoiseMeasure ν × ℝ => v p.1 s p.2)
      (P.prod volume) :=
    W.integrable_unforced_mild_spatial_slice hs
      (continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport) v
      (hv.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (fun _ => ae_of_all _ fun _ => le_max_right _ _) (hMildV s hs)
  have hStart' : ∀ᵐ ω ∂Q, l*m ≤ rowLocalMass m (v ω s) (X ω) ∧
      rowGaussianAverage b m (v ω s) (X ω) ≤ C := by
    simpa only [v, u, Function.comp_apply, rowLocalMass, rowGaussianAverage, max_assoc, max_self] using hStart
  let V (ω : AuxiliarySample gaussianNoiseMeasure ν) (x : ℝ) := canonicalSelectedReference hη ω t x
  have hVm : Measurable (Function.uncurry V) :=
    (measurable_canonicalSelectedReference hη).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hV : ∀ᵐ ω ∂P, Continuous (V ω) := ae_of_all _ fun ω =>
    (TemperedPathSpace.continuous_testedValue.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).max continuous_const
  have hB (x : ℝ) : |tent x| ≤ 1 := (abs_of_nonneg (tent_nonneg x)).trans_le (tent_le_one x)
  exact W.selected_regularized_macrobox_moments hη.le continuous_tent.measurable hB v hv
    (fun _ _ _ => le_max_right _ _) hs hm hr hy hM hMv (fun q hq _ => hMildV q hq)
    hE hEP hInit hX hRX hb₀ hb hC hStart' V hVm hV (fun _ _ => le_max_right _ _)
    (canonicalSelectedReference_ae_eq hη ht)

end SBM

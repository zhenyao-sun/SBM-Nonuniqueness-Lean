import SBM.RegularizedReplayPairLaw
import SBM.TemperedMarginalFiniteObservations
import SBM.TemperedTwelfthCoordinateVersions

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SBM

/-- Adding the tent heat flow recovers the replay at every fixed positive
time and gives the tent at time zero. -/
theorem tentHeatTranslate_eval_ae {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (v : Field Ω) (Z : Ω → TemperedPathSpace)
    (hZ : ∀ z : TemperedSurfaceDomain,
      (fun ω => (Z ω).eval z) =ᵐ[P] fun ω => regularizedTentConvolutionPart v ω z.1 z.2)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    (fun ω => (tentHeatPath.translate (Z ω)).testedValue t x) =ᵐ[P]
      fun ω => if 0 < t then v ω t x else tent x := by
  filter_upwards [hZ (⟨t, ht⟩, x)] with ω hω
  change (tentHeatPath.translate (Z ω)).toSurface.asPath t x = _
  rw [(tentHeatPath.translate (Z ω)).toSurface.asPath_of_nonneg ht x]
  change (tentHeatPath.translate (Z ω)).eval (⟨t, ht⟩, x) = _
  rw [TemperedPathSpace.eval_translate, eval_tentHeatPath, hω]
  rcases ht.eq_or_lt with rfl | ht
  · simp [regularizedTentConvolutionPart, heatFlow]
  · simp [regularizedTentConvolutionPart, ht]


/-- The fixed unforced regularized reference has a measurable tempered
version, without choosing any selection policy or replay. -/
theorem exists_canonicalTemperedReference {η : ℝ} (hη : 0 < η) :
    ∃ U : GaussianNoiseSample → TemperedPathSpace, Measurable U ∧
      ∀ t ≥ 0, ∀ x, (fun ω => (U ω).testedValue t x) =ᵐ[gaussianNoiseMeasure]
        fun ω => if 0 < t then canonicalRegularizedTent hη ω t x else tent x := by
  let u := canonicalRegularizedTent hη
  obtain ⟨hu, _, _, hMild, hMoment⟩ := canonicalRegularizedTent_spec hη
  have hField (p : SpaceTime) : Measurable (fun ω => u ω p.1 p.2) :=
    (hu.mono gaussianNoiseBasis.predictable_le le_rfl).comp
      (measurable_id.prodMk (measurable_const (a := p)))
  let X (z : TemperedSurfaceDomain) (ω : GaussianNoiseSample) :=
    regularizedTentConvolutionPart u ω z.1 z.2
  have hMeas (z : TemperedSurfaceDomain) : Measurable (X z) := by
    by_cases ht : 0 < (z.1 : ℝ)
    · simpa only [X, regularizedTentConvolutionPart, if_pos ht] using
        (hField (z.1, z.2)).sub_const (heatFlow tent z.1 z.2)
    · simp only [X, regularizedTentConvolutionPart, if_neg ht]
      exact measurable_const
  have hEst (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      (∀ z : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N →
        eLpNorm (X z) 12 gaussianNoiseMeasure ^ 2 ≤ ENNReal.ofReal C) ∧
      ∀ z v : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N → (v.1 : ℝ) ≤ N →
        eLpNorm (X z - X v) 12 gaussianNoiseMeasure ^ 2 ≤
          ENNReal.ofReal (C * (|z.2 - v.2| + Real.sqrt |(z.1 : ℝ) - v.1|)) := by
    let C := (44 * regularizedTwelfthMomentBound N / Real.sqrt Real.pi) * (1 + Real.sqrt N)
    obtain ⟨hC, hPoint, hInc⟩ := regularizedReplayConvolution_twelfthNormBounds
      canonicalWhiteNoise hη.le u u hField hField (fun _ _ _ => rfl) hMild hMoment (Nat.cast_nonneg N)
    exact ⟨C, hC, fun z hz => hPoint (z.1, z.2) ⟨z.1.property, hz⟩,
      fun z v hz hv => hInc (z.1, z.2) (v.1, v.2) ⟨z.1.property, hz⟩ ⟨v.1.property, hv⟩⟩
  obtain ⟨Z, hZ, he, _⟩ := exists_measurable_temperedPath_version_of_twelfthNorms
    (P := gaussianNoiseMeasure) (X := X) (fun z => (hMeas z).aemeasurable) hEst
  exact ⟨tentHeatPath.translate ∘ Z, tentHeatPath.continuous_translate.measurable.comp hZ,
    fun t ht x => tentHeatTranslate_eval_ae u Z he t ht x⟩

/-- The unforced reference path is chosen independently of all screening parameters. -/
noncomputable def canonicalTemperedReference {η : ℝ} (hη : 0 < η) :
    GaussianNoiseSample → TemperedPathSpace :=
  (exists_canonicalTemperedReference hη).choose

theorem canonicalTemperedReference_spec {η : ℝ} (hη : 0 < η) :
    let U := canonicalTemperedReference hη
    Measurable U ∧ ∀ t ≥ 0, ∀ x, (fun ω => (U ω).testedValue t x) =ᵐ[gaussianNoiseMeasure]
      fun ω => if 0 < t then canonicalRegularizedTent hη ω t x else tent x :=
  (exists_canonicalTemperedReference hη).choose_spec

/-- Finite observations restricted to strictly positive times determine
the full tempered law. Time zero is recovered by continuity. -/
theorem temperedMeasure_eq_of_positiveTime_observations
    {μ ν : Measure TemperedPathSpace} [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (p : Fin n → SpaceTime), (∀ i, 0 < (p i).1) →
      Measure.map (fun u i => u.testedValue (p i).1 (p i).2) μ =
        Measure.map (fun u i => u.testedValue (p i).1 (p i).2) ν) :
    μ = ν := by
  -- It is enough to use the smaller positive-time dense set directly.
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ((Ioi (0 : ℝ)) × ℝ)
  let liftTime (r : Ioi (0 : ℝ)) : Ici (0 : ℝ) :=
    ⟨r, (mem_Ioi.mp r.property).le⟩
  let lift : (Ioi (0 : ℝ) × ℝ) → TemperedSurfaceDomain := Prod.map liftTime id
  let d := lift ∘ q
  have hTime : DenseRange liftTime := by
    intro r
    apply closure_subtype.mpr
    have he : Subtype.val '' range liftTime = Ioi (0 : ℝ) := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, hy⟩
        exact hy ▸ y.property
      · intro hx
        exact ⟨liftTime ⟨x, hx⟩, mem_range_self _, rfl⟩
    rw [he, closure_Ioi]
    exact r.property
  have hTimeC : Continuous liftTime := continuous_subtype_val.subtype_mk _
  have hDense : DenseRange d := (hTime.prodMap denseRange_id).comp hq
    (hTimeC.prodMap continuous_id)
  let E : TemperedPathSpace → ℕ → ℝ := fun u n => u.eval (d n)
  have hE : MeasurableEmbedding E := by
    apply (continuous_pi fun n => TemperedPathSpace.continuous_eval (d n)).measurableEmbedding
    intro u v he
    apply TemperedPathSpace.eval_injective
    exact hDense.equalizer u.toSurface.continuous v.toSurface.continuous he
  let Q (J : Finset ℕ) := μ.map (fun u => J.restrict (E u))
  letI (J : Finset ℕ) : IsFiniteMeasure (Q J) := Measure.isFiniteMeasure_map _ _
  have hmap (m : Measure TemperedPathSpace) (J : Finset ℕ) :
      (m.map E).map J.restrict = m.map (fun u => J.restrict (E u)) :=
    Measure.map_map (measurable_pi_lambda _ fun _ => measurable_pi_apply _) hE.measurable
  have hEqual (J : Finset ℕ) :
      μ.map (fun u => J.restrict (E u)) = ν.map (fun u => J.restrict (E u)) := by
    let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let p (i : Fin J.card) : SpaceTime := ((d (e i)).1, (d (e i)).2)
    let T (v : Fin J.card → ℝ) (j : J) := v (e.symm j)
    have hT : Measurable T := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hP : Measurable (fun u : TemperedPathSpace => fun i : Fin J.card =>
        u.testedValue (p i).1 (p i).2) :=
      (continuous_pi fun i => TemperedPathSpace.continuous_testedValue.comp
        (continuous_id.prodMk (continuous_const (y := p i)))).measurable
    have he := congrArg (Measure.map T) (h J.card p (fun i => mem_Ioi.mp (q (e i)).1.property))
    rw [Measure.map_map hT hP, Measure.map_map hT hP] at he
    have hObs : T ∘ (fun u : TemperedPathSpace => fun i : Fin J.card =>
        u.testedValue (p i).1 (p i).2) = fun u => J.restrict (E u) := by
      funext u j
      change u.testedValue (p (e.symm j)).1 (p (e.symm j)).2 = u.eval (d j)
      simp only [p, Equiv.apply_symm_apply, TemperedPathSpace.testedValue]
      exact u.toSurface.asPath_of_nonneg (d j).1.property (d j).2
    rw [hObs] at he
    exact he
  have hμ : IsProjectiveLimit (μ.map E) Q := fun J => hmap μ J
  have hν : IsProjectiveLimit (ν.map E) Q := fun J => (hmap ν J).trans (hEqual J).symm
  have he := hμ.unique hν
  ext A hA
  have hImage := congrArg (fun m : Measure (ℕ → ℝ) => m (E '' A)) he
  change (μ.map E) (E '' A) = (ν.map E) (E '' A) at hImage
  rwa [hE.map_apply, hE.map_apply, hE.injective.preimage_image] at hImage


/-- Equal positive-time finite observations give the reference law for
any measurable tempered version of an actual replay marginal. -/
theorem temperedReplayMarginal_eq_canonicalReference
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {η : ℝ} (hη : 0 < η) (v : Field Ω) (A : Ω → TemperedPathSpace) (hA : Measurable A)
    (hVersion : ∀ t > 0, ∀ x, (fun ω => (A ω).testedValue t x) =ᵐ[P] fun ω => v ω t x)
    (hLaw : ∀ (n : ℕ) (p : Fin n → SpaceTime), (∀ i, 0 < (p i).1) →
      P.map (fun ω i => v ω (p i).1 (p i).2) = gaussianNoiseMeasure.map
        (fun ω i => canonicalRegularizedTent hη ω (p i).1 (p i).2)) :
    P.map A = gaussianNoiseMeasure.map (canonicalTemperedReference hη) := by
  letI : IsFiniteMeasure (P.map A) := Measure.isFiniteMeasure_map _ _
  obtain ⟨hU, hRef⟩ := canonicalTemperedReference_spec hη
  apply temperedMeasure_eq_of_positiveTime_observations
  intro n p hp
  let E (u : TemperedPathSpace) (i : Fin n) := u.testedValue (p i).1 (p i).2
  have hE : Measurable E := (continuous_pi fun i =>
    TemperedPathSpace.continuous_testedValue.comp
      (continuous_id.prodMk (continuous_const (y := p i)))).measurable
  change (P.map A).map E = (gaussianNoiseMeasure.map (canonicalTemperedReference hη)).map E
  rw [Measure.map_map hE hA, Measure.map_map hE hU]
  have hLeft : E ∘ A =ᵐ[P] fun ω i => v ω (p i).1 (p i).2 := by
    filter_upwards [ae_all_iff.mpr fun i => hVersion (p i).1 (hp i) (p i).2] with ω hω
    exact funext hω
  have hRight : E ∘ canonicalTemperedReference hη =ᵐ[gaussianNoiseMeasure]
      fun ω i => canonicalRegularizedTent hη ω (p i).1 (p i).2 := by
    filter_upwards [ae_all_iff.mpr fun i => hRef (p i).1 (hp i).le (p i).2] with ω hω
    funext i
    exact (hω i).trans (if_pos (hp i))
  exact (Measure.map_congr hLeft).trans ((hLaw n p hp).trans (Measure.map_congr hRight).symm)

end SBM

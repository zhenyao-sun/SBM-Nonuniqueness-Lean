import SBM.CanonicalTemperedReference
import SBM.TemperedTwelfthLawTightness
import SBM.TemperedJointLawWeakSubsequence
import SBM.RationalNoisePaths
import SBM.TemperedLimitInitial
import SBM.TemperedTestedDriftMoments
import SBM.TemperedTestedDriftLimit
import SBM.ReplayTestedLimit
import SBM.ReplaySourceVanishes
import SBM.ReplaySquareConvergence
import SBM.TemperedLimitTestedSquare
import SBM.ReplayNoiseCrossConvergence
import SBM.TemperedRationalRateMoments
import SBM.RationalNoiseCoordinateMoments
import SBM.TestedNoiseCrossMoments
import SBM.CanonicalReplayRectangleLower
import SBM.ReplayObservationMoments

open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal
open SBM.SelectionSampler SBM.SelectionSignLaw SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The pointwise norm bounds of a family pass to any measurable
tempered versions that agree at fixed deterministic observations. -/
theorem temperedTwelfthRectangleNormBounds_of_ae_versions
    {ι : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    (X : ∀ i, SpaceTime → Ω i → ℝ) (Z : ∀ i, Ω i → TemperedPathSpace)
    (hZ : ∀ i, Measurable (Z i))
    (hVersion : ∀ i (z : TemperedSurfaceDomain), (fun ω => (Z i ω).eval z) =ᵐ[P i] X i (z.1, z.2))
    (hNorm : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ i (z : SpaceTime), z.1 ∈ Icc 0 (N : ℝ) → eLpNorm (X i z) 12 (P i) ^ 2 ≤ ENNReal.ofReal C) ∧
      ∀ i (z w : SpaceTime), z.1 ∈ Icc 0 (N : ℝ) → w.1 ∈ Icc 0 (N : ℝ) →
        eLpNorm (X i z - X i w) 12 (P i) ^ 2 ≤ ENNReal.ofReal (C * (|z.2 - w.2| + Real.sqrt |z.1 - w.1|))) :
    TemperedTwelfthRectangleNormBounds (fun i => (P i).map (Z i)) := by
  intro N
  obtain ⟨C, hC, hPoint, hInc⟩ := hNorm N
  have hEval (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (u : TemperedPathSpace) :
      u.testedValue t x = u.eval (⟨t, ht⟩, x) := u.toSurface.asPath_of_nonneg ht x
  refine ⟨C, hC, ?_, ?_⟩
  · intro i t ht x
    let z : TemperedSurfaceDomain := (⟨t, ht.1⟩, x)
    simp_rw [hEval t ht.1 x]
    change eLpNorm (fun u : TemperedPathSpace => u.eval z) 12 ((P i).map (Z i)) ^ 2 ≤ _
    rw [eLpNorm_map_measure (TemperedPathSpace.continuous_eval z).measurable.aestronglyMeasurable (hZ i).aemeasurable,
      eLpNorm_congr_ae (show (fun u : TemperedPathSpace => u.eval z) ∘ Z i =ᵐ[P i] X i (t, x) from hVersion i z)]
    exact hPoint i (t, x) ht
  · intro i t ht s hs x y
    let z : TemperedSurfaceDomain := (⟨t, ht.1⟩, x)
    let w : TemperedSurfaceDomain := (⟨s, hs.1⟩, y)
    simp_rw [hEval t ht.1 x, hEval s hs.1 y]
    change eLpNorm (fun u : TemperedPathSpace => u.eval z - u.eval w) 12 ((P i).map (Z i)) ^ 2 ≤ _
    have hm : Measurable (fun u : TemperedPathSpace => u.eval z - u.eval w) :=
      (TemperedPathSpace.continuous_eval z).measurable.sub (TemperedPathSpace.continuous_eval w).measurable
    have he : (fun u : TemperedPathSpace => u.eval z - u.eval w) ∘ Z i =ᵐ[P i] X i (t, x) - X i (s, y) :=
      (hVersion i z).sub (hVersion i w)
    rw [eLpNorm_map_measure hm.aestronglyMeasurable (hZ i).aemeasurable, eLpNorm_congr_ae he]
    exact hInc i (t, x) (s, y) ht hs

attribute [local irreducible] TemperedPathSpace.testedValue

set_option maxHeartbeats 2000000 in
/-- The actual chronological replay pairs admit measurable tempered laws
with a fixed common-noise marginal and a jointly weakly convergent
subsequence. The finite-grid states are retained on their original bases. -/
theorem exists_tentDyadicTemperedReplaySubsequence
    (η : ℕ → ℝ) (hη : ∀ N, 0 < η N) {D radius Rw : ℝ} (hD : 0 < D)
    (p : ℕ → ProposalParameters) (β K : ℝ)
    (hMesh : ∀ N, (p N).mesh = SelectionPacking.dyadicRadius N)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hw : LipschitzWith Lw w) (hR : 0 ≤ radius)
    (hw₀ : ∀ y, radius < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw)
    (lower : ℕ → ℝ := fun _ => 0)
    (hLower : ∀ N, CanonicalReplayRectangleLower (D := D) (hη N) N (p N) β K w
      hw.continuous.measurable hunit (lower N) := by
        intro N
        exact canonicalReplayRectangleLower_zero (hη N) N (p N) β K w hw.continuous.measurable hunit) :
    let ν N := uniformGrid (tentGridSize N)
    let seeds N := replayPairSeedLaw ((RegularizedProposalSchedule.dyadic N).slot (tentGridSize N))
    let F N := (gaussianNoiseBasis.withAuxiliary (ν N)).withAuxiliary (seeds N)
    let W N := (canonicalWhiteNoise.withAuxiliary (ν N)).withAuxiliary (seeds N)
    let P N := auxiliaryMeasure (auxiliaryMeasure gaussianNoiseMeasure (ν N)) (seeds N)
    let Ω N := AuxiliarySample (auxiliaryMeasure gaussianNoiseMeasure (ν N)) (seeds N)
    ∃ (V : ∀ N, Fin 2 → RegularizedReplayState (W N) (η N) (BoundedPredictableField.tentHeat (F N)))
      (A : ∀ N, Fin 2 → Ω N → TemperedPathSpace)
      (B : GaussianNoiseSample → BrownianCoordinatePathSpace)
      (laws : ℕ → ProbabilityMeasure TemperedJointLawSpace),
      canonicalWhiteNoise.HasRationalSpatialNoisePaths B ∧
      (∀ N j, Measurable (A N j)) ∧
      (∀ N j t, 0 ≤ t → ∀ x,
        (fun ω => (A N j ω).testedValue t x) =ᵐ[P N]
          fun ω => if 0 < t then (V N j).field ω t x else tent x) ∧
      (∀ N j t, 0 ≤ t → ∀ x,
        Measurable[(F N).filtration t] (fun ω => (A N j ω).testedValue t x)) ∧
      (∀ N j, ∃ T R : ℝ, ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R →
        (V N j).control ω r y = 0) ∧
      (∀ N j t, 0 < t → ∀ x,
        MemLp (fun ω => (V N j).field ω t x) 12 (P N) ∧
          eLpNorm (fun ω => (V N j).field ω t x) 12 (P N) ≤ ENNReal.ofReal (regularizedTwelfthMomentBound t)) ∧
      ((∀ x, 0 ≤ w x) → ∀ N j (φ : ℝ → ℝ), Measurable φ → ∀ M ≥ 0,
        (∀ x, |φ x| ≤ M) → ∀ t ≥ 0,
        let primitive (z : Ω N) :=
          ∫ r in 0..t, ∫ x, φ x * regularizedDriftSource (η N) (V N j).control (V N j).field z r x
        MemLp primitive 2 (P N) ∧
          (∫ z, primitive z ^ 2 ∂P N) ≤ 2 * (t + (p N).mesh) * M ^ 2 * (p N).mesh) ∧
      (∀ N, (laws N : Measure TemperedJointLawSpace) =
        (P N).map (fun ω => (A N 0 ω, A N 1 ω, B (auxiliaryFst (auxiliaryFst ω))))) ∧
      (∀ N, Measure.map (fun q : TemperedJointLawSpace => q.2.2)
        (laws N : Measure TemperedJointLawSpace) = gaussianNoiseMeasure.map B) ∧
      (∀ N j, Measure.map (temperedJointField j) (laws N : Measure TemperedJointLawSpace) =
        gaussianNoiseMeasure.map (canonicalTemperedReference (hη N))) ∧
      (∀ N j t, 0 ≤ t → ∀ x,
        Integrable (fun q => (temperedJointField j q).testedValue t x ^ 4)
          (laws N : Measure TemperedJointLawSpace) ∧
        (∫ q, (temperedJointField j q).testedValue t x ^ 4 ∂(laws N : Measure TemperedJointLawSpace)) ≤
          regularizedTwelfthMomentBound t ^ 4) ∧
      (∀ N, lower N ≤ ∫ q, observationDistance observationMeasure (temperedJointObservation q)
        ∂(laws N : Measure TemperedJointLawSpace)) ∧
      ∃ (μ : ProbabilityMeasure TemperedJointLawSpace) (σ : ℕ → ℕ), StrictMono σ ∧
        Tendsto (laws ∘ σ) atTop (𝓝 μ) ∧
        (μ : Measure TemperedJointLawSpace).map (fun q => q.2.2) = gaussianNoiseMeasure.map B ∧
        (∀ j, ∀ᵐ q ∂(μ : Measure TemperedJointLawSpace),
          ∀ x, (temperedJointField j q).testedValue 0 x = tent x) ∧
        (∀ j t, 0 ≤ t → ∀ x,
          Integrable (fun q => (temperedJointField j q).testedValue t x ^ 4)
            (μ : Measure TemperedJointLawSpace) ∧
          (∫ q, (temperedJointField j q).testedValue t x ^ 4 ∂(μ : Measure TemperedJointLawSpace)) ≤
            regularizedTwelfthMomentBound t ^ 4) ∧
        ((∀ x, 0 ≤ w x) → ∀ j (φ : ℝ → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
          Integrable φ → Integrable (fun x => φ x ^ 2) → Integrable (deriv (deriv φ)) →
          ∀ R ≥ 0, ∀ K D E : ℝ,
          (∀ x ∉ Icc (-R) R, φ x = 0) → (∀ x ∉ Icc (-R) R, deriv (deriv φ) x = 0) →
          (∀ x, |φ x| ≤ K) → (∀ x, |deriv φ x| ≤ D) → (∀ x, |deriv (deriv φ) x| ≤ E) →
          testedDriftMartingale (μ : Measure TemperedJointLawSpace) j φ (deriv (deriv φ))
            (∫ x, φ x * tent x) ∧
          (Tendsto η atTop (𝓝 0) →
            testedSquareMartingale (μ : Measure TemperedJointLawSpace)
              j φ (deriv (deriv φ)) (∫ x, φ x * tent x) ∧
            ∀ k, testedNoiseCrossMartingale (μ : Measure TemperedJointLawSpace)
              j φ (deriv (deriv φ)) (∫ x, φ x * tent x) k)) ∧
        ∃ Wlim : WhiteNoise (temperedLimitBasis (μ : Measure TemperedJointLawSpace)),
          ∀ r : RationalNoiseInterval,
            Wlim.value r.rectangle =ᵐ[(μ : Measure TemperedJointLawSpace).completion]
              fun q : TemperedLimitSample (μ : Measure TemperedJointLawSpace) => r.increment q.2.2 := by
  intro ν seeds F W P Ω
  have hReplay (N : ℕ) :
      ∃ V : Fin 2 → RegularizedReplayState (W N) (η N) (BoundedPredictableField.tentHeat (F N)),
        (∀ j T, 0 ≤ T →
          let C := (44 * regularizedTwelfthMomentBound T / Real.sqrt Real.pi) * (1 + Real.sqrt T)
          let X (z : SpaceTime) (a : Ω N) := regularizedTentConvolutionPart (V j).field a z.1 z.2
          0 ≤ C ∧
          (∀ z : SpaceTime, z.1 ∈ Icc 0 T → eLpNorm (X z) 12 (P N) ^ 2 ≤ ENNReal.ofReal C) ∧
          ∀ z w : SpaceTime, z.1 ∈ Icc 0 T → w.1 ∈ Icc 0 T →
            eLpNorm (X z - X w) 12 (P N) ^ 2 ≤
              ENNReal.ofReal (C * (|z.2 - w.2| + Real.sqrt |z.1 - w.1|))) ∧
        (∀ j, ∃ Z : Ω N → TemperedPathSpace, Measurable Z ∧
          ∀ z : TemperedSurfaceDomain, (fun a => (Z a).eval z) =ᵐ[P N]
            fun a => regularizedTentConvolutionPart (V j).field a z.1 z.2) ∧
        (∀ j, ∃ T R : ℝ, ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R →
          (V j).control ω r y = 0) ∧
        (∀ j t, 0 < t → ∀ x,
          MemLp (fun ω => (V j).field ω t x) 12 (P N) ∧
            eLpNorm (fun ω => (V j).field ω t x) 12 (P N) ≤ ENNReal.ofReal (regularizedTwelfthMomentBound t)) ∧
        (∀ j (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
          (P N).map (fun ω i => (V j).field ω (site i).1 (site i).2) =
            gaussianNoiseMeasure.map (fun ω i => canonicalRegularizedTent (hη N) ω
              (site i).1 (site i).2)) ∧
        ((∀ x, 0 ≤ w x) → ∀ j (φ : ℝ → ℝ), Measurable φ → ∀ M ≥ 0,
          (∀ x, |φ x| ≤ M) → ∀ t ≥ 0,
          let primitive (z : Ω N) :=
            ∫ r in 0..t, ∫ x, φ x * regularizedDriftSource (η N) (V j).control (V j).field z r x
          MemLp primitive 2 (P N) ∧
            (∫ z, primitive z ^ 2 ∂P N) ≤ 2 * (t + (p N).mesh) * M ^ 2 * (p N).mesh) ∧
        lower N ≤ replayRectangleDistance (P N) (V 0).field (V 1).field := by
    obtain ⟨u, U, L, R, ⟨hRef, hu, history, hSelect, ⟨J⟩⟩, _, _, _, _, _, hL, hRfield, hSupp, _, hPoint, _, hNorm, hZ, hObs, hSource⟩ :=
      exists_tentDyadicRegularizedReplayPair (hη N) hD (p N) β K N (hMesh N)
        hw hR hw₀ hunit hRw hwb
    let V : Fin 2 → RegularizedReplayState (W N) (η N) (BoundedPredictableField.tentHeat (F N)) :=
      fun j => if j = 0 then L else R
    have hV (j : Fin 2) : V j = L ∨ V j = R := by
      by_cases hj : j = 0
      · exact Or.inl (if_pos hj)
      · exact Or.inr (if_neg hj)
    refine ⟨V, (fun j T hT => hNorm _ (hV j) T hT), (fun j => hZ _ (hV j)), ?_,
      (fun j t ht x => hPoint t ht x _ (hV j)), ?_, ?_, ?_⟩
    · intro j
      refine ⟨sourceGridClock (p N).mesh ((RegularizedProposalSchedule.dyadic N).slot (tentGridSize N)),
        1 + Real.sqrt (p N).mesh * radius, ?_⟩
      intro ω r y hr hy
      rcases hV j with hj | hj
      · simpa only [hj] using (hSupp ω r y hr hy).1
      · simpa only [hj] using (hSupp ω r y hr hy).2
    · intro j k site hsite
      rcases hV j with hj | hj
      · simpa only [hj, hRef] using (hObs k site hsite).1
      · simpa only [hj, hRef] using (hObs k site hsite).2
    · intro hw j φ hφ M hM hφM t ht
      have hp' := hSource hw φ hφ M hM hφM t ht
      rcases hV j with hj | hj
      · simpa only [hj] using hp'.1
      · simpa only [hj] using hp'.2
    · subst u
      simpa only [V,if_pos rfl,if_neg (show (1 : Fin 2) ≠ 0 by decide)] using
        hLower N hu U history L R J hL hRfield
  choose V hNorm hZ hSupport hPoint hObs hSource hSeparation using hReplay
  choose Z hZm hZv using hZ
  let A (N : ℕ) (j : Fin 2) := tentHeatPath.translate ∘ Z N j
  have hA (N : ℕ) (j : Fin 2) : Measurable (A N j) :=
    tentHeatPath.continuous_translate.measurable.comp (hZm N j)
  obtain ⟨B, hB⟩ := canonicalWhiteNoise.exists_rationalSpatialNoisePaths
  let Q (N : ℕ) (ω : Ω N) := B (auxiliaryFst (auxiliaryFst ω))
  have hQ (N : ℕ) : (W N).HasRationalSpatialNoisePaths (Q N) ∧
      (P N).map (Q N) = gaussianNoiseMeasure.map B := by
    obtain ⟨h₁, he₁⟩ := hB.withAuxiliary (ν := ν N)
    obtain ⟨h₂, he₂⟩ := h₁.withAuxiliary (ν := seeds N)
    exact ⟨h₂, he₂.trans he₁⟩
  let Φ (N : ℕ) (ω : Ω N) : TemperedJointLawSpace := (A N 0 ω, A N 1 ω, Q N ω)
  have hΦ (N : ℕ) : Measurable (Φ N) := (hA N 0).prodMk ((hA N 1).prodMk (hQ N).1.1)
  let laws (N : ℕ) : ProbabilityMeasure TemperedJointLawSpace :=
    ⟨(P N).map (Φ N), Measure.isProbabilityMeasure_map (hΦ N).aemeasurable⟩
  have hNoise (N : ℕ) : Measure.map (fun q : TemperedJointLawSpace => q.2.2)
      (laws N : Measure TemperedJointLawSpace) = gaussianNoiseMeasure.map B := by
    change ((P N).map (Φ N)).map (Prod.snd ∘ Prod.snd) = _
    rw [Measure.map_map (measurable_snd.comp measurable_snd) (hΦ N)]
    exact (hQ N).2
  have hAv (N : ℕ) (j : Fin 2) (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :=
    tentHeatTranslate_eval_ae (V N j).field (Z N j) (hZv N j) t ht x
  have hCanonical (N : ℕ) (j : Fin 2) :
      Measure.map (temperedJointField j) (laws N : Measure TemperedJointLawSpace) =
        gaussianNoiseMeasure.map (canonicalTemperedReference (hη N)) := by
    change Measure.map (temperedJointField j) ((P N).map (Φ N)) = _
    rw [Measure.map_map (continuous_temperedJointField j).measurable (hΦ N)]
    have hProj : temperedJointField j ∘ Φ N = A N j := by
      funext ω
      fin_cases j <;> rfl
    rw [hProj]
    exact temperedReplayMarginal_eq_canonicalReference (hη N) (V N j).field (A N j)
      (hA N j) (fun t ht x => by simpa only [if_pos ht] using hAv N j t ht.le x) (hObs N j)
  have hAdapted (N : ℕ) (j : Fin 2) (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
      Measurable[(F N).filtration t] (fun ω => (A N j ω).testedValue t x) := by
    apply (F N).measurable_of_ae_eq ht ?_ (hAv N j t ht x).symm
    by_cases ht' : 0 < t
    · simp only [if_pos ht']
      have hm := ((F N).measurable_history ht (V N j).field (V N j).field_predictable).comp
        (measurable_id.prodMk (measurable_const (a := (t, x))))
      change Measurable[(F N).filtration t]
        (fun ω => if t ≤ t then (V N j).field ω t x else 0) at hm
      simpa only [le_rfl, if_true] using hm
    · simpa only [if_neg ht'] using (measurable_const (a := tent x))
  have hBudget (j : Fin 2) : TemperedTwelfthRectangleNormBounds (fun N => (P N).map (Z N j)) := by
    apply temperedTwelfthRectangleNormBounds_of_ae_versions
      (fun N z ω => regularizedTentConvolutionPart (V N j).field ω z.1 z.2)
      (fun N => Z N j) (fun N => hZm N j) (fun N => hZv N j)
    intro T
    let C := (44 * regularizedTwelfthMomentBound T / Real.sqrt Real.pi) * (1 + Real.sqrt T)
    exact ⟨C, (hNorm 0 j T (Nat.cast_nonneg T)).1,
      fun N => (hNorm N j T (Nat.cast_nonneg T)).2.1,
      fun N => (hNorm N j T (Nat.cast_nonneg T)).2.2⟩
  letI : IsProbabilityMeasure (gaussianNoiseMeasure.map B) := Measure.isProbabilityMeasure_map hB.1.aemeasurable
  have hTight : IsTightMeasureSet (range fun n => (laws n : Measure TemperedJointLawSpace)) := by
    apply isTightMeasureSet_temperedJointLaw_of_translated_twelfthRectangleNormBounds
      (hBudget 0) (hBudget 1) tentHeatPath tentHeatPath (gaussianNoiseMeasure.map B)
    · rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
      refine ⟨N, ?_⟩
      change ((P N).map (Z N 0)).map tentHeatPath.translate = ((P N).map (Φ N)).map Prod.fst
      rw [Measure.map_map tentHeatPath.continuous_translate.measurable (hZm N 0)]
      rw [Measure.map_map measurable_fst (hΦ N)]
      rfl
    · rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
      refine ⟨N, ?_⟩
      change ((P N).map (Z N 1)).map tentHeatPath.translate =
        ((P N).map (Φ N)).map (Prod.fst ∘ Prod.snd)
      rw [Measure.map_map tentHeatPath.continuous_translate.measurable (hZm N 1)]
      rw [Measure.map_map (measurable_fst.comp measurable_snd) (hΦ N)]
      rfl
    · rintro _ ⟨N, rfl⟩
      exact hNoise N
  obtain ⟨μ, σ, hσ, hWeak⟩ := exists_temperedJointLaw_weak_subsequence laws hTight
  have hLimitNoise : (μ : Measure TemperedJointLawSpace).map (fun q => q.2.2) = gaussianNoiseMeasure.map B := by
    let project (q : TemperedJointLawSpace) : BrownianCoordinatePathSpace := q.2.2
    have hp : Continuous project := continuous_snd.comp continuous_snd
    let noise : ProbabilityMeasure BrownianCoordinatePathSpace := ⟨gaussianNoiseMeasure.map B, inferInstance⟩
    have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (laws ∘ σ) μ hWeak hp
    have hn (k : ℕ) : (laws (σ k)).map hp.measurable.aemeasurable = noise :=
      Subtype.ext (hNoise (σ k))
    have hconst : Tendsto (fun k => (laws (σ k)).map hp.measurable.aemeasurable) atTop (𝓝 noise) := by
      simp only [hn]
      exact tendsto_const_nhds
    exact congrArg (fun q : ProbabilityMeasure BrownianCoordinatePathSpace => (q : Measure BrownianCoordinatePathSpace))
      (tendsto_nhds_unique hlim hconst)
  have hProj (N : ℕ) (j : Fin 2) (q : Ω N) : temperedJointField j (Φ N q) = A N j q := by
    fin_cases j <;> rfl
  have hQPoint (j : Fin 2) (N : ℕ) {T u : ℝ} (hu : u ∈ Icc 0 T) (x : ℝ) :
      Integrable (fun ω => (A N j ω).testedValue u x ^ 4) (P N) ∧
        (∫ ω, (A N j ω).testedValue u x ^ 4 ∂P N) ≤ regularizedTwelfthMomentBound T ^ 4 := by
    have hM : 0 ≤ regularizedTwelfthMomentBound T := by
      linarith [two_le_regularizedTwelfthMomentBound T]
    have hc : MemLp (fun ω => (A N j ω).testedValue u x) 12 (P N) ∧
        eLpNorm (fun ω => (A N j ω).testedValue u x) 12 (P N) ≤ ENNReal.ofReal (regularizedTwelfthMomentBound T) := by
      by_cases hu' : 0 < u
      · have he := hAv N j u hu.1 x
        change (fun ω => (A N j ω).testedValue u x) =ᵐ[P N]
          (fun ω => if 0 < u then (V N j).field ω u x else tent x) at he
        simp only [if_pos hu'] at he
        refine ⟨(memLp_congr_ae he).mpr (hPoint N j u hu' x).1, ?_⟩
        rw [eLpNorm_congr_ae he]
        exact (hPoint N j u hu' x).2.trans (ENNReal.ofReal_le_ofReal (monotone_regularizedTwelfthMomentBound hu.2))
      · have he := hAv N j u hu.1 x
        change (fun ω => (A N j ω).testedValue u x) =ᵐ[P N]
          (fun ω => if 0 < u then (V N j).field ω u x else tent x) at he
        simp only [if_neg hu'] at he
        refine ⟨(memLp_congr_ae he).mpr (memLp_const (tent x)), ?_⟩
        rw [eLpNorm_congr_ae he, eLpNorm_const' (tent x) (by norm_num) (by norm_num), measure_univ]
        simp only [ENNReal.one_rpow, mul_one, ← ofReal_norm_eq_enorm, Real.norm_eq_abs,
          abs_of_nonneg (tent_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((tent_le_one x).trans (by linarith [two_le_regularizedTwelfthMomentBound T]))
    exact fourthMoment_of_eLpNorm_bound (by norm_num) hc.1 hM hc.2
  refine ⟨V, A, B, laws, hB, hA, hAv, hAdapted, hSupport, hPoint, (fun hw N => hSource N hw),
    fun _ => rfl, hNoise, hCanonical, ?_, ?_, μ, σ, hσ, hWeak, hLimitNoise, ?_, ?_, ?_,
    exists_temperedLimitWhiteNoise (μ : Measure TemperedJointLawSpace) B hB hLimitNoise ?_⟩
  · intro N j t ht x
    let X (q : TemperedJointLawSpace) := (temperedJointField j q).testedValue t x ^ 4
    have hArg : Continuous (fun q : TemperedJointLawSpace => (temperedJointField j q, t, x)) :=
      (continuous_temperedJointField j).prodMk continuous_const
    have hX : Continuous X := (TemperedPathSpace.continuous_testedValue.comp hArg).pow 4
    change Integrable X ((P N).map (Φ N)) ∧ (∫ q, X q ∂(P N).map (Φ N)) ≤ _
    rw [integrable_map_measure hX.measurable.aestronglyMeasurable (hΦ N).aemeasurable,
      integral_map (hΦ N).aemeasurable hX.measurable.aestronglyMeasurable]
    have he : X ∘ Φ N = fun ω => (A N j ω).testedValue t x ^ 4 := by
      funext ω
      simp only [Function.comp_apply, X, hProj]
    rw [he]
    simpa only [X, hProj] using hQPoint j N (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩) x
  · intro N
    have hMeas (j : Fin 2) : Measurable (fun p : Ω N × SpaceTime => (V N j).field p.1 p.2.1 p.2.2) :=
      (V N j).field_predictable.mono (F N).predictable_le le_rfl
    have hBox : ∀ᵐ p ∂separationRectangleMeasure, p.1 ∈ Ioc (1 : ℝ) 3 := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
      exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ae_of_all _ fun _ => h
    have hLp (j : Fin 2) : MemLp (fun p : Ω N × SpaceTime => (V N j).field p.1 p.2.1 p.2.2) 2
        ((P N).prod separationRectangleMeasure) := by
      obtain ⟨M,hM,hMom⟩ := (V N j).moments 3
      apply memLp_observation_of_uniform_square (hMeas j)
      exact hBox.mono fun p hp => hMom p hp.2
    have hL₂ := ((hLp 0).sub (hLp 1)).integrable_sq
    have he := replayRectangleDistance_eq_observation (A N 0) (A N 1) (Q N)
      (hA N 0) (hA N 1) (hQ N).1.1 (V N 0).field (V N 1).field (hMeas 0) (hMeas 1) hL₂
      (fun t ht x => by simpa only [if_pos ht] using hAv N 0 t ht.le x)
      (fun t ht x => by simpa only [if_pos ht] using hAv N 1 t ht.le x)
    exact (hSeparation N).trans_eq he.symm
  · intro j
    apply ae_temperedJointField_initial_at_weak_limit hWeak tent continuous_tent j
    intro k x
    let E (q : TemperedJointLawSpace) := (temperedJointField j q).testedValue 0 x
    have hArg : Continuous (fun q : TemperedJointLawSpace => (temperedJointField j q, (0 : ℝ), (x : ℝ))) :=
      (continuous_temperedJointField j).prodMk continuous_const
    have hE : Continuous E := TemperedPathSpace.continuous_testedValue.comp hArg
    change ∀ᵐ q ∂(P (σ k)).map (Φ (σ k)), E q = tent x
    rw [ae_map_iff (hΦ (σ k)).aemeasurable (measurableSet_eq_fun hE.measurable measurable_const)]
    simpa only [E, hProj, lt_irrefl, if_false] using (hAv (σ k) j 0 le_rfl x)
  · intro j t ht x
    let X (q : TemperedJointLawSpace) := (temperedJointField j q).testedValue t x ^ 4
    have hArg : Continuous (fun q : TemperedJointLawSpace => (temperedJointField j q, t, x)) :=
      (continuous_temperedJointField j).prodMk continuous_const
    have hX : Continuous X := (TemperedPathSpace.continuous_testedValue.comp hArg).pow 4
    apply nonnegative_moment_bound_at_weak_limit hWeak hX (fun _ => by dsimp [X]; positivity)
    intro k
    change Integrable X ((P (σ k)).map (Φ (σ k))) ∧
      (∫ q, X q ∂(P (σ k)).map (Φ (σ k))) ≤ _
    rw [integrable_map_measure hX.measurable.aestronglyMeasurable (hΦ (σ k)).aemeasurable,
      integral_map (hΦ (σ k)).aemeasurable hX.measurable.aestronglyMeasurable]
    have he : X ∘ Φ (σ k) = fun ω => (A (σ k) j ω).testedValue t x ^ 4 := by
      funext ω
      simp only [Function.comp_apply, X, hProj]
    rw [he]
    simpa only [X, hProj] using hQPoint j (σ k) (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩) x
  · intro hNonneg j φ hφ hφc hφ₁ hφ₂ hΔ R hR K D E hφs hψs hK hD hE
    let ψ := deriv (deriv φ)
    let initial := ∫ x, φ x * tent x
    have hψ : Continuous ψ := by
      simpa only [ψ, iteratedDeriv_succ, iteratedDeriv_zero] using hφ.continuous_iteratedDeriv 2 le_rfl
    have hψc : HasCompactSupport ψ := hφc.deriv.deriv
    constructor
    · apply testedPathDrift_martingale_at_weak_limit hWeak j hφ.continuous hψ hφc hψc initial
      · intro T hT
        let M := regularizedTwelfthMomentBound T ^ 4
        let C := 8 * (8 * ((2 * R) ^ 4 * (K ^ 4 * M) + initial ^ 4) +
          (1 / 2 : ℝ) ^ 4 * (T ^ 4 * ((2 * R) ^ 4 * (E ^ 4 * M))))
        refine ⟨C, by dsimp [C, M]; positivity, ?_⟩
        intro k t ht
        let Test (q : TemperedJointLawSpace) := testedPathDrift φ ψ initial t (temperedJointField j q) ^ 4
        have hTest : Continuous Test :=
          ((continuous_testedPathDrift hφ.continuous hφc hψ hψc initial t).comp (continuous_temperedJointField j)).pow 4
        have hBound := testedPathDrift_fourthMoment (A (σ k) j) (hA (σ k) j) ht hφ.continuous hψ hφc hψc
          hR (show 0 ≤ M by dsimp [M]; positivity) hφs hψs hK hE (fun _ hu x => hQPoint j (σ k) hu x) initial
        change Integrable Test ((P (σ k)).map (Φ (σ k))) ∧ (∫ q, Test q ∂(P (σ k)).map (Φ (σ k))) ≤ C
        rw [integrable_map_measure hTest.measurable.aestronglyMeasurable (hΦ (σ k)).aemeasurable,
          integral_map (hΦ (σ k)).aemeasurable hTest.measurable.aestronglyMeasurable]
        have he : Test ∘ Φ (σ k) = fun ω => testedPathDrift φ ψ initial t (A (σ k) j ω) ^ 4 := by
          funext ω
          exact congrArg (fun v => testedPathDrift φ ψ initial t v ^ 4) (hProj (σ k) j ω)
        simpa only [he, Test, hProj, C] using hBound
      · intro s hs t hst J G
        let Test (q : TemperedJointLawSpace) := G (J.restrict (jointPastObservations s q)) *
          (testedPathDrift φ ψ initial t (temperedJointField j q) - testedPathDrift φ ψ initial s (temperedJointField j q))
        have hTest : Continuous Test :=
          (G.continuous.comp (continuous_pi fun i => continuous_jointPastObservation s i)).mul
            (((continuous_testedPathDrift hφ.continuous hφc hψ hψc initial t).comp (continuous_temperedJointField j)).sub
              ((continuous_testedPathDrift hφ.continuous hφc hψ hψc initial s).comp (continuous_temperedJointField j)))
        let S (N : ℕ) (u : ℝ) (ω : Ω N) := ∫ r in 0..u, ∫ x, φ x *
          regularizedDriftSource (η N) (V N j).control (V N j).field ω r x
        have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
        have hSi (N : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : MemLp (S N u) 2 (P N) := by
          have h0 : 0 ≤ u := by
            rcases (show u = s ∨ u = t from by simpa using hu) with rfl | rfl
            · exact hs.le
            · exact hs.le.trans hst.le
          exact (hSource N hNonneg j φ hφ.continuous.measurable K hK₀ hK u h0).1
        have hSl (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
            Tendsto (fun N => eLpNorm (S N u) 2 (P N)) atTop (𝓝 0) := by
          have h0 : 0 ≤ u := by
            rcases (show u = s ∨ u = t from by simpa using hu) with rfl | rfl
            · exact hs.le
            · exact hs.le.trans hst.le
          apply tendsto_replayPrimitive_eLpNorm_zero (fun N => S N u) (fun N => hSi N u hu)
          intro N
          rw [← hMesh N]
          exact (hSource N hNonneg j φ hφ.continuous.measurable K hK₀ hK u h0).2
        have hPre := replay_testedDrift_cylinder_increment_tendsto_zero W η (fun N => (hη N).le)
          (fun N => V N j) (fun N => A N j) (fun N => A N 0) (fun N => A N 1) (fun N => hA N j)
          Q (fun N => (hQ N).1) (fun N => hAdapted N 0) (fun N => hAdapted N 1)
          (fun N u hu x => by simpa only [if_pos hu] using hAv N j u hu.le x)
          (fun N => hSupport N j) hφ hφ₁ hφ₂ hΔ hK hD hE hs hst.le J G hSi hSl
        have hLim := hPre.comp hσ.tendsto_atTop
        apply hLim.congr
        intro k
        simp only [Function.comp_apply]
        change testedIncrementExpectation (P (σ k)) (fun ω => G (J.restrict (jointPastObservations s (Φ (σ k) ω)))) s t
          (fun u ω => testedPathDrift φ ψ initial u (A (σ k) j ω)) = ∫ q, Test q ∂(P (σ k)).map (Φ (σ k))
        rw [integral_map (hΦ (σ k)).aemeasurable hTest.measurable.aestronglyMeasurable]
        simp only [testedIncrementExpectation, Test, hProj]
        rfl
    · intro hη₀
      constructor
      · apply testedJointSquare_martingale_at_weak_limit hWeak j hφ.continuous hψ hφc hψc initial
        · intro T hT
          let M := regularizedTwelfthMomentBound T ^ 4
          let C := 8 * (8 * ((2 * R) ^ 4 * (K ^ 4 * M) + initial ^ 4) +
            (1 / 2 : ℝ) ^ 4 * (T ^ 4 * ((2 * R) ^ 4 * (E ^ 4 * M))))
          let C₁ := T ^ 4 * ((2 * R) ^ 4 * ((K ^ 2) ^ 4 * (1 + M)))
          refine ⟨2 * (C + (1 + C₁)), by dsimp [C, C₁, M]; positivity, ?_⟩
          intro k t ht
          let L (ω : Ω (σ k)) := testedPathDrift φ ψ initial t (A (σ k) j ω)
          let J (ω : Ω (σ k)) := testedPathPositiveSquareCompensator φ t (A (σ k) j ω)
          have hL : Measurable L :=
            (continuous_testedPathDrift hφ.continuous hφc hψ hψc initial t).measurable.comp (hA (σ k) j)
          have hJ : Measurable J :=
            (continuous_testedPathPositiveSquareCompensator hφ.continuous hφc t).measurable.comp (hA (σ k) j)
          have hL₄ : Integrable (fun ω => L ω ^ 4) (P (σ k)) ∧ (∫ ω, L ω ^ 4 ∂P (σ k)) ≤ C :=
            testedPathDrift_fourthMoment (A (σ k) j) (hA (σ k) j) ht hφ.continuous hψ hφc hψc
              hR (by dsimp [M]; positivity : 0 ≤ M) hφs hψs hK hE (fun _ hu x => hQPoint j (σ k) hu x) initial
          have hJ₄ : Integrable (fun ω => J ω ^ 4) (P (σ k)) ∧ (∫ ω, J ω ^ 4 ∂P (σ k)) ≤ C₁ :=
            testedSquareRate_fourthMoment (A (σ k) j) (hA (σ k) j) ht hφ.continuous hφc
              (continuous_id.max continuous_const) hR (by dsimp [M]; positivity : 0 ≤ M)
              hφs hK posPart_fourth_le (fun _ hu x => hQPoint j (σ k) hu x)
          have hL₂ : Integrable (fun ω => (L ω ^ 2) ^ 2) (P (σ k)) ∧ (∫ ω, (L ω ^ 2) ^ 2 ∂P (σ k)) ≤ C := by
            simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide] using hL₄
          have hBound := secondMoment_sub (hL.pow_const 2) hJ hL₂ (secondMoment_of_fourthMoment hJ hJ₄)
          let Test (q : TemperedJointLawSpace) := testedJointSquare j φ ψ initial t q ^ 2
          have hTest : Continuous Test := (continuous_testedJointSquare j hφ.continuous hψ hφc hψc initial t).pow 2
          change Integrable Test ((P (σ k)).map (Φ (σ k))) ∧
            (∫ q, Test q ∂(P (σ k)).map (Φ (σ k))) ≤ _
          rw [integrable_map_measure hTest.measurable.aestronglyMeasurable (hΦ (σ k)).aemeasurable,
            integral_map (hΦ (σ k)).aemeasurable hTest.measurable.aestronglyMeasurable]
          have hEq : Test ∘ Φ (σ k) = fun ω => (L ω ^ 2 - J ω) ^ 2 := by
            funext ω
            simp only [Function.comp_apply, Test, testedJointSquare, hProj, L, J]
          rw [hEq]
          simpa only [Test, testedJointSquare, hProj, L, J] using hBound
        · intro s hs t hst J G
          let g (N : ℕ) (ω : Ω N) := G (J.restrict (jointPastObservations s (Φ N ω)))
          have hg (N : ℕ) : Measurable[(F N).filtration s] (g N) :=
            measurable_jointCylinder_of_adapted (A N 0) (A N 1) (Q N) (hAdapted N 0) (hAdapted N 1)
              (hQ N).1.2.1 s J G
          let Test (q : TemperedJointLawSpace) := G (J.restrict (jointPastObservations s q)) *
            (testedJointSquare j φ ψ initial t q - testedJointSquare j φ ψ initial s q)
          have hTest : Continuous Test :=
            (G.continuous.comp (continuous_pi fun i => continuous_jointPastObservation s i)).mul
              ((continuous_testedJointSquare j hφ.continuous hψ hφc hψc initial t).sub
                (continuous_testedJointSquare j hφ.continuous hψ hφc hψc initial s))
          let S (N : ℕ) (u : ℝ) (ω : Ω N) := ∫ r in 0..u, ∫ x, φ x *
            regularizedDriftSource (η N) (V N j).control (V N j).field ω r x
          have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
          have hS (N : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :=
            hSource N hNonneg j φ hφ.continuous.measurable K hK₀ hK u (by
              rcases (show u = s ∨ u = t from by simpa using hu) with rfl | rfl
              · exact hs.le
              · exact hs.le.trans hst.le)
          have hSl (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
              Tendsto (fun N => eLpNorm (S N u) 2 (P N)) atTop (𝓝 0) := by
            apply tendsto_replayPrimitive_eLpNorm_zero (fun N => S N u) (fun N => (hS N u hu).1)
            intro N
            rw [← hMesh N]
            exact (hS N u hu).2
          have hPre := replay_testedSquare_convergence W η (fun N => (hη N).le) hη₀
            (fun N => V N j) (fun N => A N j) (fun N => hA N j)
            (fun N u hu x => by simpa only [if_pos hu] using hAv N j u hu.le x)
            (fun N => hSupport N j) hφ hφc hψ hψc hφ₁ hφ₂ hΔ hK hD hE hR
            (show 0 ≤ regularizedTwelfthMomentBound t ^ 4 by positivity) hφs hψs hs hst.le
            (fun N _ hu x => hQPoint j N hu x) g hg (norm_nonneg G) (fun _ _ => G.norm_coe_le_norm _)
            (fun N u hu => (hS N u hu).1) hSl
          apply (hPre.comp hσ.tendsto_atTop).congr
          intro k
          change _ = ∫ q, Test q ∂(P (σ k)).map (Φ (σ k))
          rw [integral_map (hΦ (σ k)).aemeasurable hTest.measurable.aestronglyMeasurable]
          simp only [Function.comp_apply, Test, testedJointSquare, testedIncrementExpectation,
            testedCompensatedProduct, hProj, pow_two]
          rfl
      · intro l
        let a : ℝ := (rationalSpatialEndpoints l).1
        let b : ℝ := (rationalSpatialEndpoints l).2
        let v := max (b - a) 0
        let Y (N : ℕ) (u : ℝ) (ω : Ω N) := Q N ω l ⟨max u 0, mem_Ici.mpr (le_max_right _ _)⟩
        have hY (N : ℕ) {T u : ℝ} (hu : u ∈ Icc 0 T) :
            Measurable (Y N u) ∧ Integrable (fun ω => Y N u ω ^ 4) (P N) ∧
              (∫ ω, Y N u ω ^ 4 ∂P N) ≤ 3 * (T * v) ^ 2 := by
          have hYeq (ω : Ω N) : Y N u ω = Q N ω l ⟨u, hu.1⟩ := by
            unfold Y
            congr 1
            exact Subtype.ext (max_eq_left hu.1)
          have hYmeas := ((hQ N).1.2.1 l ⟨u, hu.1⟩).mono ((F N).filtration.le _) le_rfl
          have hM := (W N).rationalCoordinate_fourthMoment (Q N) (hQ N).1 l hu.1
          dsimp only at hM
          rw [Real.volume_Ioc, ENNReal.toReal_ofReal'] at hM
          have hv : 0 ≤ v := le_max_right _ _
          have hUV : u * v ≤ T * v := mul_le_mul_of_nonneg_right hu.2 hv
          have hFn : Y N u = fun ω => Q N ω l ⟨u, hu.1⟩ := funext hYeq
          refine ⟨by rw [hFn]; exact hYmeas, by simpa only [hYeq] using hM.1, ?_⟩
          rw [show (∫ ω, Y N u ω ^ 4 ∂P N) = _ from by simpa only [hYeq] using hM.2]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hu.1 hv) hUV 2) (by norm_num)
        apply testedJointNoiseCross_martingale_at_weak_limit hWeak j hφ.continuous hψ hφc hψc initial l
        · intro T hT
          let M := regularizedTwelfthMomentBound T ^ 4
          let C := 8 * (8 * ((2 * R) ^ 4 * (K ^ 4 * M) + initial ^ 4) +
            (1 / 2 : ℝ) ^ 4 * (T ^ 4 * ((2 * R) ^ 4 * (E ^ 4 * M))))
          let C₁ := T ^ 4 * (v ^ 4 * (K ^ 4 * (1 + M)))
          refine ⟨2 * ((C + 3 * (T * v) ^ 2) / 2 + (1 + C₁)), by dsimp [C, C₁, M]; positivity, ?_⟩
          intro k u hu
          let L (ω : Ω (σ k)) := testedPathDrift φ ψ initial u (A (σ k) j ω)
          let N (ω : Ω (σ k)) := Y (σ k) u ω
          let J (ω : Ω (σ k)) :=
            testedPathTimeIntegral Real.sqrt (rationalSpatialTest l φ) u (A (σ k) j ω)
          have hL : Measurable L :=
            (continuous_testedPathDrift hφ.continuous hφc hψ hψc initial u).measurable.comp (hA (σ k) j)
          have hJ : Measurable J :=
            (continuous_testedPathTimeIntegral_rationalTest Real.continuous_sqrt hφ.continuous l u).measurable.comp
              (hA (σ k) j)
          have hN : Measurable N := (hY (σ k) hu).1
          have hL₄ : Integrable (fun ω => L ω ^ 4) (P (σ k)) ∧ (∫ ω, L ω ^ 4 ∂P (σ k)) ≤ C :=
            testedPathDrift_fourthMoment (A (σ k) j) (hA (σ k) j) hu hφ.continuous hψ hφc hψc
              hR (by dsimp [M]; positivity : 0 ≤ M) hφs hψs hK hE (fun _ hr x => hQPoint j (σ k) hr x) initial
          have hJ₄ : Integrable (fun ω => J ω ^ 4) (P (σ k)) ∧ (∫ ω, J ω ^ 4 ∂P (σ k)) ≤ C₁ :=
            testedPathRationalRate_fourthMoment (A (σ k) j) (hA (σ k) j) l hu hφ.continuous Real.continuous_sqrt
              (by dsimp [M]; positivity : 0 ≤ M) hK sqrt_fourth_le (fun _ hr x => hQPoint j (σ k) hr x)
          have hProduct := testedProduct_secondMoment hL hN hL₄ (hY (σ k) hu).2
          have hBound := secondMoment_sub (hL.mul hN) hJ hProduct (secondMoment_of_fourthMoment hJ hJ₄)
          let Test (q : TemperedJointLawSpace) := testedJointNoiseCross j φ ψ initial l u q ^ 2
          have hTest : Continuous Test :=
            (continuous_testedJointNoiseCross j hφ.continuous hψ hφc hψc initial l u).pow 2
          change Integrable Test ((P (σ k)).map (Φ (σ k))) ∧
            (∫ q, Test q ∂(P (σ k)).map (Φ (σ k))) ≤ _
          rw [integrable_map_measure hTest.measurable.aestronglyMeasurable (hΦ (σ k)).aemeasurable,
            integral_map (hΦ (σ k)).aemeasurable hTest.measurable.aestronglyMeasurable]
          have hEq : Test ∘ Φ (σ k) = fun ω => (L ω * N ω - J ω) ^ 2 := by
            funext ω
            simp only [Function.comp_apply, Test, testedJointNoiseCross, hProj, L, N, J]
            rfl
          rw [hEq]
          change _ ∧ (∫ ω, (Test ∘ Φ (σ k)) ω ∂P (σ k)) ≤ _
          rw [hEq]
          exact hBound
        · intro s hs t hst I G
          let g (N : ℕ) (ω : Ω N) := G (I.restrict (jointPastObservations s (Φ N ω)))
          have hg (N : ℕ) : Measurable[(F N).filtration s] (g N) :=
            measurable_jointCylinder_of_adapted (A N 0) (A N 1) (Q N) (hAdapted N 0) (hAdapted N 1)
              (hQ N).1.2.1 s I G
          let Test (q : TemperedJointLawSpace) := G (I.restrict (jointPastObservations s q)) *
            (testedJointNoiseCross j φ ψ initial l t q - testedJointNoiseCross j φ ψ initial l s q)
          have hTest : Continuous Test :=
            (G.continuous.comp (continuous_pi fun i => continuous_jointPastObservation s i)).mul
              ((continuous_testedJointNoiseCross j hφ.continuous hψ hφc hψc initial l t).sub
                (continuous_testedJointNoiseCross j hφ.continuous hψ hφc hψc initial l s))
          let S (N : ℕ) (u : ℝ) (ω : Ω N) := ∫ r in 0..u, ∫ x, φ x *
            regularizedDriftSource (η N) (V N j).control (V N j).field ω r x
          have hSlab (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : u ∈ Icc 0 t := by
            rcases (show u = s ∨ u = t from by simpa using hu) with rfl | rfl
            · exact ⟨hs.le, hst.le⟩
            · exact ⟨hs.le.trans hst.le, le_rfl⟩
          have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
          have hS (N : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :=
            hSource N hNonneg j φ hφ.continuous.measurable K hK₀ hK u (hSlab u hu).1
          have hSl (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
              Tendsto (fun N => eLpNorm (S N u) 2 (P N)) atTop (𝓝 0) := by
            apply tendsto_replayPrimitive_eLpNorm_zero (fun N => S N u) (fun N => (hS N u hu).1)
            intro N
            rw [← hMesh N]
            exact (hS N u hu).2
          have hY₂ (N : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :=
            testedL2Norm_le_of_secondMoment (hY N (hSlab u hu)).1
              (secondMoment_of_fourthMoment (hY N (hSlab u hu)).1 (hY N (hSlab u hu)).2)
          have hPre := replay_testedNoiseCross_convergence W η (fun N => (hη N).le) hη₀
            (fun N => V N j) (fun N => A N j) (fun N => hA N j) Q (fun N => (hQ N).1) l
            (fun N u hu x => by simpa only [if_pos hu] using hAv N j u hu.le x)
            (fun N => hSupport N j) hφ hφ₁ hφ₂ hΔ hK hD hE hs hst.le
            g hg (norm_nonneg G) (fun _ _ => G.norm_coe_le_norm _)
            (fun N u hu => (hS N u hu).1) hSl (fun N u hu => (hY₂ N u hu).1) ⟨_, fun N u hu => (hY₂ N u hu).2⟩
          apply (hPre.comp hσ.tendsto_atTop).congr
          intro k
          change _ = ∫ q, Test q ∂(P (σ k)).map (Φ (σ k))
          rw [integral_map (hΦ (σ k)).aemeasurable hTest.measurable.aestronglyMeasurable]
          simp only [Function.comp_apply, Test, testedJointNoiseCross, testedIncrementExpectation,
            testedCompensatedProduct, hProj]
          rfl
  · intro s hs n r a hr ξ g hg C hC
    apply jointRightPast_rationalFuturePhase_of_completed (μ : Measure TemperedJointLawSpace) ?_ hs r a hr ξ hg hC
    intro t ht l S b hS ζ f hf M hM
    apply jointCompletedPast_rationalFuturePhase_at_weak_limit hWeak t S b ζ ?_ hf hM
    intro k J G
    exact (W (σ k)).jointLaw_integral_mul_rationalFuturePhase
      (A (σ k) 0) (A (σ k) 1) (Q (σ k)) (hQ (σ k)).1 (hΦ (σ k))
      (hAdapted (σ k) 0) (hAdapted (σ k) 1) ht S b hS ζ J G

end SBM

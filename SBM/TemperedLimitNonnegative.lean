import SBM.TemperedLimitNegativeCylinder
import SBM.TemperedLocalHeatMollification
import SBM.TemperedReplayMildLimit

open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

open MeasureTheory Set Filter Topology
open scoped NNReal
open SBM.SelectionSampler

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- The actual tested square-root Walsh limit is nonnegative at every
space-time point simultaneously. On negative cylinders the coefficient
vanishes, so the localized deterministic heat maximum principle applies. -/
theorem HasTentTestedWalshEquations.ae_nonnegative
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hW : HasTentTestedWalshEquations μ W)
    (hInit : ∀ j, ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x) :
    ∀ j, ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x := by
  let test (p : ℕ × ℚ) := localHeatTest p.1 (p.2 : ℝ)
  have hLocal := hW.ae_testedHeat_on_rational_negative_cylinders test
    (fun p => localHeatTest_contDiff p.1 p.2) (fun p => localHeatTest_compact p.1 p.2)
  intro j
  have hInitial : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ x, (temperedJointField j q).testedValue 0 x = tent x :=
    (measurePreserving_temperedLimitSample μ).quasiMeasurePreserving.tendsto_ae.eventually (hInit j)
  filter_upwards [hLocal, hInitial] with q hq hq₀
  let p := temperedJointField j q
  let U (t x : ℝ) := -p.testedValue t x
  have hUC : Continuous (fun z : ℝ × ℝ => U z.1 z.2) :=
    (TemperedPathSpace.continuous_testedValue.comp
      (show Continuous (fun z : ℝ × ℝ => (p, z)) from continuous_const.prodMk continuous_id)).neg
  have hU₀ (x : ℝ) : U 0 x ≤ 0 := by
    change -p.testedValue 0 x ≤ 0
    change ∀ x, p.testedValue 0 x = tent x at hq₀
    rw [hq₀]
    exact neg_nonpos.mpr (tent_nonneg x)
  have hGrowth (T : ℝ) (_hT : 0 ≤ T) :
      ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, U t x ≤ M * Real.exp (|x| / 2) := by
    obtain ⟨M, hM, hBound⟩ := p.uniformGrowth_toSurface.bound T
      (show (0 : ℝ) < 1 / 2 by norm_num)
    refine ⟨M, hM, ?_⟩
    intro t ht x
    have hb := hBound p.toSurface (mem_singleton _) (⟨t, ht.1⟩, x) ht.2
    have he : p.testedValue t x = p.toSurface (⟨t, ht.1⟩, x) := by
      simpa only [TemperedPathSpace.testedValue] using p.toSurface.asPath_of_nonneg ht.1 x
    change Real.exp (-(1 / 2 : ℝ) * |x|) * |p.toSurface (⟨t, ht.1⟩, x)| ≤ M at hb
    rw [← he] at hb
    have h := mul_le_mul_of_nonneg_right hb (Real.exp_nonneg ((1 / 2 : ℝ) * |x|))
    rw [mul_right_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at h
    have hExp : (1 / 2 : ℝ) * |x| = |x| / 2 := by ring
    rw [hExp] at h
    exact (neg_le_abs _).trans h
  have hNonpos := tempered_nonpos_of_rational_local_heat U hUC hU₀ hGrowth (by
    intro a b c d x n ha hab hcd hSupport hPos
    have h := hq j a b c d (n, x) ha hab hcd
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun he => hy (hSupport he)))
      (fun s hs y hy => neg_pos.mp (hPos s hs y hy))
    change testedPathPairing id (localHeatTest n x) p b -
        testedPathPairing id (localHeatTest n x) p a = _ at h
    change (∫ y, localHeatTest n x y * -p.testedValue b y) -
      (∫ y, localHeatTest n x y * -p.testedValue a y) =
        (1 / 2) * ∫ t in (a : ℝ)..(b : ℝ), ∫ y,
          deriv (deriv (localHeatTest n x)) y * -p.testedValue t y
    unfold testedPathPairing at h
    simp only [id_eq] at h
    simp only [mul_neg, integral_neg, intervalIntegral.integral_neg]
    linarith)
  exact fun t ht x => neg_nonpos.mp (hNonpos t ht x)

/-- The actual replay limit has two nonnegative fields, exact tent
initial data and both pointwise mild identities on its common basis. -/
theorem exists_tentDyadicTemperedNonnegativeMildLimit
    (η : ℕ → ℝ) (hη : ∀ N, 0 < η N) (hη₀ : Tendsto η atTop (𝓝 0))
    {D radius Rw : ℝ} (hD : 0 < D)
    (p : ℕ → ProposalParameters) (β K : ℝ)
    (hMesh : ∀ N, (p N).mesh = SelectionPacking.dyadicRadius N)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hw : LipschitzWith Lw w) (hR : 0 ≤ radius)
    (hw₀ : ∀ y, radius < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) (hwNonneg : ∀ x, 0 ≤ w x)
    (lower : ℕ → ℝ := fun _ => 0)
    (hLower : ∀ N, CanonicalReplayRectangleLower (D := D) (hη N) N (p N) β K w
      hw.continuous.measurable hunit (lower N) := by
        intro N
        exact canonicalReplayRectangleLower_zero (hη N) N (p N) β K w hw.continuous.measurable hunit) :
    ∃ (laws : ℕ → ProbabilityMeasure TemperedJointLawSpace)
      (μ : ProbabilityMeasure TemperedJointLawSpace) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (laws ∘ σ) atTop (𝓝 μ) ∧
      (∀ N j, Measure.map (temperedJointField j) (laws N : Measure TemperedJointLawSpace) =
        gaussianNoiseMeasure.map (canonicalTemperedReference (hη N))) ∧
      (∀ j, ∀ᵐ q ∂(μ : Measure TemperedJointLawSpace),
        ∀ x, (temperedJointField j q).testedValue 0 x = tent x) ∧
      (∀ j, ∀ᵐ q : TemperedLimitSample (μ : Measure TemperedJointLawSpace)
        ∂(μ : Measure TemperedJointLawSpace).completion,
        ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x) ∧
      (∀ N, lower N ≤ ∫ q, observationDistance observationMeasure (temperedJointObservation q)
        ∂(laws N : Measure TemperedJointLawSpace)) ∧
      (∀ N j t, 0 ≤ t → ∀ x,
        Integrable (fun q => (temperedJointField j q).testedValue t x ^ 4) (laws N : Measure TemperedJointLawSpace) ∧
        (∫ q, (temperedJointField j q).testedValue t x ^ 4 ∂(laws N : Measure TemperedJointLawSpace)) ≤
          regularizedTwelfthMomentBound t ^ 4) ∧
      ∃ W : WhiteNoise (temperedLimitBasis (μ : Measure TemperedJointLawSpace)),
        HasTentTestedWalshEquations (μ : Measure TemperedJointLawSpace) W ∧
        HasTentPointwiseMildEquations (μ : Measure TemperedJointLawSpace) W := by
  obtain ⟨laws, μ, σ, hσ, hWeak, hCanonical, hInit, hSep, hPrePoints, W, hTested, hMild⟩ :=
    exists_tentDyadicTemperedMildLimit η hη hη₀ hD p β K hMesh hw hR hw₀ hunit hRw hwb hwNonneg lower hLower
  exact ⟨laws, μ, σ, hσ, hWeak, hCanonical, hInit, hTested.ae_nonnegative hInit, hSep, hPrePoints, W, hTested, hMild⟩

end SBM

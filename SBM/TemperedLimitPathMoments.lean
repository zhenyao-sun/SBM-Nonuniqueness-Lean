import SBM.TemperedLimitPointMoments

open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open SBM.SelectionSampler

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

private theorem abs_tent_le_one (x : ℝ) : |tent x| ≤ 1 := by
  rw [abs_of_nonneg (tent_nonneg x)]
  exact tent_le_one x

/-- The uniform even moments of the heat-centered field give every
weighted path moment required by the archived solution definition. -/
theorem HasTentPointwiseMildEquations.integrable_tentLimit_weightedSup
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {T κ p : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hp : 1 ≤ p) :
    Integrable (fun q => weightedSup κ T (temperedJointField j q).testedValue ^ p) μ := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 8 p)
  have hm₀ : 0 < m := by
    exact_mod_cast ((show (0 : ℝ) ≤ 8 by norm_num).trans_lt ((le_max_left _ _).trans_lt hm))
  let r : ℝ≥0∞ := ((2 * m : ℕ) : ℝ≥0∞)
  have hr : 1 ≤ r := by
    change 1 ≤ ((2 * m : ℕ) : ℝ≥0∞)
    exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hrTop : r ≠ ⊤ := ENNReal.natCast_ne_top _
  have hQ : 8 < ((2 * m : ℕ) : ℝ) := by push_cast; linarith [le_max_left (8 : ℝ) p]
  have hpQ : p < ((2 * m : ℕ) : ℝ) := by push_cast; linarith [le_max_right (8 : ℝ) p]
  let X := temperedJointField j
  have hX : Measurable X := (continuous_temperedJointField j).measurable
  let v := boundedHeatPath (fun x => -tent x) continuous_tent.neg
    (fun x => by simpa only [abs_neg] using abs_tent_le_one x)
  let Z := v.translate ∘ X
  have hZ : Measurable Z := v.continuous_translate.measurable.comp hX
  apply integrable_weightedSup_rpow_of_centeredHeatPathLaw hX tent continuous_tent abs_tent_le_one hQ
    (archivedMarginalRectangleMoments_of_even_norm_bounds hm₀ ?_) hT hκ hp hpQ
  intro N
  have hN : (0 : ℝ) ≤ N := by positivity
  obtain ⟨C, hC, hPoint⟩ := hMild.exists_uniform_tentLimitField_moment j hNonneg hN r hrTop
  obtain ⟨D, hD, hConvolution⟩ :=
    hMild.exists_uniform_tentLimitField_convolution_increment j hNonneg hN hm₀
  let A := max ((C.toReal + 1) ^ 2) D
  have hA : 0 ≤ A := hD.trans (le_max_right _ _)
  let Q := μ.map Z
  have hId := measurePreserving_temperedLimitSample μ
  have hMP : MeasurePreserving (Z ∘ (id : TemperedLimitSample μ → TemperedJointLawSpace))
      μ.completion Q := by
    refine ⟨hZ.comp hId.measurable, ?_⟩
    rw [← Measure.map_map hZ hId.measurable, hId.map_eq]
  have hEq := ae_tentLimitField_eq μ j hInit
  have hCenter (z : TemperedJointLawSpace) (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
      (Z z).testedValue t x = (X z).testedValue t x - heatFlow tent t x := by
    simp only [TemperedPathSpace.testedValue, TemperedSurface.asPath_of_nonneg _ ht]
    exact eval_boundedHeatCenter tent continuous_tent abs_tent_le_one (X z) (⟨t, ht⟩, x)
  have hBound (t x : ℝ) : |heatFlow tent t x| ≤ 1 :=
    abs_heatFlow_le continuous_tent.measurable abs_tent_le_one _ _
  refine ⟨A, hA, ?_, ?_⟩
  · intro i t ht x
    let F (v : TemperedPathSpace) := v.testedValue t x
    have hF : Continuous F := TemperedPathSpace.continuous_testedValue.comp
      (continuous_id.prodMk (continuous_const (y := (t, x))))
    have hNorm := eLpNorm_comp_measurePreserving (p := r) hF.aestronglyMeasurable hMP
    change eLpNorm F r Q ^ 2 ≤ _
    rw [← hNorm]
    have he : F ∘ (Z ∘ id) =ᵐ[μ.completion] fun q =>
        tentLimitField μ j q t x - heatFlow tent t x :=
      hEq.mono fun q h => by
        change (Z q).testedValue t x = _
        rw [hCenter q t ht.1 x]
        simp only [X, h t ht.1 x]
    rw [eLpNorm_congr_ae he]
    let c := -heatFlow tent t x
    have he₁ : (fun q => tentLimitField μ j q t x - heatFlow tent t x) =
        (fun q => tentLimitField μ j q t x) + (fun _ => c) := rfl
    have hc : eLpNorm (fun _ : TemperedLimitSample μ => c) r μ.completion ≤ 1 := by
      rw [eLpNorm_const _ hr₀ (IsProbabilityMeasure.ne_zero μ.completion),
        measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm_eq_enorm, Real.norm_eq_abs,
        show |c| = |heatFlow tent t x| from abs_neg _, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hBound t x)
    rw [he₁]
    have hsum : eLpNorm ((fun q => tentLimitField μ j q t x) + (fun _ => c)) r μ.completion ≤ C + 1 :=
      (eLpNorm_add_le (hPoint t ht x).1.1 aestronglyMeasurable_const hr).trans
        (add_le_add (hPoint t ht x).2 hc)
    refine (pow_le_pow_left' hsum 2).trans ?_
    calc
      (C + 1) ^ (2 : ℕ) = ENNReal.ofReal ((C.toReal + 1) ^ 2) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal hC, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · intro i t ht s hs x y
    let F (v : TemperedPathSpace) := v.testedValue t x - v.testedValue s y
    have hF : Continuous F := (TemperedPathSpace.continuous_testedValue.comp
      (continuous_id.prodMk (continuous_const (y := (t, x))))).sub (TemperedPathSpace.continuous_testedValue.comp
      (continuous_id.prodMk (continuous_const (y := (s, y)))))
    have hNorm := eLpNorm_comp_measurePreserving (p := r) hF.aestronglyMeasurable hMP
    change eLpNorm F r Q ^ 2 ≤ _
    rw [← hNorm]
    have he : F ∘ (Z ∘ id) =ᵐ[μ.completion] fun q =>
        (tentLimitField μ j q t x - heatFlow tent t x) -
        (tentLimitField μ j q s y - heatFlow tent s y) :=
      hEq.mono fun q h => by
        change (Z q).testedValue t x - (Z q).testedValue s y = _
        rw [hCenter q t ht.1 x, hCenter q s hs.1 y]
        simp only [X, h t ht.1 x, h s hs.1 y]
    rw [eLpNorm_congr_ae he]
    exact (hConvolution t ht s hs x y).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- The actual dyadic replay has a weak joint limit whose two fields
satisfy the full archived definition of solution on the common basis. -/
theorem exists_tentDyadicTemperedSolutionLimit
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
      (∀ N, lower N ≤ ∫ q, observationDistance observationMeasure (temperedJointObservation q)
        ∂(laws N : Measure TemperedJointLawSpace)) ∧
      (∀ N j t, 0 ≤ t → ∀ x,
        Integrable (fun q => (temperedJointField j q).testedValue t x ^ 4) (laws N : Measure TemperedJointLawSpace) ∧
        (∫ q, (temperedJointField j q).testedValue t x ^ 4 ∂(laws N : Measure TemperedJointLawSpace)) ≤
          regularizedTwelfthMomentBound t ^ 4) ∧
      (letI : IsProbabilityMeasure (μ : Measure TemperedJointLawSpace).completion :=
        ⟨show (μ : Measure TemperedJointLawSpace) univ = 1 from measure_univ⟩
      ∃ W : WhiteNoise (temperedLimitBasis (μ : Measure TemperedJointLawSpace)),
        ∀ j, IsSolution W.walshIntegral tent (tentLimitField (μ : Measure TemperedJointLawSpace) j)) := by
  obtain ⟨laws, μ, σ, hσ, hWeak, _, hInit, hNonneg, hSep, hPrePoints, W, _, hMild⟩ :=
    exists_tentDyadicTemperedNonnegativeMildLimit η hη hη₀ hD p β K hMesh hw hR hw₀ hunit hRw hwb hwNonneg lower hLower
  exact ⟨laws, μ, σ, hσ, hWeak, hSep, hPrePoints, W, fun j =>
    hMild.isSolution_of_path_moments j (hInit j) (hNonneg j) (fun _ hT _ hκ _ hp =>
      hMild.integrable_tentLimit_weightedSup j (hInit j) (hNonneg j) hT.le hκ hp)⟩

end SBM

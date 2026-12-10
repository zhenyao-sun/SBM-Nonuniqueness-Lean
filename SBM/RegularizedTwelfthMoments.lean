import SBM.RegularizedTwelfthHeatEnergy

open MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- A uniform L¹² norm budget for the regularized heat update with
free term bounded by one. -/
noncomputable def regularizedTwelfthMomentBound (t : ℝ) : ℝ :=
  2 + 11 * (Real.sqrt t / Real.sqrt Real.pi)

theorem monotone_regularizedTwelfthMomentBound : Monotone regularizedTwelfthMomentBound := by
  intro s t hst
  unfold regularizedTwelfthMomentBound
  gcongr

theorem two_le_regularizedTwelfthMomentBound (t : ℝ) : 2 ≤ regularizedTwelfthMomentBound t := by
  unfold regularizedTwelfthMomentBound
  exact le_add_of_nonneg_right (by positivity)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Once the twelfth-order Walsh estimate is available for the
predictable heat integrands, the pointwise norm budget is invariant
under the mild update and hence holds for a global regularized
solution. Both bounds are independent of the regularization. -/
theorem WhiteNoise.exists_global_regularized_mild_twelfth (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F)
    (hD : ∀ ω r x, |d.val ω r x| ≤ 1)
    (hWalsh : ∀ g : PredictableL2 F, walshMixedEnergy12 P g.val ≠ ∞ →
      eLpNorm (W.walshIntegral.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      (∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω) ∧
      ∀ p : SpaceTime, eLpNorm (fun ω => u ω p.1 p.2) 12 P ≤ ENNReal.ofReal (regularizedTwelfthMomentBound p.1) := by
  have hInit (p : SpaceTime) : eLpNorm (fun ω => d.val ω p.1 p.2) 12 P ≤ 1 := by
    refine (eLpNorm_mono (g := fun _ : Ω => (1 : ℝ)) (fun ω => ?_)).trans_eq ?_
    · simpa only [Real.norm_eq_abs, abs_one] using hD ω p.1 p.2
    · change eLpNorm (fun _ : Ω => (1 : ℝ)) 12 P = 1
      rw [eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top]
      simp
  refine W.exists_global_regularized_mild_with_pointwiseNorm hη d 12
    (fun p => ENNReal.ofReal (regularizedTwelfthMomentBound p.1)) (fun p => ?_) ?_
  · have hJ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (regularizedTwelfthMomentBound p.1) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((by norm_num : (1 : ℝ) ≤ 2).trans (two_le_regularizedTwelfthMomentBound _))
    exact (hInit p).trans hJ
  · intro v hNorm p ht g hg
    let E := Real.sqrt p.1 / Real.sqrt Real.pi
    let C := 11 * E
    have hC : 0 ≤ C := by unfold C E; positivity
    have hJ : regularizedTwelfthMomentBound p.1 = 2 + C := rfl
    have hM (z : SpaceTime) (hz : z.1 ∈ Ioo 0 p.1) :
        eLpNorm (fun ω => v.val ω z.1 z.2) 6 P ≤ ENNReal.ofReal (2 + C) := by
      have hw : AEStronglyMeasurable (fun ω => v.val ω z.1 z.2) P := (v.squareIntegrable z).aestronglyMeasurable
      refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hw).trans ((hNorm z).trans ?_)
      rw [← hJ]
      exact ENNReal.ofReal_le_ofReal (monotone_regularizedTwelfthMomentBound hz.2.le)
    have hE : walshMixedEnergy12 P g.val ≤ ENNReal.ofReal E * ENNReal.ofReal (2 + C) := by
      rw [hg]
      exact walshMixedEnergy12_regularizedConvolution_le hη.le ht.le v.val p.2 hM
    have hEfin : walshMixedEnergy12 P g.val ≠ ∞ :=
      (hE.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
    have hI : eLpNorm (W.walshIntegral.integral g : Ω → ℝ) 12 P ^ 2 ≤ (ENNReal.ofReal (1 + C)) ^ 2 := by
      refine (hWalsh g hEfin).trans ((mul_le_mul_left' hE 11).trans ?_)
      have he : (11 : ℝ≥0∞) * (ENNReal.ofReal E * ENNReal.ofReal (2 + C)) = ENNReal.ofReal (C * (2 + C)) := by
        rw [← mul_assoc, show (11 : ℝ≥0∞) = ENNReal.ofReal 11 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 11), ← ENNReal.ofReal_mul hC]
      rw [he, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + C)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hI' : eLpNorm (W.walshIntegral.integral g : Ω → ℝ) 12 P ≤ ENNReal.ofReal (1 + C) := by
      apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).1
      simpa only [ENNReal.rpow_two] using hI
    have hAdd := eLpNorm_add_le (d.squareIntegrable p).aestronglyMeasurable
      (Lp.aestronglyMeasurable (W.walshIntegral.integral g)) (by norm_num : (1 : ℝ≥0∞) ≤ 12)
    change eLpNorm ((fun ω => d.val ω p.1 p.2) + (W.walshIntegral.integral g : Ω → ℝ)) 12 P ≤ _
    calc
      _ ≤ 1 + ENNReal.ofReal (1 + C) := hAdd.trans (add_le_add (hInit p) hI')
      _ = ENNReal.ofReal (regularizedTwelfthMomentBound p.1) := by
        rw [hJ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity : 0 ≤ 1 + C)]
        congr 1
        ring

/-- The archived tent initial condition admits the same global
pointwise L¹² budget under the predictable Walsh estimate. -/
theorem WhiteNoise.exists_global_regularized_tent_twelfth (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η)
    (hWalsh : ∀ g : PredictableL2 F, walshMixedEnergy12 P g.val ≠ ∞ →
      eLpNorm (W.walshIntegral.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω x, u ω 0 x = tent x) ∧
      (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      (∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) ∧
      ∀ p : SpaceTime, MemLp (fun ω => u ω p.1 p.2) 12 P ∧
        eLpNorm (fun ω => u ω p.1 p.2) 12 P ≤ ENNReal.ofReal (regularizedTwelfthMomentBound p.1) := by
  have hTent (x : ℝ) : |tent x| ≤ 1 := by
    rw [abs_of_nonneg (tent_nonneg x)]
    exact tent_le_one x
  let d : BoundedPredictableField F := BoundedPredictableField.freeHeat tent continuous_tent.measurable hTent
  have hd (ω : Ω) (t x : ℝ) : |d.val ω t x| ≤ 1 := by
    by_cases ht : 0 ≤ t
    · simpa only [d, BoundedPredictableField.freeHeat, if_pos ht] using
        abs_heatFlow_le continuous_tent.measurable hTent t x
    · simp [d, BoundedPredictableField.freeHeat, ht]
  obtain ⟨u, hm, hzero, hMom, hSol, hNorm⟩ := W.exists_global_regularized_mild_twelfth hη d hd hWalsh
  refine ⟨u, hm, ?_, hMom, ?_, ?_⟩
  · intro ω x
    simpa [d, BoundedPredictableField.freeHeat, heatFlow] using hzero ω 0 x le_rfl
  · intro t ht x
    obtain ⟨g, hg, hEq⟩ := hSol t ht x
    exact ⟨g, hg, by simpa only [d, BoundedPredictableField.freeHeat, if_pos ht.le] using hEq⟩
  · intro p
    have hMeas : Measurable (fun ω => u ω p.1 p.2) :=
      (hm.mono F.predictable_le le_rfl).comp (measurable_id.prodMk measurable_const)
    exact ⟨⟨hMeas.aestronglyMeasurable, (hNorm p).trans_lt ENNReal.ofReal_lt_top⟩, hNorm p⟩

end SBM

import SBM.L2BoundedRows
import SBM.WalshFourthMixedEnergy

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace SBM

open private rowPairing rowPairing_memLp_and_sq_bound from SBM.L2BoundedRows

/-- A deterministic spatial weight turns a uniform base second-moment
bound into a quadratic bound for the integrated bracket. -/
theorem square_weighted_spatial_integral_budget
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure E} [SFinite μ]
    (k : E → ℝ) (hk : Measurable k) (hki : Integrable (fun z => k z ^ 2) μ)
    (v : Ω × E → ℝ) (hv : Measurable v) {M : ℝ}
    (hV : ∀ᵐ z ∂μ, Integrable (fun ω => v (ω, z) ^ 2) P ∧
      (∫ ω, v (ω, z) ^ 2 ∂P) ≤ M) :
    let J (ω : Ω) := ∫ z, k z ^ 2 * v (ω, z) ∂μ
    MemLp J 2 P ∧ (∫ ω, J ω ^ 2 ∂P) ≤ M * (∫ z, k z ^ 2 ∂μ) ^ 2 := by
  intro J
  let ν := μ.withDensity (fun z => ENNReal.ofReal (k z ^ 2))
  let b := ∫ z, k z ^ 2 ∂μ
  have hb : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  have hkM := (hk.pow_const 2).ennreal_ofReal
  have he : ν univ = ENNReal.ofReal b := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ fun _ => sq_nonneg _)]
  letI : IsFiniteMeasure ν := ⟨he.trans_lt ENNReal.ofReal_lt_top⟩
  have heR : ν.real univ = b := by rw [measureReal_def, he, ENNReal.toReal_ofReal hb]
  have hVν : ∀ᵐ z ∂ν, Integrable (fun ω => v (ω, z) ^ 2) P ∧
      (∫ ω, v (ω, z) ^ 2 ∂P) ≤ M := (withDensity_absolutelyContinuous _ _).ae_le hV
  have hL : (∫⁻ p, ENNReal.ofReal (v p ^ 2) ∂P.prod ν) ≤ ENNReal.ofReal M * ENNReal.ofReal b := by
    rw [lintegral_prod_symm' _ (hv.pow_const 2).ennreal_ofReal, ← he, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hVν] with z hz
    rw [← ofReal_integral_eq_lintegral_ofReal hz.1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hz.2
  have hi : Integrable (fun p => v p ^ 2) (P.prod ν) :=
    (lintegral_ofReal_ne_top_iff_integrable (hv.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hL)
  have hV₂ : MemLp v 2 (P.prod ν) := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr hi
  have hE : (∫ p, v p ^ 2 ∂P.prod ν) ≤ M * b := by
    rw [integral_prod_symm _ hi]
    refine (integral_mono_ae hi.integral_prod_right (integrable_const M) (hVν.mono fun _ h => h.2)).trans_eq ?_
    rw [integral_const, smul_eq_mul, heR, mul_comm]
  have hK₂ : MemLp (fun _ : Ω × E => (1 : ℝ)) 2 (P.prod ν) := memLp_const _
  have hRow : ∀ᵐ ω ∂P, (∫ _ : E, ((1 : ℝ) ^ 2) ∂ν) ≤ Real.sqrt b ^ 2 := by
    exact ae_of_all _ fun _ => by simp [integral_const, heR, Real.sq_sqrt hb]
  have hB := rowPairing_memLp_and_sq_bound hK₂ hV₂ (Real.sqrt_nonneg b) hRow
  have hJ : rowPairing ν (fun _ => 1) v = J := by
    funext ω
    change (∫ z, 1 * v (ω, z) ∂ν) = _
    simp only [one_mul]
    change (∫ z, v (ω, z) ∂μ.withDensity (fun z => ENNReal.ofReal (k z ^ 2))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hkM (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [J, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rw [hJ, Real.sq_sqrt hb] at hB
  refine ⟨hB.1, (hB.2.trans (mul_le_mul_of_nonneg_left hE hb)).trans_eq ?_⟩
  change b * (M * b) = M * b ^ 2
  ring


/-- A deterministic space-time multiplier and a uniform fourth-moment
bound for the random coefficient control both the Walsh fourth moment
and the second moment of its full bracket. -/
theorem WhiteNoise.walsh_test_moment_budget
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F)
    (k : SpaceTime → ℝ) (hk : Measurable k) (hi : Integrable (fun z => k z ^ 2) intensity)
    (v : Ω × SpaceTime → ℝ) (hv : Measurable v)
    (hg : g.val = fun p => k p.2 * v p) {M : ℝ} (hM : 0 ≤ M)
    (hV : ∀ᵐ z ∂intensity, k z ≠ 0 → Integrable (fun ω => v (ω, z) ^ 4) P ∧
      (∫ ω, v (ω, z) ^ 4 ∂P) ≤ M) :
    let X : Ω → ℝ := W.walshIntegral.integral g
    let J (ω : Ω) := ∫ z, g.val (ω, z) ^ 2 ∂intensity
    let b := ∫ z, k z ^ 2 ∂intensity
    MemLp X 4 P ∧ (∫ ω, X ω ^ 4 ∂P) ≤ (gaussianEvenStepConstant 2 * Real.sqrt M * b) ^ 2 ∧
      MemLp J 2 P ∧ (∫ ω, J ω ^ 2 ∂P) ≤ M * b ^ 2 := by
  intro X J b
  have hb : 0 ≤ b := integral_nonneg (fun _ => sq_nonneg _)
  have hMnorm : walshMixedEnergy 4 P g.val ≤ ENNReal.ofReal (Real.sqrt M * b) := by
    unfold walshMixedEnergy
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => sq_nonneg _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hV] with z hz
    by_cases hzero : k z = 0
    · simp [hg, hzero]
    rw [hg, show (fun ω => k z * v (ω, z)) = k z • (fun ω => v (ω, z)) from rfl,
      eLpNorm_const_smul, mul_pow]
    have hLp : eLpNorm (fun ω => v (ω, z)) 4 P ^ 4 ≤ ENNReal.ofReal M := by
      have he (ω : Ω) : ‖v (ω, z)‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (v (ω, z) ^ 4) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← enorm_pow,
          Real.enorm_of_nonneg (by positivity)]
      have hh := lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := P) (f := fun ω => v (ω, z))
        (q := 4) (by norm_num)
      simp_rw [he] at hh
      have hh' : (∫⁻ ω, ENNReal.ofReal (v (ω, z) ^ 4) ∂P) = eLpNorm (fun ω => v (ω, z)) 4 P ^ 4 := by
        simpa only [eLpNorm', ← ENNReal.rpow_natCast, ENNReal.toReal_ofNat,
          eLpNorm_eq_eLpNorm' (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞)] using hh
      rw [← hh', ← ofReal_integral_eq_lintegral_ofReal (hz hzero).1 (ae_of_all _ fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hz hzero).2
    have hLp₂ : eLpNorm (fun ω => v (ω, z)) 4 P ^ 2 ≤ ENNReal.ofReal (Real.sqrt M) := by
      apply (ENNReal.rpow_le_rpow_iff (by positivity : 0 < (2 : ℝ))).mp
      rw [ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, ← pow_mul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt hM]
      exact hLp
    rw [← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_right' hLp₂ _
  obtain ⟨hx, hX⟩ := W.walsh_fourthMoment_le_mixed g (mul_nonneg (Real.sqrt_nonneg _) hb) hMnorm
  let v₀ (p : Ω × SpaceTime) := if k p.2 = 0 then 0 else v p ^ 2
  have hv₀ : Measurable v₀ :=
    measurable_const.ite (measurableSet_eq_fun (hk.comp measurable_snd) measurable_const) (hv.pow_const 2)
  have hV₀ : ∀ᵐ z ∂intensity, Integrable (fun ω => v₀ (ω, z) ^ 2) P ∧
      (∫ ω, v₀ (ω, z) ^ 2 ∂P) ≤ M := by
    filter_upwards [hV] with z hz
    by_cases hzero : k z = 0
    · simp [v₀, hzero, hM]
    · simpa only [v₀, if_neg hzero, ← pow_mul, Nat.reduceMul] using hz hzero
  have hh := square_weighted_spatial_integral_budget (P := P) k hk hi v₀ hv₀ hV₀
  have hJ : (fun ω => ∫ z, k z ^ 2 * v₀ (ω, z) ∂intensity) = J := by
    funext ω
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [hg]
      by_cases hzero : k z = 0 <;> simp [v₀, hzero, mul_pow]
  rw [hJ] at hh
  exact ⟨hx, (hX.trans_eq (by ring)), hh.1, hh.2⟩

end SBM

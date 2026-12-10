import SBM.RegularizedGapWalsh

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F} {η : ℝ}

/-- At any nonnegative observation time the expected Walsh cross-energy
is the expectation of the product of the two Walsh martingales. -/
theorem WhiteNoise.integral_walshProcess_product_eq_crossEnergy
    (W : WhiteNoise F) (K L : PredictableL2 F) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, W.walshProcess K t ω * W.walshProcess L t ω ∂P) =
      ∫ ω, K.crossEnergy L t ω ∂P := by
  let τ : ℝ≥0 := ⟨t, ht⟩
  have h := (W.crossCompensated_martingale K L).setIntegral_eq (i := (0 : ℝ≥0)) (j := τ)
    (zero_le _) (s := univ) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  have h₀ : W.crossCompensated K L 0 =ᵐ[P] 0 := by
    have hcut : timeCut Ω 0 = ∅ := by simp [timeCut]
    filter_upwards [W.condExp_walshIntegral_nonpos K (s := 0) le_rfl,
      W.condExp_walshIntegral_nonpos L (s := 0) le_rfl] with ω hK hL
    change W.walshProcess K 0 ω = 0 at hK
    change W.walshProcess L 0 ω = 0 at hL
    simp [WhiteNoise.crossCompensated, hK, hL, PredictableL2.crossEnergy,
      PredictableL2.restrictTime, PredictableL2.restrict, hcut]
  have hZ : (∫ ω, W.crossCompensated K L t ω ∂P) = 0 := by
    change (∫ ω, W.crossCompensated K L 0 ω ∂P) = ∫ ω, W.crossCompensated K L t ω ∂P at h
    rw [← h, integral_congr_ae h₀]
    simp only [Pi.zero_apply, integral_zero]
  change (∫ ω, W.walshProcess K t ω * W.walshProcess L t ω - K.crossEnergy L t ω ∂P) = 0 at hZ
  have hProduct : Integrable (fun ω => W.walshProcess K t ω * W.walshProcess L t ω) P :=
    (W.memLp_walshProcess K t).integrable_mul (W.memLp_walshProcess L t)
  rw [integral_sub hProduct (K.integrable_crossEnergy L t)] at hZ
  exact sub_eq_zero.mp hZ

/-- A square-integrable affine Walsh likelihood weights an affine
Walsh observation by the expected cross-energy on the original basis. -/
theorem WhiteNoise.integral_affineWalsh_under_likelihood
    (W : WhiteNoise F) (K L : PredictableL2 F)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P) (hD₀ : ∀ t ω, 0 ≤ D t ω)
    {t T a b : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hDT : MemLp (D T) 2 P)
    (hDaff : D t =ᵐ[P] fun ω => 1 + a * W.walshProcess K t ω)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[F.filtration t] Y)
    (hYaff : Y =ᵐ[P] fun ω => b + W.walshProcess L t ω) :
    (∫ ω, Y ω ∂likelihoodMeasure P (D T)) =
      b + a * ∫ ω, K.crossEnergy L t ω ∂P := by
  let Q := likelihoodMeasure P (D T)
  let N := W.walshProcess K t
  let Z := W.walshProcess L t
  have hNi := W.memLp_walshProcess K t
  have hZi := W.memLp_walshProcess L t
  have hYi : MemLp Y 2 P := ((memLp_const b).add hZi).ae_eq hYaff.symm
  have hN₀ : (∫ ω, N ω ∂P) = 0 := W.integral_walshProcess_eq_zero K t
  have hZ₀ : (∫ ω, Z ω ∂P) = 0 := W.integral_walshProcess_eq_zero L t
  have hchange := setIntegral_likelihoodMeasure F.filtration t
    ((hD.1 T).measurable.mono (F.filtration.le T) le_rfl)
    (hD.integrable T) (hD₀ T) hY (hDT.integrable_mul hYi)
    (hD.condExp_ae_eq htT).symm (A := univ) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hchange
  change (∫ ω, Y ω ∂Q) = ∫ ω, D t ω * Y ω ∂P at hchange
  have hprod : (fun ω => D t ω * Y ω) =ᵐ[P]
      fun ω => (b + Z ω) + a * (b * N ω + N ω * Z ω) := by
    filter_upwards [hDaff, hYaff] with ω hDω hYω
    rw [hDω, hYω]
    change (1 + a * N ω) * (b + Z ω) = (b + Z ω) + a * (b * N ω + N ω * Z ω)
    ring
  have hFirst : Integrable (fun ω => b + Z ω) P :=
    (integrable_const b).add (hZi.integrable (by norm_num))
  have hSecond : Integrable (fun ω => b * N ω) P :=
    (hNi.integrable (by norm_num)).const_mul b
  have hThird : Integrable (fun ω => N ω * Z ω) P := hNi.integrable_mul hZi
  have hMix : Integrable (fun ω => b * N ω + N ω * Z ω) P := hSecond.add hThird
  rw [hchange, integral_congr_ae hprod,
    integral_add hFirst (hMix.const_mul a), integral_const_mul, integral_add hSecond hThird,
    integral_const_mul, integral_add (integrable_const b) (hZi.integrable (by norm_num)),
    integral_const, measureReal_univ_eq_one, one_smul, hN₀, hZ₀, mul_zero, zero_add, add_zero]
  rw [W.integral_walshProcess_product_eq_crossEnergy K L ht]

private theorem integral_gap_crossEnergy_le
    {u v : Field Ω} {K L : PredictableL2 F} {t T : ℝ} (htT : t ≤ T) (hη : 0 ≤ η)
    (hK : K.val = (timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (u p.1 p.2.1 p.2.2) - regularizedCoeff η (v p.1 p.2.1 p.2.2)))
    (hL : L.val = (timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (v p.1 p.2.1 p.2.2)))
    (hV₀ : ∀ ω r x, 0 ≤ v ω r x) (hOrder : ∀ ω r x, v ω r x ≤ u ω r x)
    (hu : Integrable ((timeCut Ω t).indicator (fun p : Ω × SpaceTime => u p.1 p.2.1 p.2.2))
      (noiseProductMeasure P))
    (hv : Integrable ((timeCut Ω t).indicator (fun p : Ω × SpaceTime => v p.1 p.2.1 p.2.2))
      (noiseProductMeasure P)) :
    (∫ ω, K.crossEnergy L t ω ∂P) ≤
      ((∫ p, (timeCut Ω t).indicator (fun q : Ω × SpaceTime => u q.1 q.2.1 q.2.2) p
        ∂noiseProductMeasure P) -
        ∫ p, (timeCut Ω t).indicator (fun q : Ω × SpaceTime => v q.1 q.2.1 q.2.2) p
          ∂noiseProductMeasure P) / 2 := by
  let S (Z : Field Ω) := (timeCut Ω t).indicator (fun p : Ω × SpaceTime => Z p.1 p.2.1 p.2.2)
  let Γ (p : Ω × SpaceTime) := (K.restrictTime t).val p * (L.restrictTime t).val p
  have hSi : Integrable (fun p => (S u p - S v p) / 2) (noiseProductMeasure P) :=
    (hu.sub hv).div_const 2
  have hCrossi : Integrable Γ (noiseProductMeasure P) :=
    (K.restrictTime t).squareIntegrable.integrable_mul (L.restrictTime t).squareIntegrable
  have hPoint (p : Ω × SpaceTime) : Γ p ≤ (S u p - S v p) / 2 := by
    change (timeCut Ω t).indicator K.val p * (timeCut Ω t).indicator L.val p ≤ _
    by_cases h : p ∈ timeCut Ω t
    · have h' : p ∈ timeCut Ω T := ⟨h.1, ⟨h.2.1.1, h.2.1.2.trans htT⟩, h.2.2⟩
      simp only [indicator_of_mem h, hK, hL, indicator_of_mem h', S]
      rw [mul_comm]
      exact regularizedCoeff_mixed_le hη (hV₀ _ _ _) (hOrder _ _ _)
    · simp only [S, indicator_of_notMem h, zero_mul, sub_self, zero_div]
      exact le_rfl
  have hΓ : (∫ p, Γ p ∂noiseProductMeasure P) = ∫ ω, K.crossEnergy L t ω ∂P :=
    integral_prod Γ hCrossi
  rw [← hΓ]
  exact (integral_mono hCrossi hSi hPoint).trans_eq (by
    change (∫ p, (S u p - S v p) / 2 ∂noiseProductMeasure P) = _
    rw [integral_div, integral_sub
      (show Integrable (S u) (noiseProductMeasure P) from hu)
      (show Integrable (S v) (noiseProductMeasure P) from hv)])

attribute [local irreducible] BoundedPredictableField.freeHeat regularizedGapLikelihood
  WhiteNoise.walshProcess

set_option maxHeartbeats 800000 in
/-- Under the actual ordered-gap likelihood, the smaller field has mean
total mass at most its initial mass plus one half per unit time. -/
theorem RegularizedReplayState.integral_mass_under_gapLikelihood_le
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (V : RegularizedReplayState W η (BoundedPredictableField.freeHeat g hg hBg))
    (hU : U.control = fun _ _ _ => 0) (hV : V.control = fun _ _ _ => 0)
    (hfi : Integrable f) (hgi : Integrable g) (hη : 0 ≤ η)
    (hV₀ : ∀ ω t x, 0 ≤ V.field ω t x)
    (hOrder : ∀ ω t x, V.field ω t x ≤ U.field ω t x)
    {z : ℝ} (hz : 0 < z) (hzEq : z = (∫ x, f x) - ∫ x, g x)
    {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    (∫ ω, (∫ x, V.field ω t x) ∂likelihoodMeasure P (regularizedGapLikelihood U.field V.field z T)) ≤
      (∫ x, g x) + t / 2 := by
  have hU₀ (ω : Ω) (r x : ℝ) : 0 ≤ U.field ω r x := (hV₀ ω r x).trans (hOrder ω r x)
  obtain ⟨Dmar, hD₀, _, _⟩ := U.gap_likelihood_martingale hf hg hBf hBg V hU hV hfi hgi hη
    hV₀ hOrder hz hzEq
  obtain ⟨K, hK, M, _, _, _, hMw, _, hMd, _, _⟩ :=
    U.exists_continuous_gap_mass_walsh hf hg hBf hBg V hU hV hfi hgi hη hV₀ hOrder hz hzEq T
  obtain ⟨L, hL, B, _, hBm, hBw, hBfield⟩ :=
    V.exists_continuous_unforced_mass hg hBg hV hgi hη hV₀ T
  let D := regularizedGapLikelihood U.field V.field z
  let Q := likelihoodMeasure P (D T)
  have hDaff (r : ℝ) (hr : r ∈ Icc 0 T) :
      D r =ᵐ[P] fun ω => 1 + z⁻¹ * W.walshProcess K r ω := by
    filter_upwards [(hMd r hr).symm, hMw r hr] with ω hd hm
    change D r ω = M r ω / z at hd
    rw [hd, hm, add_div, div_self hz.ne', div_eq_inv_mul]
  have hDt := hDaff t ⟨ht.le, htT⟩
  have hDT := hDaff T ⟨ht.le.trans htT, le_rfl⟩
  have hWalsh : MemLp (W.walshProcess K T) 2 P := W.memLp_walshProcess K T
  have hOne : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const 1
  have hAffine : MemLp (fun ω => 1 + z⁻¹ * W.walshProcess K T ω) 2 P :=
    hOne.add (hWalsh.const_mul z⁻¹)
  have hSquare : MemLp (D T) 2 P := hAffine.ae_eq hDT.symm
  have hEq := W.integral_affineWalsh_under_likelihood K L (D := D) Dmar hD₀ ht.le htT hSquare hDt
    (hBm t ht.le).stronglyMeasurable (hBw t)
  have hAC : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hBf' := (hBfield t ⟨ht, htT⟩).filter_mono hAC.ae_le
  change (∫ ω, (∫ x, V.field ω t x) ∂Q) ≤ _
  rw [← integral_congr_ae hBf', hEq]
  have hBound := integral_gap_crossEnergy_le htT hη hK hL hV₀ hOrder
    (U.integrable_unforced_mass_slab hf hBf hU hfi hU₀ t)
    (V.integrable_unforced_mass_slab hg hBg hV hgi hV₀ t)
  rw [U.integral_unforced_mass_slab hf hBf hU hfi hU₀ ht.le,
    V.integral_unforced_mass_slab hg hBg hV hgi hV₀ ht.le, ← mul_sub, ← hzEq] at hBound
  calc
    (∫ x, g x) + z⁻¹ * (∫ ω, K.crossEnergy L t ω ∂P) ≤
      (∫ x, g x) + z⁻¹ * (t * z / 2) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hz.le)) _
    _ = _ := by field_simp [hz.ne']

end SBM

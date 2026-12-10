import SBM.TemperedCompensatorRightLimit

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace SBM

/-- The real-valued L² seminorm, used below with a finite seminorm. -/
noncomputable def testedL2Norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) : ℝ :=
  (eLpNorm f 2 μ).toReal

/-- An increment of a tested process against one fixed past test. -/
noncomputable def testedIncrementExpectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → ℝ) (s t : ℝ) (F : ℝ → Ω → ℝ) : ℝ :=
  ∫ ω, G ω * (F t ω - F s ω) ∂μ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem testedHolderTriple : ENNReal.HolderTriple 2 2 1 := ⟨by simpa only [div_eq_mul_inv, one_mul, inv_one] using ENNReal.add_halves (1 : ℝ≥0∞)⟩

private theorem integrable_tested_mul {F H : Ω → ℝ}
    (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    Integrable (fun ω ↦ F ω * H ω) μ := by
  letI := testedHolderTriple
  exact memLp_one_iff_integrable.mp (hH.smul hF)

private theorem abs_integral_tested_mul_le {F H G : Ω → ℝ} {b : ℝ}
    (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) (hG : AEStronglyMeasurable G μ)
    (hb : ∀ᵐ ω ∂μ, |G ω| ≤ b) :
    |∫ ω, G ω * (F ω * H ω) ∂μ| ≤ b * (testedL2Norm μ F * testedL2Norm μ H) := by
  letI := testedHolderTriple
  have hi := integrable_tested_mul hF hH
  have hweighted := hi.bdd_mul' hG (by simpa only [Real.norm_eq_abs] using hb)
  have hC := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hH.1 hF.1
  have hnorm : (∫ ω, ‖F ω * H ω‖ ∂μ) ≤ testedL2Norm μ F * testedL2Norm μ H := by
    rw [integral_norm_eq_lintegral_enorm hi.1, ← eLpNorm_one_eq_lintegral_enorm,
      testedL2Norm, testedL2Norm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hH.eLpNorm_ne_top) hC
  by_cases hb₀ : 0 ≤ b
  · calc
      _ ≤ ∫ ω, ‖G ω * (F ω * H ω)‖ ∂μ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ ω, b * ‖F ω * H ω‖ ∂μ := by
        apply integral_mono_ae hweighted.norm (hi.norm.const_mul b)
        filter_upwards [hb] with ω hω
        rw [norm_mul, Real.norm_eq_abs (G ω)]
        exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hnorm hb₀
  · have hzero : μ = 0 := by
      have hempty : ∀ᵐ ω ∂μ, False :=
        hb.mono fun ω hω ↦ hb₀ ((abs_nonneg _).trans hω)
      simpa using hempty
    simp [hzero, testedL2Norm]

/-- The two endpoints alone control the error when the difference of the
observables factors as the source residual times a square-integrable factor.
The factorization may hold almost everywhere at each endpoint. -/
theorem abs_testedIncrementExpectation_sub_le_of_ae_mul {F H R D : ℝ → Ω → ℝ}
    {G : Ω → ℝ} {b s t : ℝ}
    (hG : AEStronglyMeasurable G μ) (hb : ∀ᵐ ω ∂μ, |G ω| ≤ b)
    (hF : ∀ u ∈ ({s, t} : Set ℝ), Integrable (F u) μ)
    (hH : ∀ u ∈ ({s, t} : Set ℝ), Integrable (H u) μ)
    (hR : ∀ u ∈ ({s, t} : Set ℝ), MemLp (R u) 2 μ)
    (hD : ∀ u ∈ ({s, t} : Set ℝ), MemLp (D u) 2 μ)
    (hfactor : ∀ u ∈ ({s, t} : Set ℝ), ∀ᵐ ω ∂μ, F u ω - H u ω = R u ω * D u ω) :
    |testedIncrementExpectation μ G s t F - testedIncrementExpectation μ G s t H| ≤
      b * (testedL2Norm μ (R t) * testedL2Norm μ (D t) +
        testedL2Norm μ (R s) * testedL2Norm μ (D s)) := by
  have hs : s ∈ ({s, t} : Set ℝ) := by simp
  have ht : t ∈ ({s, t} : Set ℝ) := by simp
  have hInt (V : ℝ → Ω → ℝ) (hV : ∀ u ∈ ({s, t} : Set ℝ), Integrable (V u) μ) :
      Integrable (fun ω ↦ G ω * (V t ω - V s ω)) μ :=
    ((hV t ht).sub (hV s hs)).bdd_mul' hG (by simpa only [Real.norm_eq_abs] using hb)
  have hprod (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
      Integrable (fun ω ↦ G ω * (R u ω * D u ω)) μ :=
    (integrable_tested_mul (hR u hu) (hD u hu)).bdd_mul' hG
      (by simpa only [Real.norm_eq_abs] using hb)
  have heq :
      testedIncrementExpectation μ G s t F - testedIncrementExpectation μ G s t H =
        (∫ ω, G ω * (R t ω * D t ω) ∂μ) - (∫ ω, G ω * (R s ω * D s ω) ∂μ) := by
    unfold testedIncrementExpectation
    rw [← integral_sub (hInt F hF) (hInt H hH), ← integral_sub (hprod t ht) (hprod s hs)]
    apply integral_congr_ae
    filter_upwards [hfactor s hs, hfactor t ht] with ω hωs hωt
    rw [← hωs, ← hωt]
    ring
  rw [heq, mul_add]
  exact (abs_sub _ _).trans (add_le_add
    (abs_integral_tested_mul_le (hR t ht) (hD t ht) hG hb)
    (abs_integral_tested_mul_le (hR s hs) (hD s hs) hG hb))

private theorem testedL2Norm_two_mul_sub_le {L R : Ω → ℝ}
    (hL : MemLp L 2 μ) (hR : MemLp R 2 μ) :
    testedL2Norm μ (fun ω ↦ 2 * L ω - R ω) ≤ 2 * testedL2Norm μ L + testedL2Norm μ R := by
  have htwo : eLpNorm ((2 : ℝ) • L) 2 μ = 2 * eLpNorm L 2 μ := by
    rw [eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    norm_num
  have hb := eLpNorm_sub_le (hL.const_smul (2 : ℝ)).1 hR.1 (p := 2) (by norm_num)
  rw [htwo] at hb
  have hfin : 2 * eLpNorm L 2 μ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hL.eLpNorm_ne_top
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hR.eLpNorm_ne_top⟩) hb
  rw [ENNReal.toReal_add hfin hR.eLpNorm_ne_top, ENNReal.toReal_mul] at h
  simpa [testedL2Norm] using h

/-- Removing the residual from the plain martingale test costs at most its
two L² norms, multiplied by the bound on the past test. -/
theorem abs_testedIncrementExpectation_sub_residual_linear [IsProbabilityMeasure μ]
    {L R : ℝ → Ω → ℝ} {G : Ω → ℝ} {b s t : ℝ}
    (hG : AEStronglyMeasurable G μ) (hb : ∀ᵐ ω ∂μ, |G ω| ≤ b)
    (hL : ∀ u ∈ ({s, t} : Set ℝ), MemLp (L u) 2 μ)
    (hR : ∀ u ∈ ({s, t} : Set ℝ), MemLp (R u) 2 μ) :
    |testedIncrementExpectation μ G s t L -
      testedIncrementExpectation μ G s t (fun u ω ↦ L u ω - R u ω)| ≤
      b * (testedL2Norm μ (R t) + testedL2Norm μ (R s)) := by
  have hone : testedL2Norm μ (fun _ : Ω ↦ (1 : ℝ)) = 1 := by
    rw [testedL2Norm, eLpNorm_const' _ (by norm_num) (by norm_num)]
    simp
  have h := abs_testedIncrementExpectation_sub_le_of_ae_mul
    (D := fun _ _ ↦ 1) hG hb
    (fun u hu ↦ ((hL u hu).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl)
    (fun u hu ↦ (((hL u hu).sub (hR u hu)).mono_exponent
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl)
    hR (fun _ _ ↦ memLp_const 1)
    (fun u _ ↦ ae_of_all μ fun ω ↦ show L u ω - (L u ω - R u ω) = R u ω * 1 by ring)
  simpa only [hone, mul_one] using h

/-- The common compensator cancels from the square test. At either endpoint
the error is bounded by `‖R‖₂ * (2 * ‖L‖₂ + ‖R‖₂)`. -/
theorem abs_testedIncrementExpectation_sub_residual_square
    {L R C : ℝ → Ω → ℝ} {G : Ω → ℝ} {b s t : ℝ}
    (hG : AEStronglyMeasurable G μ) (hb₀ : 0 ≤ b) (hb : ∀ᵐ ω ∂μ, |G ω| ≤ b)
    (hL : ∀ u ∈ ({s, t} : Set ℝ), MemLp (L u) 2 μ)
    (hR : ∀ u ∈ ({s, t} : Set ℝ), MemLp (R u) 2 μ)
    (hC : ∀ u ∈ ({s, t} : Set ℝ), Integrable (C u) μ) :
    |testedIncrementExpectation μ G s t (testedCompensatedProduct L L C) -
      testedIncrementExpectation μ G s t (testedCompensatedProduct (L - R) (L - R) C)| ≤
      b * (testedL2Norm μ (R t) * (2 * testedL2Norm μ (L t) + testedL2Norm μ (R t)) +
        testedL2Norm μ (R s) * (2 * testedL2Norm μ (L s) + testedL2Norm μ (R s))) := by
  have hN (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : MemLp ((L - R) u) 2 μ :=
    (hL u hu).sub (hR u hu)
  refine (abs_testedIncrementExpectation_sub_le_of_ae_mul
    (D := fun u ω ↦ 2 * L u ω - R u ω) hG hb
    (fun u hu ↦ (integrable_tested_mul (hL u hu) (hL u hu)).sub (hC u hu))
    (fun u hu ↦ (integrable_tested_mul (hN u hu) (hN u hu)).sub (hC u hu))
    hR (fun u hu ↦ ((hL u hu).const_smul (2 : ℝ)).sub (hR u hu)) ?_).trans ?_
  · intro u _
    refine ae_of_all μ fun ω ↦ ?_
    simp only [Pi.sub_apply]
    ring
  · have hs : s ∈ ({s, t} : Set ℝ) := by simp
    have ht : t ∈ ({s, t} : Set ℝ) := by simp
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (testedL2Norm_two_mul_sub_le (hL t ht) (hR t ht))
        ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left (testedL2Norm_two_mul_sub_le (hL s hs) (hR s hs))
        ENNReal.toReal_nonneg)) hb₀

/-- For the noise cross term the residual is paired only with the noise
coordinate at each of the two fixed times. -/
theorem abs_testedIncrementExpectation_sub_residual_cross
    {L R B C : ℝ → Ω → ℝ} {G : Ω → ℝ} {b s t : ℝ}
    (hG : AEStronglyMeasurable G μ) (hb : ∀ᵐ ω ∂μ, |G ω| ≤ b)
    (hL : ∀ u ∈ ({s, t} : Set ℝ), MemLp (L u) 2 μ)
    (hR : ∀ u ∈ ({s, t} : Set ℝ), MemLp (R u) 2 μ)
    (hB : ∀ u ∈ ({s, t} : Set ℝ), MemLp (B u) 2 μ)
    (hC : ∀ u ∈ ({s, t} : Set ℝ), Integrable (C u) μ) :
    |testedIncrementExpectation μ G s t (testedCompensatedProduct L B C) -
      testedIncrementExpectation μ G s t (testedCompensatedProduct (L - R) B C)| ≤
      b * (testedL2Norm μ (R t) * testedL2Norm μ (B t) +
        testedL2Norm μ (R s) * testedL2Norm μ (B s)) := by
  apply abs_testedIncrementExpectation_sub_le_of_ae_mul hG hb
    (fun u hu ↦ (integrable_tested_mul (hL u hu) (hB u hu)).sub (hC u hu))
    (fun u hu ↦ (integrable_tested_mul ((hL u hu).sub (hR u hu)) (hB u hu)).sub (hC u hu))
    hR hB
  intro u _
  refine ae_of_all μ fun ω ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- The same limiting expectation is retained after removing the residual.
The probability spaces and bounded joint past tests may vary with the
approximation index. Only the L² norms at the two test times enter. -/
theorem tendsto_testedIncrementExpectation_of_fixedTime_residual
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    {P : ∀ n, Measure (Ξ n)} {G : ∀ n, Ξ n → ℝ} {F H R D : ∀ n, ℝ → Ξ n → ℝ}
    {b K s t a : ℝ} (hb₀ : 0 ≤ b)
    (hG : ∀ n, AEStronglyMeasurable (G n) (P n))
    (hb : ∀ n, ∀ᵐ ω ∂P n, |G n ω| ≤ b)
    (hF : ∀ n, ∀ u ∈ ({s, t} : Set ℝ), Integrable (F n u) (P n))
    (hH : ∀ n, ∀ u ∈ ({s, t} : Set ℝ), Integrable (H n u) (P n))
    (hR : ∀ n, ∀ u ∈ ({s, t} : Set ℝ), MemLp (R n u) 2 (P n))
    (hD : ∀ n, ∀ u ∈ ({s, t} : Set ℝ), MemLp (D n u) 2 (P n))
    (hfactor : ∀ n, ∀ u ∈ ({s, t} : Set ℝ), ∀ᵐ ω ∂P n,
      F n u ω - H n u ω = R n u ω * D n u ω)
    (hDbdd : ∀ᶠ n in atTop, ∀ u ∈ ({s, t} : Set ℝ), testedL2Norm (P n) (D n u) ≤ K)
    (hRlim : ∀ u ∈ ({s, t} : Set ℝ),
      Tendsto (fun n ↦ eLpNorm (R n u) 2 (P n)) atTop (𝓝 0))
    (hHlim : Tendsto (fun n ↦ testedIncrementExpectation (P n) (G n) s t (H n)) atTop (𝓝 a)) :
    Tendsto (fun n ↦ testedIncrementExpectation (P n) (G n) s t (F n)) atTop (𝓝 a) := by
  have hs : s ∈ ({s, t} : Set ℝ) := by simp
  have ht : t ∈ ({s, t} : Set ℝ) := by simp
  have hlim (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
      Tendsto (fun n ↦ testedL2Norm (P n) (R n u)) atTop (𝓝 0) := by
    simpa [testedL2Norm] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hRlim u hu)
  have hmaj : Tendsto (fun n ↦ b *
      (testedL2Norm (P n) (R n t) * K + testedL2Norm (P n) (R n s) * K)) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero, mul_zero] using
      (((hlim t ht).mul tendsto_const_nhds).add ((hlim s hs).mul tendsto_const_nhds)).const_mul b
  have herr : Tendsto (fun n ↦ testedIncrementExpectation (P n) (G n) s t (F n) -
      testedIncrementExpectation (P n) (G n) s t (H n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [hDbdd] with n hn
    rw [Real.norm_eq_abs]
    exact (abs_testedIncrementExpectation_sub_le_of_ae_mul
      (hG n) (hb n) (hF n) (hH n) (hR n) (hD n) (hfactor n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hn t ht) ENNReal.toReal_nonneg)
        (mul_le_mul_of_nonneg_left (hn s hs) ENNReal.toReal_nonneg)) hb₀)
  simpa only [sub_add_cancel, zero_add] using herr.add hHlim

end SBM

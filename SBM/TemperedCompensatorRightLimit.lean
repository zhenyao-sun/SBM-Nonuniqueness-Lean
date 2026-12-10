import SBM.TemperedJointPastCompletion
import Mathlib.MeasureTheory.Function.UniformIntegrable

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace SBM

/-- Uniform moment control on one finite time interval, expressed by the
usual `Lᵖ` seminorm on the law space. -/
def TestedTimeMomentBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) (T : ℝ) (F : ℝ → X → ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ t ∈ Icc 0 T, eLpNorm (F t) p μ ≤ C

/-- Uniform ordinary absolute moments give the seminorm bounds used by
the time-continuity theorem. -/
theorem TestedTimeMomentBound.of_integral_norm_pow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : ℝ} {F : ℝ → X → ℝ} {k : ℕ} (hk : 0 < k)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ ‖F t x‖ ^ k) μ ∧
      ∫ x, ‖F t x‖ ^ k ∂μ ≤ B) : TestedTimeMomentBound μ k T F := by
  refine ⟨(B ^ (1 / (k : ℝ))).toNNReal, fun t ht ↦ ?_⟩
  have hp : 0 ≤ (1 / (k : ℝ)) := by positivity
  have he (x : X) : ‖F t x‖ₑ ^ (k : ℝ) = ENNReal.ofReal (‖F t x‖ ^ k) := by
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      Real.rpow_natCast]
  rw [eLpNorm_eq_lintegral_rpow_enorm (by exact_mod_cast hk.ne') (by simp), ENNReal.toReal_natCast]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (h t ht).1 (ae_of_all μ fun _ ↦ by positivity),
    ← ENNReal.ofReal, ← ENNReal.ofReal_rpow_of_nonneg hB hp]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h t ht).2) hp

private theorem memLp_of_testedTimeMomentBound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} {T : ℝ} {F : ℝ → X → ℝ}
    (hF : TestedTimeMomentBound μ p T F) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hm : AEStronglyMeasurable (F t) μ) : MemLp (F t) p μ := by
  obtain ⟨C, hC⟩ := hF
  exact ⟨hm, (hC t ht).trans_lt ENNReal.coe_lt_top⟩

private theorem unifIntegrable_one_of_bounded_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F : ℕ → X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) μ)
    {C : ℝ≥0} (hC : ∀ n, eLpNorm (F n) 2 μ ≤ C) : UnifIntegrable F 1 μ := by
  intro ε hε
  let d : ℝ := ε / ((C : ℝ) + 1)
  have hd : 0 < d := div_pos hε (by positivity)
  refine ⟨d ^ 2, by positivity, fun n A hA hμA ↦ ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hA]
  calc
    eLpNorm (F n) 1 (μ.restrict A) ≤
        eLpNorm (F n) 2 (μ.restrict A) * μ A ^ (1 / 2 : ℝ) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict A)
        (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (hm n).restrict
      rw [Measure.restrict_apply_univ] at h
      norm_num at h ⊢
      exact h
    _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal (d ^ 2)) ^ (1 / 2 : ℝ) :=
      mul_le_mul' ((eLpNorm_restrict_le (F n) 2 μ A).trans (hC n))
        (ENNReal.rpow_le_rpow hμA (by norm_num))
    _ = ENNReal.ofReal ((C : ℝ) * d) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg d) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hd.le, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
      have hde : d * ((C : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [hd.le])

/-- Pointwise time continuity and uniform second moments on the finite
horizon give `L¹` convergence on any convergent sequence of times in that horizon. -/
theorem tendsto_integral_norm_sub_of_testedTimeMomentBound {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : ℝ → X → ℝ} {T s : ℝ} {r : ℕ → ℝ}
    (hs : s ∈ Icc 0 T) (hr : ∀ n, r n ∈ Icc 0 T)
    (hrlim : Tendsto r atTop (𝓝 s))
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (F t) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun t ↦ F t x) (Icc 0 T))
    (hF : TestedTimeMomentBound μ 2 T F) :
    Tendsto (fun n ↦ ∫ x, ‖F (r n) x - F s x‖ ∂μ) atTop (𝓝 0) := by
  have hmem (t : ℝ) (ht : t ∈ Icc 0 T) : MemLp (F t) 1 μ :=
    (memLp_of_testedTimeMomentBound hF ht (hm t ht)).mono_exponent (by norm_num)
  obtain ⟨C, hC⟩ := hF
  have hui := unifIntegrable_one_of_bounded_two (fun n ↦ hm (r n) (hr n))
    (fun n ↦ hC (r n) (hr n))
  have hwithin : Tendsto r atTop (𝓝[Icc 0 T] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrlim, Eventually.of_forall hr⟩
  have hLp := tendsto_Lp_finite_of_tendsto_ae (μ := μ) (p := 1) le_rfl (by simp)
    (fun n ↦ hm (r n) (hr n)) (hmem s hs) hui
    (hcont.mono fun x hx ↦ (hx s hs).tendsto.comp hwithin)
  have heq (n : ℕ) :
      (∫ x, ‖F (r n) x - F s x‖ ∂μ) = (eLpNorm (F (r n) - F s) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact integral_norm_eq_lintegral_enorm ((hm (r n) (hr n)).sub (hm s hs))
  simpa only [heq, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp

/-- The scalar compensated product encompassing the archived square and cross terms. -/
def testedCompensatedProduct {X : Type*} (A B C : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  A t x * B t x - C t x

/-- Fourth moments of the two continuous observables and second moments of
the compensator bound the compensated product in `L²`. -/
theorem testedCompensatedProduct_momentBound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : ℝ} {A B C : ℝ → X → ℝ}
    (hmA : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (A t) μ)
    (hmB : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (B t) μ)
    (hmC : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (C t) μ)
    (hA : TestedTimeMomentBound μ 4 T A) (hB : TestedTimeMomentBound μ 4 T B)
    (hC : TestedTimeMomentBound μ 2 T C) :
    TestedTimeMomentBound μ 2 T (testedCompensatedProduct A B C) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inr (by norm_num)), div_eq_mul_inv]
    rw [h, ENNReal.add_halves]⟩
  refine ⟨a * b + c, fun t ht ↦ ?_⟩
  have hprod : eLpNorm (fun x ↦ A t x * B t x) 2 μ ≤ (a : ℝ≥0∞) * (b : ℝ≥0∞) :=
    (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) (hmB t ht) (hmA t ht)).trans
      (mul_le_mul' (ha t ht) (hb t ht))
  calc
    _ ≤ eLpNorm (fun x ↦ A t x * B t x) 2 μ + eLpNorm (C t) 2 μ :=
      eLpNorm_sub_le ((hmA t ht).mul (hmB t ht)) (hmC t ht) (by norm_num)
    _ ≤ _ := by exact_mod_cast add_le_add hprod (hc t ht)

/-- The time primitive of a tested path pairing is continuous on
nonnegative times for each fixed continuous path. -/
theorem continuousOn_testedPathTimeIntegral_time {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (u : TemperedPathSpace) :
    ContinuousOn (fun t ↦ testedPathTimeIntegral θ φ t u) (Ici (0 : ℝ)) := by
  have hpair := (continuous_testedPathPairing hθ hφ hφc).comp
    (show Continuous (fun r : ℝ ↦ (u, r)) from continuous_const.prodMk continuous_id)
  have hpair' : Continuous (testedPathPairing θ φ u) := hpair
  have hprimitive : Continuous (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, testedPathPairing θ φ u x) :=
    intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦ hpair'.intervalIntegrable a b) 0
  refine hprimitive.continuousOn.congr fun t ht ↦ ?_
  exact testedPathTimeIntegral_eq_intervalIntegral θ φ ht u

theorem continuousOn_testedPathDrift_time {φ φ₂ : ℝ → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ₂ : Continuous φ₂) (hφ₂c : HasCompactSupport φ₂)
    (initial : ℝ) (u : TemperedPathSpace) :
    ContinuousOn (fun t ↦ testedPathDrift φ φ₂ initial t u) (Ici (0 : ℝ)) := by
  have h := (continuous_testedPathPairing continuous_id hφ hφc).comp
    (show Continuous (fun r : ℝ ↦ (u, r)) from continuous_const.prodMk continuous_id)
  have hpair : Continuous (testedPathPairing id φ u) := h
  exact (hpair.continuousOn.sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_testedPathTimeIntegral_time continuous_id hφ₂ hφ₂c u))

/-- Deterministic value of a coordinate path in the joint space. -/
noncomputable def testedJointCoordinate (k : ℕ) (t : ℝ) (u : TemperedJointLawSpace) : ℝ :=
  u.2.2 k (⟨max t 0, mem_Ici.mpr (le_max_right _ _)⟩ : Ici (0 : ℝ))

theorem continuous_testedJointCoordinate (k : ℕ) (t : ℝ) :
    Continuous (testedJointCoordinate k t) := by
  have hk : Continuous (fun u : TemperedJointLawSpace ↦ u.2.2 k) :=
    (continuous_apply k).comp (continuous_snd.comp continuous_snd)
  have h := (continuous_eval_const
    (⟨max t 0, mem_Ici.mpr (le_max_right _ _)⟩ : Ici (0 : ℝ))).comp hk
  exact h

theorem continuous_testedJointCoordinate_time (k : ℕ) (u : TemperedJointLawSpace) :
    Continuous (fun t ↦ testedJointCoordinate k t u) := by
  have ht : Continuous (fun t : ℝ ↦
      (⟨max t 0, mem_Ici.mpr (le_max_right _ _)⟩ : Ici (0 : ℝ))) :=
    (continuous_id.max continuous_const).subtype_mk _
  exact (u.2.2 k).continuous.comp ht

/-- The archived square observable for either field. -/
noncomputable def testedJointCompensatedSquare (field : TemperedJointLawSpace → TemperedPathSpace)
    (φ φ₂ : ℝ → ℝ) (initial : ℝ) (t : ℝ) (u : TemperedJointLawSpace) : ℝ :=
  testedCompensatedProduct
    (fun r v ↦ testedPathDrift φ φ₂ initial r (field v))
    (fun r v ↦ testedPathDrift φ φ₂ initial r (field v))
    (fun r v ↦ testedPathSquareCompensator φ r (field v)) t u

/-- The archived mixed observable for either field and any coordinate. -/
noncomputable def testedJointCompensatedCross (field : TemperedJointLawSpace → TemperedPathSpace)
    (φ φ₂ e : ℝ → ℝ) (initial : ℝ) (k : ℕ) (t : ℝ) (u : TemperedJointLawSpace) : ℝ :=
  testedCompensatedProduct
    (fun r v ↦ testedPathDrift φ φ₂ initial r (field v))
    (testedJointCoordinate k)
    (fun r v ↦ testedPathCrossCompensator φ e r (field v)) t u

section JointLaw

variable [MeasurableSpace TemperedJointLawSpace] [OpensMeasurableSpace TemperedJointLawSpace]
variable {μ : Measure TemperedJointLawSpace}
variable {field : TemperedJointLawSpace → TemperedPathSpace} {φ φ₂ : ℝ → ℝ}

/-- Continuity and uniform second-moment control of the archived square. -/
theorem testedJointCompensatedSquare_control
    (hf : Continuous field) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ₂ : Continuous φ₂) (hφ₂c : HasCompactSupport φ₂)
    (initial T : ℝ)
    (hL : TestedTimeMomentBound μ 4 T (fun t u ↦ testedPathDrift φ φ₂ initial t (field u)))
    (hQ : TestedTimeMomentBound μ 2 T (fun t u ↦ testedPathSquareCompensator φ t (field u))) :
    (∀ t, Continuous (testedJointCompensatedSquare field φ φ₂ initial t)) ∧
    (∀ u, ContinuousOn (fun t ↦ testedJointCompensatedSquare field φ φ₂ initial t u)
      (Ici (0 : ℝ))) ∧
    TestedTimeMomentBound μ 2 T (testedJointCompensatedSquare field φ φ₂ initial) := by
  have hLx (t : ℝ) : Continuous (fun u ↦ testedPathDrift φ φ₂ initial t (field u)) :=
    (continuous_testedPathDrift hφ hφc hφ₂ hφ₂c initial t).comp hf
  have hQx (t : ℝ) : Continuous (fun u ↦ testedPathSquareCompensator φ t (field u)) :=
    (continuous_testedPathSquareCompensator hφ hφc t).comp hf
  refine ⟨fun t ↦ ((hLx t).mul (hLx t)).sub (hQx t), fun u ↦ ?_, ?_⟩
  · have hLt := continuousOn_testedPathDrift_time hφ hφc hφ₂ hφ₂c initial (field u)
    have hQt := continuousOn_testedPathTimeIntegral_time continuous_id (hφ.pow 2)
      (by simpa [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ))) (field u)
    exact (hLt.mul hLt).sub hQt
  · exact testedCompensatedProduct_momentBound
      (fun t _ ↦ (hLx t).aestronglyMeasurable) (fun t _ ↦ (hLx t).aestronglyMeasurable)
      (fun t _ ↦ (hQx t).aestronglyMeasurable) hL hL hQ

/-- Continuity and uniform second-moment control of the archived cross term. -/
theorem testedJointCompensatedCross_control {e : ℝ → ℝ}
    (hf : Continuous field) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ₂ : Continuous φ₂) (hφ₂c : HasCompactSupport φ₂) (he : Continuous e)
    (initial T : ℝ) (k : ℕ)
    (hL : TestedTimeMomentBound μ 4 T (fun t u ↦ testedPathDrift φ φ₂ initial t (field u)))
    (hB : TestedTimeMomentBound μ 4 T (testedJointCoordinate k))
    (hQ : TestedTimeMomentBound μ 2 T (fun t u ↦ testedPathCrossCompensator φ e t (field u))) :
    (∀ t, Continuous (testedJointCompensatedCross field φ φ₂ e initial k t)) ∧
    (∀ u, ContinuousOn (fun t ↦ testedJointCompensatedCross field φ φ₂ e initial k t u)
      (Ici (0 : ℝ))) ∧
    TestedTimeMomentBound μ 2 T (testedJointCompensatedCross field φ φ₂ e initial k) := by
  have hLx (t : ℝ) : Continuous (fun u ↦ testedPathDrift φ φ₂ initial t (field u)) :=
    (continuous_testedPathDrift hφ hφc hφ₂ hφ₂c initial t).comp hf
  have hQx (t : ℝ) : Continuous (fun u ↦ testedPathCrossCompensator φ e t (field u)) :=
    (continuous_testedPathCrossCompensator hφ hφc he t).comp hf
  refine ⟨fun t ↦ ((hLx t).mul (continuous_testedJointCoordinate k t)).sub (hQx t),
    fun u ↦ ?_, ?_⟩
  · have hLt := continuousOn_testedPathDrift_time hφ hφc hφ₂ hφ₂c initial (field u)
    have hQt := continuousOn_testedPathTimeIntegral_time Real.continuous_sqrt (hφ.mul he)
      (hφc.mul_right : HasCompactSupport (φ * e)) (field u)
    exact (hLt.mul (continuous_testedJointCoordinate_time k u).continuousOn).sub hQt
  · exact testedCompensatedProduct_momentBound
      (fun t _ ↦ (hLx t).aestronglyMeasurable)
      (fun t _ ↦ (continuous_testedJointCoordinate k t).aestronglyMeasurable)
      (fun t _ ↦ (hQx t).aestronglyMeasurable) hL hB hQ

variable [IsFiniteMeasure μ]

/-- The tested compensated square converges in `L¹` as the start time
converges within a finite horizon. -/
theorem testedJointCompensatedSquare_tendsto_L1
    (hf : Continuous field) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ₂ : Continuous φ₂) (hφ₂c : HasCompactSupport φ₂)
    (initial : ℝ) {T s : ℝ} {r : ℕ → ℝ}
    (hs : s ∈ Icc 0 T) (hr : ∀ n, r n ∈ Icc 0 T) (hrlim : Tendsto r atTop (𝓝 s))
    (hL : TestedTimeMomentBound μ 4 T (fun t u ↦ testedPathDrift φ φ₂ initial t (field u)))
    (hQ : TestedTimeMomentBound μ 2 T (fun t u ↦ testedPathSquareCompensator φ t (field u))) :
    Tendsto (fun n ↦ ∫ u, ‖testedJointCompensatedSquare field φ φ₂ initial (r n) u -
      testedJointCompensatedSquare field φ φ₂ initial s u‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨hx, ht, hm⟩ := testedJointCompensatedSquare_control hf hφ hφc hφ₂ hφ₂c initial T hL hQ
  exact tendsto_integral_norm_sub_of_testedTimeMomentBound hs hr hrlim
    (fun t _ ↦ (hx t).aestronglyMeasurable)
    (ae_of_all μ fun u ↦ (ht u).mono fun _ hv ↦ hv.1) hm

/-- The tested compensated cross term converges in `L¹` as the start time
converges within a finite horizon. -/
theorem testedJointCompensatedCross_tendsto_L1 {e : ℝ → ℝ}
    (hf : Continuous field) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ₂ : Continuous φ₂) (hφ₂c : HasCompactSupport φ₂) (he : Continuous e)
    (initial : ℝ) (k : ℕ) {T s : ℝ} {r : ℕ → ℝ}
    (hs : s ∈ Icc 0 T) (hr : ∀ n, r n ∈ Icc 0 T) (hrlim : Tendsto r atTop (𝓝 s))
    (hL : TestedTimeMomentBound μ 4 T (fun t u ↦ testedPathDrift φ φ₂ initial t (field u)))
    (hB : TestedTimeMomentBound μ 4 T (testedJointCoordinate k))
    (hQ : TestedTimeMomentBound μ 2 T (fun t u ↦ testedPathCrossCompensator φ e t (field u))) :
    Tendsto (fun n ↦ ∫ u, ‖testedJointCompensatedCross field φ φ₂ e initial k (r n) u -
      testedJointCompensatedCross field φ φ₂ e initial k s u‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨hx, ht, hm⟩ :=
    testedJointCompensatedCross_control hf hφ hφc hφ₂ hφ₂c he initial T k hL hB hQ
  exact tendsto_integral_norm_sub_of_testedTimeMomentBound hs hr hrlim
    (fun t _ ↦ (hx t).aestronglyMeasurable)
    (ae_of_all μ fun u ↦ (ht u).mono fun _ hv ↦ hv.1) hm

/-- Finite cylinder identities for the increment of a time-continuous
observable with a uniform second moment extend to the right-continuous
past. This applies to the compensated square and cross observables. -/
theorem integral_increment_eq_zero_of_rightPast_of_testedTimeMomentBound
    {F : ℝ → TemperedJointLawSpace → ℝ} {T s t : ℝ} {r : ℕ → ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hr : ∀ n, r n ∈ Icc 0 T)
    (hrs : ∀ n, s < r n) (hrlim : Tendsto r atTop (𝓝 s))
    (hm : ∀ a ∈ Icc 0 T, AEStronglyMeasurable (F a) μ)
    (hcont : ∀ᵐ u ∂μ, ContinuousOn (fun a ↦ F a u) (Icc 0 T))
    (hF : TestedTimeMomentBound μ 2 T F)
    (h : ∀ (n : ℕ) (J : Finset (JointPastIndex (r n))) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ u, G (J.restrict (jointPastObservations (r n) u)) * (F t u - F (r n) u) ∂μ = 0)
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointRightPast μ s] g)
    {K : ℝ} (hK : ∀ᵐ u ∂μ, ‖g u‖ ≤ K) :
    ∫ u, g u * (F t u - F s u) ∂μ = 0 := by
  have hI (a : ℝ) (ha : a ∈ Icc 0 T) : Integrable (F a) μ :=
    ((memLp_of_testedTimeMomentBound hF ha (hm a ha)).mono_exponent
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).integrable (by norm_num)
  have hconv := tendsto_integral_norm_sub_of_testedTimeMomentBound hs hr hrlim hm hcont hF
  refine integral_mul_eq_zero_of_jointRightPast_cylinders hrs ((hI t ht).sub (hI s hs))
    (fun n ↦ (hI t ht).sub (hI (r n) (hr n))) ?_ h hg hK
  apply hconv.congr
  intro n
  apply integral_congr_ae
  filter_upwards with u
  change ‖F (r n) u - F s u‖ = ‖F t u - F (r n) u - (F t u - F s u)‖
  rw [show F t u - F (r n) u - (F t u - F s u) = F s u - F (r n) u by ring,
    norm_sub_rev]

/-- In the archived case, cylinder identities are available at every
intermediate start time. The ordinary deterministic sequence approaching
the start from above then gives the completed, right-continuous test. -/
theorem integral_increment_eq_zero_of_rightPast_of_intermediate_cylinders
    {F : ℝ → TemperedJointLawSpace → ℝ} {T s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s < t)
    (hm : ∀ a ∈ Icc 0 T, AEStronglyMeasurable (F a) μ)
    (hcont : ∀ᵐ u ∂μ, ContinuousOn (fun a ↦ F a u) (Icc 0 T))
    (hF : TestedTimeMomentBound μ 2 T F)
    (h : ∀ r ∈ Ioo s t, ∀ (J : Finset (JointPastIndex r)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ u, G (J.restrict (jointPastObservations r u)) * (F t u - F r u) ∂μ = 0)
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointRightPast μ s] g)
    {K : ℝ} (hK : ∀ᵐ u ∂μ, ‖g u‖ ≤ K) :
    ∫ u, g u * (F t u - F s u) ∂μ = 0 := by
  let r (n : ℕ) : ℝ := s + (t - s) / ((n : ℝ) + 2)
  have hr (n : ℕ) : r n ∈ Ioo s t := by
    have hd : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz : 0 < t - s := sub_pos.mpr hst
    have hsmall : (t - s) / ((n : ℝ) + 2) < t - s := div_lt_self hz hd
    exact ⟨lt_add_of_pos_right _ (div_pos hz (by linarith)), by dsimp [r]; linarith⟩
  have hlim : Tendsto r atTop (𝓝 s) := by
    have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ ?_
      change 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
      rw [Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    simpa [r, div_eq_mul_inv] using (hbase.const_mul (t - s)).const_add s
  exact integral_increment_eq_zero_of_rightPast_of_testedTimeMomentBound hs ht
    (fun n ↦ ⟨hs.1.trans (hr n).1.le, (hr n).2.le.trans ht.2⟩)
    (fun n ↦ (hr n).1) hlim hm hcont hF (fun n ↦ h (r n) (hr n)) hg hK

end JointLaw

end SBM

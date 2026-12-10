import SBM.ReplayTestedNoiseCross
import SBM.ReplayTestedLimit
import SBM.TestedSourceResidual
import SBM.TemperedRationalRateLimit

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SBM

variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

attribute [local irreducible] testedPathDrift

set_option maxHeartbeats 1000000 in
/-- The actual cross martingale's cylinder increments survive vanishing
sources and the regularization of the square-root coefficient. -/
theorem replay_testedNoiseCross_convergence
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] {Q : ∀ n, Measure (Ξ n)}
    [∀ n, IsProbabilityMeasure (Q n)] {F : ∀ n, StochasticBasis (Ξ n) (Q n)}
    (W : ∀ n, WhiteNoise (F n)) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (hη₀ : Tendsto η atTop (𝓝 0))
    (U : ∀ n, RegularizedReplayState (W n) (η n) (BoundedPredictableField.tentHeat (F n)))
    (A : ∀ n, Ξ n → TemperedPathSpace) (hA : ∀ n, Measurable (A n))
    (B : ∀ n, Ξ n → BrownianCoordinatePathSpace) (hB : ∀ n, (W n).HasRationalSpatialNoisePaths (B n))
    (k : ℕ)
    (hVersion : ∀ n t, 0 < t → ∀ x, (fun ω => (A n ω).testedValue t x) =ᵐ[Q n] fun ω => (U n).field ω t x)
    (hSupp : ∀ n, ∃ T R : ℝ, ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R → (U n).control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ)
    (hφ₂ : Integrable (fun x => φ x ^ 2)) (hΔ : Integrable (deriv (deriv φ)))
    {K D E : ℝ} (hK : ∀ x, |φ x| ≤ K) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (g : ∀ n, Ξ n → ℝ) (hg : ∀ n, Measurable[(F n).filtration s] (g n))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hgb : ∀ n ω, ‖g n ω‖ ≤ K₀) :
    let L (n : ℕ) (u : ℝ) (ω : Ξ n) :=
      testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) u (A n ω)
    let S (n : ℕ) (u : ℝ) (ω : Ξ n) := ∫ r in 0..u, ∫ x, φ x *
      regularizedDriftSource (η n) (U n).control (U n).field ω r x
    let Y (n : ℕ) (u : ℝ) (ω : Ξ n) := B n ω k ⟨max u 0, mem_Ici.mpr (le_max_right _ _)⟩
    (∀ n u, u ∈ ({s, t} : Set ℝ) → MemLp (S n u) 2 (Q n)) →
    (∀ u ∈ ({s, t} : Set ℝ), Tendsto (fun n => eLpNorm (S n u) 2 (Q n)) atTop (𝓝 0)) →
    (∀ n u, u ∈ ({s, t} : Set ℝ) → MemLp (Y n u) 2 (Q n)) →
    (∃ C, ∀ n u, u ∈ ({s, t} : Set ℝ) → testedL2Norm (Q n) (Y n u) ≤ C) →
    Tendsto (fun n => testedIncrementExpectation (Q n) (g n) s t
      (testedCompensatedProduct (L n) (Y n)
        (fun u ω => testedPathTimeIntegral Real.sqrt (rationalSpatialTest k φ) u (A n ω)))) atTop (𝓝 0) := by
  intro L S Y hS hS₀ hY hBdd
  let C (n : ℕ) (u : ℝ) (ω : Ξ n) := testedPathTimeIntegral Real.sqrt (rationalSpatialTest k φ) u (A n ω)
  let Dη (n : ℕ) (u : ℝ) (ω : Ξ n) :=
    testedPathTimeIntegral (regularizedCoeff (η n)) (rationalSpatialTest k φ) u (A n ω)
  let X (n : ℕ) := testedCompensatedProduct (L n - S n) (Y n) (Dη n)
  let Z (n : ℕ) := testedCompensatedProduct (L n) (Y n) (Dη n)
  let Z' (n : ℕ) := testedCompensatedProduct (L n) (Y n) (C n)
  have ht : 0 < t := hs.trans_le hst
  have hSlab (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : 0 < u ∧ u < t + 1 := by
    rcases (show u = s ∨ u = t from by simpa using hu) with rfl | rfl
    · exact ⟨hs, hst.trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
    · exact ⟨ht, lt_add_of_pos_right _ zero_lt_one⟩
  have hX (n : ℕ) : ∃ M : ℝ → Ξ n → ℝ,
      Martingale (fun t : ℝ≥0 => M t) (F n).nonnegativeFiltration (Q n) ∧
      (∀ u, Integrable (M u) (Q n)) ∧ ∀ u ∈ ({s, t} : Set ℝ), X n u =ᵐ[Q n] M u := by
    obtain ⟨T, R, hSupport⟩ := hSupp n
    obtain ⟨M, hM, hI, hEq⟩ := (U n).exists_temperedTestedNoiseCross (hη n) (A n) (hA n)
      (hVersion n) (B n) (hB n) k (show 0 < t + 1 by positivity) hSupport hφ hφ₁ hφ₂ hΔ hK hD hE
    refine ⟨M, hM, hI, fun u hu => ?_⟩
    have hU := hSlab u hu
    have hχ :
        (fun x => φ x * (rationalSpatialRectangle k 0 (t + 1) le_rfl (by positivity)).spatial.indicator
          (fun _ => (1 : ℝ)) x) = rationalSpatialTest k φ := by
      funext x
      simp only [rationalSpatialRectangle, rationalSpatialTest, indicator]
      split_ifs <;> simp
    have hYeq (ω : Ξ n) : Y n u ω = B n ω k ⟨u, hU.1.le⟩ := by
      unfold Y
      congr 1
      exact Subtype.ext (max_eq_left hU.1.le)
    filter_upwards [hEq u (show u ∈ Ioo 0 (t + 1) from hU)] with ω hω
    change (L n u ω - S n u ω) * Y n u ω - Dη n u ω = M u ω
    rw [hYeq]
    simpa only [L, S, Dη, hχ] using hω
  choose M hM hMI hEq using hX
  have hXInt (n : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : Integrable (X n u) (Q n) :=
    (hMI n u).congr (hEq n u hu).symm
  have hZInt (n : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : Integrable (Z n u) (Q n) := by
    have he : Z n u = fun ω => X n u ω + S n u ω * Y n u ω := by
      funext ω
      simp only [Z, X, testedCompensatedProduct, Pi.sub_apply]
      ring
    rw [he]
    exact (hXInt n u hu).add ((hS n u hu).integrable_mul (hY n u hu))
  have hgM (n : ℕ) : AEStronglyMeasurable (g n) (Q n) :=
    ((hg n).mono ((F n).filtration.le s) le_rfl).aestronglyMeasurable
  have hgB (n : ℕ) : ∀ᵐ ω ∂Q n, |g n ω| ≤ K₀ := ae_of_all _ fun ω => by
    simpa only [Real.norm_eq_abs] using hgb n ω
  have hZ₀ : Tendsto (fun n => testedIncrementExpectation (Q n) (g n) s t (Z n)) atTop (𝓝 0) := by
    obtain ⟨C₀, hC₀⟩ := hBdd
    refine tendsto_testedIncrementExpectation_of_fixedTime_residual hK₀ hgM hgB
      hZInt hXInt hS hY ?_ (Eventually.of_forall hC₀) hS₀ ?_
    · exact fun n u _ => ae_of_all _ fun ω => by
        simp only [X, Z, testedCompensatedProduct, Pi.sub_apply]
        ring
    · have hExact (n : ℕ) : testedIncrementExpectation (Q n) (g n) s t (X n) = 0 := by
        have he := integral_mul_martingale_increment (hM n)
          (show (⟨s, hs.le⟩ : ℝ≥0) ≤ ⟨t, ht.le⟩ from hst) (hg n) (hgb n)
        unfold testedIncrementExpectation
        rw [← he]
        apply integral_congr_ae
        filter_upwards [hEq n t (by simp), hEq n s (by simp)] with ω h₁ h₂
        exact congrArg (fun a : ℝ => g n ω * a) (congrArg₂ (· - ·) h₁ h₂)
      simp only [hExact]
      exact tendsto_const_nhds
  let err (n : ℕ) (u : ℝ) := u *
    (max (((rationalSpatialEndpoints k).2 : ℝ) - (rationalSpatialEndpoints k).1) 0 * (K * Real.sqrt (η n)))
  let R (n : ℕ) (u : ℝ) (ω : Ξ n) := Dη n u ω - C n u ω
  have hRbd (n : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) (ω : Ξ n) : |R n u ω| ≤ err n u := by
    change |Dη n u ω - C n u ω| ≤ err n u
    rw [abs_sub_comm]
    exact testedPathRationalRate_regularization_error hφ.continuous hK k (hSlab u hu).1.le (hη n) (A n ω)
  have hRm (n : ℕ) (u : ℝ) : Measurable (R n u) := by
    have hσ : Continuous (regularizedCoeff (η n)) :=
      (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub continuous_const
    exact ((continuous_testedPathTimeIntegral_rationalTest hσ hφ.continuous k u).sub
      (continuous_testedPathTimeIntegral_rationalTest Real.continuous_sqrt hφ.continuous k u)).measurable.comp (hA n)
  have hR (n : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : MemLp (R n u) 2 (Q n) :=
    MemLp.of_bound (hRm n u).aestronglyMeasurable (err n u)
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hRbd n u hu ω)
  have hR₀ (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
      Tendsto (fun n => eLpNorm (R n u) 2 (Q n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hη₀).const_mul K
    have he : Tendsto (fun n => err n u) atTop (𝓝 0) := by
      simpa only [err, Function.comp_apply, Real.sqrt_zero, mul_zero] using (h.const_mul _).const_mul u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_apply, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp he)
      (fun _ => zero_le _) ?_
    intro n
    have hb : ∀ᵐ ω ∂Q n, ‖R n u ω‖ ≤ err n u := ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using hRbd n u hu ω
    simpa only [Function.comp_apply, measure_univ, ENNReal.one_rpow, one_mul] using
      (eLpNorm_le_of_ae_bound (p := 2) hb)
  apply tendsto_testedIncrementExpectation_of_fixedTime_residual hK₀ hgM hgB
    (H := Z) (D := fun _ _ _ => 1) (K := 1) ?_ hZInt hR (fun _ _ _ => memLp_const _) ?_ ?_ hR₀ hZ₀
  · intro n u hu
    have he : Z' n u = fun ω => Z n u ω + R n u ω := by
      funext ω
      simp only [Z', Z, R, testedCompensatedProduct]
      ring
    change Integrable (Z' n u) (Q n)
    rw [he]
    exact (hZInt n u hu).add ((hR n u hu).integrable (by norm_num))
  · exact fun n u _ => ae_of_all _ fun ω => by
      simp only [Z, R, testedCompensatedProduct]
      ring
  · exact Eventually.of_forall fun n u _ => by
      rw [testedL2Norm, eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num), measure_univ]
      simp

end SBM

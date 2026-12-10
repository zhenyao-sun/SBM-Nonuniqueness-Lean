import SBM.TemperedTestTransfer
import SBM.TemperedPositiveCompensators
import SBM.TestedSourceResidual
import SBM.ReplayTestedLimit
import SBM.TestedSquareResidualLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}
variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

attribute [local irreducible] TemperedPathSpace.testedValue

/-- The exact square compensator of a tested regularized replay can be
read from its tempered path on every fixed positive time slab. -/
theorem RegularizedReplayState.testedSquareEnergy_of_version
    {W : WhiteNoise F} {η : ℝ} {U : RegularizedReplayState W η (BoundedPredictableField.tentHeat F)}
    (A : Ω → TemperedPathSpace) (hA : Measurable A)
    (hVersion : ∀ t > 0, ∀ x, (fun ω => (A ω).testedValue t x) =ᵐ[P] fun ω => U.field ω t x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {H : ℝ} (N : PredictableL2 F)
    (hN : ∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < H then
      φ z.2.2 * regularizedCoeff η (U.field z.1 z.2.1 z.2.2) else 0)
    {t : ℝ} (ht : 0 ≤ t) (htH : t < H) :
    N.crossEnergy N t =ᵐ[P] fun ω =>
      testedPathTimeIntegral (fun z => regularizedCoeff η z ^ 2) (fun x => φ x ^ 2) t (A ω) := by
  have hσ : Continuous (regularizedCoeff η) :=
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub continuous_const
  have hU := U.field_predictable.mono F.predictable_le le_rfl
  have hTime := testedPathTimeIntegral_ae_eq_of_version A hA U.field hU ht hVersion
    (hσ.pow 2).measurable (hφ.pow 2).measurable
  have hEnergy := PredictableL2.crossEnergy_tested_of_before hN hN ht htH htH
  filter_upwards [hTime, hEnergy] with ω hTest hSq
  simp only [pow_two, mul_assoc, mul_left_comm, mul_comm] at hTest hSq ⊢
  exact hSq.trans hTest.symm

/-- At positive deterministic times, the regularized square test
differs from the compensating martingale only by the tested source. -/
theorem RegularizedReplayState.exists_temperedTestedSquare
    {W : WhiteNoise F} {η : ℝ} (hη : 0 ≤ η)
    (U : RegularizedReplayState W η (BoundedPredictableField.tentHeat F))
    (A : Ω → TemperedPathSpace) (hA : Measurable A)
    (hVersion : ∀ t > 0, ∀ x, (fun ω => (A ω).testedValue t x) =ᵐ[P] fun ω => U.field ω t x)
    {T R H : ℝ} (hH : 0 < H)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R → U.control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2)) (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) :
    let L (u : ℝ) (ω : Ω) := testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) u (A ω)
    let S (u : ℝ) (ω : Ω) := ∫ r in 0..u, ∫ x, φ x * regularizedDriftSource η U.control U.field ω r x
    let C (u : ℝ) (ω : Ω) := testedPathTimeIntegral (fun z => regularizedCoeff η z ^ 2)
      (fun x => φ x ^ 2) u (A ω)
    ∃ M : ℝ → Ω → ℝ,
      Martingale (fun t : ℝ≥0 => M t) F.nonnegativeFiltration P ∧
      (∀ t, Integrable (M t) P) ∧
      ∀ t ∈ Ioo 0 H,
        (fun ω => (L t ω - S t ω) ^ 2 - C t ω) =ᵐ[P] M t := by
  intro L S C
  obtain ⟨N, hN, _, hEq⟩ :=
    U.exists_temperedTestedMartingale hη A hA hVersion hSupp hφ hφ₁ hφ₂ hΔ hB hD hE hH
  refine ⟨W.crossCompensated N N, W.crossCompensated_martingale N N,
    W.integrable_crossCompensated N N, ?_⟩
  intro t ht
  have hC := U.testedSquareEnergy_of_version A hA hVersion hφ.continuous N hN ht.1.le ht.2
  filter_upwards [hEq t ⟨ht.1, ht.2.le⟩, hC] with ω hL hC
  change (L t ω - S t ω) ^ 2 - C t ω =
    W.walshProcess N t ω * W.walshProcess N t ω - N.crossEnergy N t ω
  change L t ω = W.walshProcess N t ω + S t ω at hL
  change N.crossEnergy N t ω = C t ω at hC
  rw [hL, hC]
  ring

/-- The square martingale cylinder expectations tend to zero whenever
the source residual and the regularization error satisfy their fixed
endpoint estimates. -/
theorem replay_testedSquare_cylinder_increment_tendsto_zero
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] {Q : ∀ n, Measure (Ξ n)}
    [∀ n, IsProbabilityMeasure (Q n)] {G : ∀ n, StochasticBasis (Ξ n) (Q n)}
    (W : ∀ n, WhiteNoise (G n)) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (U : ∀ n, RegularizedReplayState (W n) (η n) (BoundedPredictableField.tentHeat (G n)))
    (A : ∀ n, Ξ n → TemperedPathSpace) (hA : ∀ n, Measurable (A n))
    (hVersion : ∀ n t, 0 < t → ∀ x, (fun ω => (A n ω).testedValue t x) =ᵐ[Q n] fun ω => (U n).field ω t x)
    (hSupp : ∀ n, ∃ T R : ℝ, ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R → (U n).control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ)
    (hφ₂ : Integrable (fun x => φ x ^ 2)) (hΔ : Integrable (deriv (deriv φ)))
    {K D E : ℝ} (hK : ∀ x, |φ x| ≤ K) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (g : ∀ n, Ξ n → ℝ) (hg : ∀ n, Measurable[(G n).filtration s] (g n))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hgb : ∀ n ω, ‖g n ω‖ ≤ K₀) :
    let L (n : ℕ) (u : ℝ) (ω : Ξ n) :=
      testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) u (A n ω)
    let S (n : ℕ) (u : ℝ) (ω : Ξ n) := ∫ r in 0..u, ∫ x, φ x *
      regularizedDriftSource (η n) (U n).control (U n).field ω r x
    let C (n : ℕ) (u : ℝ) (ω : Ξ n) := testedPathPositiveSquareCompensator φ u (A n ω)
    let Cη (n : ℕ) (u : ℝ) (ω : Ξ n) :=
      testedPathTimeIntegral (fun z => regularizedCoeff (η n) z ^ 2) (fun x => φ x ^ 2) u (A n ω)
    (∀ n u, u ∈ ({s, t} : Set ℝ) → MemLp (L n u) 2 (Q n)) →
    (∀ n u, u ∈ ({s, t} : Set ℝ) → MemLp (S n u) 2 (Q n)) →
    (∀ n u, u ∈ ({s, t} : Set ℝ) → Integrable (C n u) (Q n)) →
    (∀ n u, u ∈ ({s, t} : Set ℝ) → Integrable (Cη n u) (Q n)) →
    (∃ K, ∀ n u, u ∈ ({s, t} : Set ℝ) → testedL2Norm (Q n) (L n u) ≤ K) →
    (∀ u ∈ ({s, t} : Set ℝ), Tendsto (fun n => testedL2Norm (Q n) (S n u)) atTop (𝓝 0)) →
    (∀ u ∈ ({s, t} : Set ℝ), Tendsto (fun n => ∫ ω, |C n u ω - Cη n u ω| ∂Q n) atTop (𝓝 0)) →
    Tendsto (fun n => testedIncrementExpectation (Q n) (g n) s t
      (testedCompensatedProduct (L n) (L n) (C n))) atTop (𝓝 0) := by
  intro L S C Cη hL hS hC hCη hBound hS0 hError
  obtain ⟨K₁, hK₁⟩ := hBound
  refine tendsto_testedSquareIncrement_of_residual hK₀
    (fun n => ((hg n).mono ((G n).filtration.le s) le_rfl).aestronglyMeasurable)
    (fun n => ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hgb n ω)
    hL hS hC hCη hK₁ hS0 hError ?_
  intro n
  obtain ⟨T, R, hSupport⟩ := hSupp n
  have ht : 0 < t := hs.trans_le hst
  have hH : 0 < t + 1 := by positivity
  obtain ⟨M, hM, _, hEq⟩ := (U n).exists_temperedTestedSquare (hη n) (A n) (hA n) (hVersion n)
    hH hSupport hφ hφ₁ hφ₂ hΔ hK hD hE
  have htH : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have hsH : s < t + 1 := hst.trans_lt htH
  have hExact := integral_mul_martingale_increment hM (show (⟨s, hs.le⟩ : ℝ≥0) ≤ ⟨t, ht.le⟩ from hst)
    (hg n) (hgb n)
  change (∫ ω, g n ω * (M t ω - M s ω) ∂Q n) = 0 at hExact
  unfold testedIncrementExpectation
  rw [← hExact]
  apply integral_congr_ae
  filter_upwards [hEq t ⟨ht, htH⟩, hEq s ⟨hs, hsH⟩] with ω he₁ he₂
  simp only [testedCompensatedProduct, Pi.sub_apply]
  rw [← sq, ← sq]
  exact congrArg (fun a : ℝ => g n ω * a) (congrArg₂ (· - ·) he₁ he₂)

end SBM

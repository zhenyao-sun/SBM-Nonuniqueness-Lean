import SBM.TemperedTestTransfer
import SBM.AdaptedJointPathObservations
import SBM.TestedSourceResidual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace SBM

theorem integral_mul_martingale_increment {Ω ι : Type} [m : MeasurableSpace Ω] [Preorder ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ι m}
    {M : ι → Ω → ℝ} (hM : Martingale M F P) {s t : ι} (hst : s ≤ t)
    {g : Ω → ℝ} (hg : Measurable[F s] g) {K : ℝ} (hK : ∀ ω, ‖g ω‖ ≤ K) :
    ∫ ω, g ω * (M t ω - M s ω) ∂P = 0 := by
  have hm := F.le s
  have hD : Integrable (M t - M s) P := (hM.integrable t).sub (hM.integrable s)
  have hI : Integrable (g * (M t - M s)) P :=
    hD.bdd_mul (hg.mono hm le_rfl).aestronglyMeasurable ⟨K, hK⟩
  have hC : P[M t - M s | F s] =ᵐ[P] 0 := by
    refine (condExp_sub (hM.integrable t) (hM.integrable s) (F s)).trans ?_
    filter_upwards [hM.condExp_ae_eq hst] with ω hω
    rw [Pi.sub_apply, hω, condExp_of_stronglyMeasurable hm (hM.1 s) (hM.integrable s)]
    exact sub_self _
  calc
    _ = ∫ ω, (P[g * (M t - M s) | F s]) ω ∂P :=
      (integral_condExp hm).symm
    _ = ∫ _ : Ω, (0 : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg.stronglyMeasurable hI hD, hC] with ω h₁ h₂
      simp only [h₁, Pi.mul_apply, h₂, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero _ _

variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

/-- The tested linear drift of either actual replay has asymptotically
zero conditional increments against joint past cylinders, whenever
the true source primitive vanishes in L². -/
theorem replay_testedDrift_cylinder_increment_tendsto_zero
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {F : ∀ n, StochasticBasis (Ω n) (P n)}
    (W : ∀ n, WhiteNoise (F n)) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (U : ∀ n, RegularizedReplayState (W n) (η n) (BoundedPredictableField.tentHeat (F n)))
    (A L R : ∀ n, Ω n → TemperedPathSpace) (hA : ∀ n, Measurable (A n))
    (B : ∀ n, Ω n → BrownianCoordinatePathSpace) (hB : ∀ n, (W n).HasRationalSpatialNoisePaths (B n))
    (hL : ∀ n t, 0 ≤ t → ∀ x, Measurable[(F n).filtration t] (fun ω => (L n ω).testedValue t x))
    (hR : ∀ n t, 0 ≤ t → ∀ x, Measurable[(F n).filtration t] (fun ω => (R n ω).testedValue t x))
    (hVersion : ∀ n t, 0 < t → ∀ x, (fun ω => (A n ω).testedValue t x) =ᵐ[P n] fun ω => (U n).field ω t x)
    (hSupp : ∀ n, ∃ T R : ℝ, ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R → (U n).control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2)) (hΔ : Integrable (deriv (deriv φ)))
    {K D E : ℝ} (hK : ∀ x, |φ x| ≤ K) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ)
    (hSource : ∀ n u, u ∈ ({s, t} : Set ℝ) →
      MemLp (fun ω => ∫ r in 0..u, ∫ x, φ x * regularizedDriftSource (η n) (U n).control (U n).field ω r x) 2 (P n))
    (hSourceLim : ∀ u ∈ ({s, t} : Set ℝ),
      Tendsto (fun n => eLpNorm (fun ω => ∫ r in 0..u, ∫ x, φ x *
        regularizedDriftSource (η n) (U n).control (U n).field ω r x) 2 (P n)) atTop (𝓝 0)) :
    let M (n : ℕ) (u : ℝ) (ω : Ω n) :=
      testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) u (A n ω)
    let C (n : ℕ) (ω : Ω n) := G (J.restrict (jointPastObservations s (L n ω, R n ω, B n ω)))
    Tendsto (fun n => testedIncrementExpectation (P n) (C n) s t (M n)) atTop (𝓝 0) := by
  intro M C
  let S (n : ℕ) (a : ℝ) (ω : Ω n) := ∫ r in 0..a, ∫ x, φ x *
    regularizedDriftSource (η n) (U n).control (U n).field ω r x
  have ht : 0 < t := hs.trans_le hst
  have hWish (n : ℕ) : ∃ N : PredictableL2 (F n),
      Martingale ((W n).walshProcess N) (F n).filtration (P n) ∧
      ∀ a ∈ ({s, t} : Set ℝ), M n a =ᵐ[P n] fun ω => (W n).walshProcess N a ω + S n a ω := by
    obtain ⟨T, R₀, hSupport⟩ := hSupp n
    obtain ⟨N, _, hMart, hEq⟩ := (U n).exists_temperedTestedMartingale (hη n) (A n) (hA n)
      (hVersion n) hSupport hφ hφ₁ hφ₂ hΔ hK hD hE ht
    refine ⟨N, hMart, fun a ha => hEq a ?_⟩
    rcases (show a = s ∨ a = t from by simpa only [mem_insert_iff, mem_singleton_iff] using ha) with rfl | rfl
    · exact ⟨hs, hst⟩
    · exact ⟨ht, le_rfl⟩
  choose N hMart hEq using hWish
  have hC (n : ℕ) : Measurable[(F n).filtration s] (C n) :=
    measurable_jointCylinder_of_adapted (L n) (R n) (B n) (hL n) (hR n) (hB n).2.1 s J G
  have hCb (n : ℕ) (ω : Ω n) : ‖C n ω‖ ≤ ‖G‖ := G.norm_coe_le_norm _
  have hAm (n : ℕ) : AEStronglyMeasurable (C n) (P n) :=
    ((hC n).mono ((F n).filtration.le s) le_rfl).aestronglyMeasurable
  have hMI (n : ℕ) (a : ℝ) (ha : a ∈ ({s, t} : Set ℝ)) : Integrable (M n a) (P n) :=
    ((hMart n).integrable a |>.add ((hSource n a ha).integrable (by norm_num))).congr (hEq n a ha).symm
  have hDiff (n : ℕ) (a : ℝ) (ha : a ∈ ({s, t} : Set ℝ)) :
      ∀ᵐ ω ∂P n, M n a ω - (W n).walshProcess (N n) a ω = S n a ω * 1 := by
    filter_upwards [hEq n a ha] with ω hω
    rw [hω]
    ring
  apply tendsto_testedIncrementExpectation_of_fixedTime_residual (norm_nonneg G) hAm
    (fun n => ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hCb n ω)
    hMI (fun n a _ => (hMart n).integrable a) hSource
    (D := fun _ _ _ => 1) (K := 1) (fun _ _ _ => memLp_const _) hDiff ?_ hSourceLim
  · have he (n : ℕ) : testedIncrementExpectation (P n) (C n) s t ((W n).walshProcess (N n)) = 0 :=
      integral_mul_martingale_increment (hMart n) hst (hC n) (hCb n)
    simp only [he]
    exact tendsto_const_nhds
  · exact Eventually.of_forall fun n a _ => by
      rw [testedL2Norm, eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num), measure_univ]
      simp

end SBM

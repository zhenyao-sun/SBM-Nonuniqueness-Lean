import SBM.TemperedLimitWalshRates
import SBM.TemperedLimitTestedSquare
import SBM.TemperedTestedDriftLimit
import SBM.TemperedTestedDriftMoments
import SBM.WalshRationalCrossProcess
import SBM.WalshIdentificationFromMartingales
import SBM.WalshTerminalEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

set_option maxHeartbeats 1200000 in
/-- The exact linear, square, and field–noise cross martingales identify
the weak field equation as a Walsh equation driven by the common noise. -/
theorem exists_temperedLimit_testedWalshEquation
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (W : WhiteNoise (temperedLimitBasis μ))
    (B : TemperedLimitSample μ → BrownianCoordinatePathSpace)
    (hB : W.HasRationalSpatialNoisePaths B)
    (hBVersion : ∀ k (t : Ici (0 : ℝ)), (fun q => B q k t) =ᵐ[μ.completion] fun q => q.2.2 k t)
    (j : Fin 2) (H : ℝ≥0) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (hφ₂ : Integrable (fun x => φ x ^ 2))
    {R K E : ℝ} (hR : 0 ≤ R)
    (hφs : ∀ x ∉ Icc (-R) R, φ x = 0) (hψs : ∀ x ∉ Icc (-R) R, ψ x = 0)
    (hK : ∀ x, |φ x| ≤ K) (hE : ∀ x, |ψ x| ≤ E)
    (hPoint : ∀ T ≥ 0, ∃ M, 0 ≤ M ∧ ∀ r ∈ Icc 0 T, ∀ x,
      Integrable (fun q => (temperedJointField j q).testedValue r x ^ 4) μ ∧
        (∫ q, (temperedJointField j q).testedValue r x ^ 4 ∂μ) ≤ M)
    (initial : ℝ)
    (hInit : (fun q : TemperedJointLawSpace => testedPathPairing id φ (temperedJointField j q) 0) =ᵐ[μ]
      fun _ => initial)
    (hX : testedDriftMartingale μ j φ ψ initial)
    (hSq : testedSquareMartingale μ j φ ψ initial)
    (hCross : ∀ k, testedNoiseCrossMartingale μ j φ ψ initial k) :
    letI : IsProbabilityMeasure μ.completion :=
      ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    ∃ g : PredictableL2 (temperedLimitBasis μ),
      (∀ z, g.val z = if z.2.1 ∈ Ioc 0 (H : ℝ) then
        φ z.2.2 * Real.sqrt ((temperedJointField j z.1).testedValue z.2.1 z.2.2) else 0) ∧
      (fun q : TemperedLimitSample μ => testedPathDrift φ ψ initial H (temperedJointField j q)) =ᵐ[μ.completion]
        (W.walshIntegral.integral g : TemperedLimitSample μ → ℝ) := by
  let Ω := TemperedLimitSample μ
  let m₀ : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (TemperedLimitSample μ))
  let F : @StochasticBasis Ω m₀ μ.completion := temperedLimitBasis μ
  letI : IsProbabilityMeasure μ.completion :=
    ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let X (t : ℝ≥0) (q : Ω) := testedPathDrift φ ψ initial t (temperedJointField j q)
  let S (t : ℝ≥0) (q : Ω) := testedPathPositiveSquareCompensator φ t (temperedJointField j q)
  let Z (k : ℕ) (t : ℝ≥0) (q : Ω) := B q k ⟨t, mem_Ici.mpr t.coe_nonneg⟩
  let C (k : ℕ) (t : ℝ≥0) (q : Ω) :=
    testedPathTimeIntegral Real.sqrt (rationalSpatialTest k φ) t (temperedJointField j q)
  obtain ⟨M, hM, hPointH⟩ := hPoint H H.coe_nonneg
  obtain ⟨g, hg, hEnergy, hRate⟩ := exists_temperedLimit_testedWalshIntegrand μ j H hM hPointH hφ hφ₂
  let D (k : ℕ) (t : ℝ≥0) (q : Ω) := ∫ r in 0..(t : ℝ), ∫ x,
    g.val (q, r, x) * (Ioc ((rationalSpatialEndpoints k).1 : ℝ)
      ((rationalSpatialEndpoints k).2 : ℝ)).indicator (fun _ => (1 : ℝ)) x
  let Y (t : ℝ≥0) := W.walshProcess g t
  have hYZ (k : ℕ) : Martingale (Z k) F.nonnegativeFiltration μ.completion ∧
      (∀ t, MemLp (Z k t) 2 μ.completion) ∧ (∀ t, Integrable (D k t) μ.completion) ∧
      Martingale (fun (t : ℝ≥0) q => Y t q * Z k t q - D k t q) F.nonnegativeFiltration μ.completion :=
    W.rationalCoordinate_crossMartingale B hB k g
  let lift (t : ℝ≥0) : Ici (0 : ℝ) := ⟨t, mem_Ici.mpr t.coe_nonneg⟩
  have hXM : Martingale X F.nonnegativeFiltration μ.completion :=
    ⟨fun t => hX.1 (lift t), fun s t hst => hX.2 (lift s) (lift t) hst⟩
  have hSM : Martingale (fun (t : ℝ≥0) q => X t q ^ 2 - S t q) F.nonnegativeFiltration μ.completion :=
    ⟨fun t => hSq.1 (lift t), fun s t hst => hSq.2 (lift s) (lift t) hst⟩
  have hYM : Martingale Y F.nonnegativeFiltration μ.completion :=
    ⟨fun t => (W.walshProcess_martingale g).1 t, fun s t hst => (W.walshProcess_martingale g).2 s t hst⟩
  have hY₂ (t : ℝ≥0) : MemLp (Y t) 2 μ.completion :=
    (memLp_congr_ae (W.walshProcess_ae_eq g t)).mpr (Lp.memLp _)
  have hX₂ (t : ℝ≥0) : MemLp (X t) 2 μ.completion := by
    obtain ⟨M, hM, hBnd⟩ := hPoint t t.coe_nonneg
    let x (q : TemperedJointLawSpace) := testedPathDrift φ ψ initial t (temperedJointField j q)
    have hm : Measurable x :=
      ((continuous_testedPathDrift hφ hφc hψ hψc initial t).comp (continuous_temperedJointField j)).measurable
    have h₄ := testedPathDrift_fourthMoment (temperedJointField j)
      (continuous_temperedJointField j).measurable (show (t : ℝ) ∈ Icc 0 (t : ℝ) from ⟨t.coe_nonneg, le_rfl⟩)
      hφ hψ hφc hψc hR hM hφs hψs hK hE hBnd initial
    have h₂ := secondMoment_of_fourthMoment hm h₄
    apply (memLp_two_iff_integrable_sq ((hXM.1 t).mono (F.filtration.le t)).aestronglyMeasurable).mpr
    exact (measurePreserving_temperedLimitSample μ).integrable_comp_of_integrable h₂.1
  have hZVersion (k : ℕ) (t : ℝ≥0) :
      Z k t =ᵐ[μ.completion] fun q => testedJointCoordinate k t q := by
    have he := hBVersion k (lift t)
    filter_upwards [he] with q hq
    change Z k t q = q.2.2 k ⟨max (t : ℝ) 0, mem_Ici.mpr (le_max_right _ _)⟩
    rw [show (⟨max (t : ℝ) 0, mem_Ici.mpr (le_max_right _ _)⟩ : Ici (0 : ℝ)) = lift t from
      Subtype.ext (max_eq_left t.coe_nonneg)]
    exact hq
  let V (k : ℕ) (t : ℝ≥0) (q : Ω) := testedJointNoiseCross j φ ψ initial k t q
  have hVM (k : ℕ) : Martingale (V k) F.nonnegativeFiltration μ.completion :=
    ⟨fun t => (hCross k).1 (lift t), fun s t hst => (hCross k).2 (lift s) (lift t) hst⟩
  have hVeq (k : ℕ) (t : ℝ≥0) : V k t =ᵐ[μ.completion] fun q => X t q * Z k t q - C k t q := by
    filter_upwards [hZVersion k t] with q hq
    change X t q * testedJointCoordinate k t q - C k t q = X t q * Z k t q - C k t q
    rw [hq]
  have hXC (k : ℕ) :
      Martingale (fun t q => X t q * Z k t q - C k t q) F.nonnegativeFiltration μ.completion := by
    refine ⟨fun t => (F.measurable_of_ae_eq t.coe_nonneg ((hVM k).1 t).measurable (hVeq k t)).stronglyMeasurable, ?_⟩
    intro s t hst
    exact (condExp_congr_ae (hVeq k t).symm).trans (((hVM k).2 s t hst).trans (hVeq k s))
  have hCi (k : ℕ) (t : ℝ≥0) : Integrable (C k t) μ.completion := by
    have hi := ((hX₂ t).integrable_mul ((hYZ k).2.1 t)).sub ((hXC k).integrable t)
    convert hi using 1
    funext q
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have ht₀ (θ f : ℝ → ℝ) (u : TemperedPathSpace) : testedPathTimeIntegral θ f 0 u = 0 := by
    rw [testedPathTimeIntegral_eq_intervalIntegral θ f le_rfl, intervalIntegral.integral_same]
  have hX₀ : X 0 =ᵐ[μ.completion] fun _ => 0 := by
    have hi := hInit.comp_tendsto (measurePreserving_temperedLimitSample μ).quasiMeasurePreserving.tendsto_ae
    filter_upwards [hi] with q hq
    change testedPathPairing id φ (temperedJointField j q) 0 = initial at hq
    simp only [X, NNReal.coe_zero, testedPathDrift, hq, sub_self, ht₀, mul_zero]
  have hS₀ : S 0 =ᵐ[μ.completion] fun _ => 0 := ae_of_all _ fun q => by
    simp only [S, NNReal.coe_zero, testedPathPositiveSquareCompensator, ht₀]
  have hSH : Integrable (S H) μ.completion := (g.integrable_crossEnergy g H).congr hEnergy
  have hNorm : ‖(hX₂ H).toLp (X H)‖ ^ 2 = ‖g.squareIntegrable.toLp g.val‖ ^ 2 := by
    rw [tested_terminal_energy_of_squareMartingale (hX₂ H) hX₀ hS₀ hSH hSM,
      ← integral_congr_ae hEnergy]
    exact g.integral_crossEnergy_eq_norm_sq_of_support H (fun z hz => by
      rw [hg, if_neg fun h => hz ⟨mem_univ _, h, mem_univ _⟩])
  have hYH : Y H =ᵐ[μ.completion] (W.walshIntegral.integral g : Ω → ℝ) :=
    W.walshProcess_ae_eq_integral_of_support g H (fun z hz => by
      rw [hg, if_neg fun h => hz ⟨mem_univ _, h, mem_univ _⟩])
  refine ⟨g, hg, W.eq_walshIntegral_of_matching_crossMartingales g H X Y Z C D hXM hYM
    (fun k => (hYZ k).1) hXC (fun k => (hYZ k).2.2.2) hX₂ hY₂
    (fun k => (hYZ k).2.1) hCi (fun k => (hYZ k).2.2.1)
    (fun k t ht => ae_of_all _ fun q => (hRate k t ht q).symm) (fun k a b hab =>
      hB.2.2.2 k a b a.coe_nonneg hab) hYH hNorm⟩

end SBM

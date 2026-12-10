import SBM.TemperedReplayWalshLimit
import SBM.WalshVanishingCylinder

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- The two actual limit fields satisfy the deterministic tested heat
equation on each fixed closed cylinder on which the observed field is
strictly negative. The stochastic term vanishes before the exit. -/
theorem HasTentTestedWalshEquations.ae_testedHeat_on_negative_cylinder
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hW : HasTentTestedWalshEquations μ W)
    (j : Fin 2) {a b : ℝ≥0} (hab : a ≤ b) {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hs : ∀ x ∉ K, φ x = 0) :
    ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      (∀ t ∈ Icc (a : ℝ) (b : ℝ), ∀ x ∈ K, (temperedJointField j q).testedValue t x < 0) →
      testedPathPairing id φ (temperedJointField j q) b -
        testedPathPairing id φ (temperedJointField j q) a =
        (1 / 2) * ∫ t in (a : ℝ)..(b : ℝ),
          testedPathPairing id (deriv (deriv φ)) (temperedJointField j q) t := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let F := temperedLimitBasis μ
  let U : Field (TemperedLimitSample μ) := fun q t x => (temperedJointField j q).testedValue t x
  have hc (q : TemperedLimitSample μ) : ContinuousOn (fun p : ℝ × ℝ => U q p.1 p.2)
      (Icc (a : ℝ) (b : ℝ) ×ˢ K) :=
    (TemperedPathSpace.continuous_testedValue.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hm (t : ℝ) (ht : t ∈ Icc (a : ℝ) (b : ℝ)) (x : ℝ) (_hx : x ∈ K) :
      Measurable[F.filtration t] (fun q => U q t x) :=
    measurable_temperedLimit_observations μ t (.inl (j, ⟨t, a.coe_nonneg.trans ht.1, le_rfl⟩, x))
  obtain ⟨g₁, hg₁, hEq₁⟩ := hW j a φ hφ hφc
  obtain ⟨g₂, hg₂, hEq₂⟩ := hW j b φ hφ hφc
  let g := g₂.restrict (timeCut (TemperedLimitSample μ) a)ᶜ (F.predictable_timeCut a).compl
  have hg (z : TemperedLimitSample μ × SpaceTime) : g.val z =
      if z.2.1 ∈ Ioc (a : ℝ) (b : ℝ) then φ z.2.2 * Real.sqrt (U z.1 z.2.1 z.2.2) else 0 := by
    change ((timeCut (TemperedLimitSample μ) a)ᶜ).indicator g₂.val z = _
    by_cases h1 : z.2.1 ∈ Ioc (0 : ℝ) (a : ℝ)
    · have hCut : z ∉ (timeCut (TemperedLimitSample μ) a)ᶜ := by simpa [timeCut] using h1
      have h2 : z.2.1 ∉ Ioc (a : ℝ) (b : ℝ) := fun h => (not_lt_of_ge h1.2) h.1
      simp [Set.indicator_of_notMem hCut, h2]
    · have hCut : z ∈ (timeCut (TemperedLimitSample μ) a)ᶜ := by simpa [timeCut] using h1
      rw [Set.indicator_of_mem hCut, hg₂]
      have he : z.2.1 ∈ Ioc (0 : ℝ) (b : ℝ) ↔ z.2.1 ∈ Ioc (a : ℝ) (b : ℝ) := by
        exact ⟨fun h => ⟨lt_of_not_ge (fun h' => h1 ⟨h.1, h'⟩), h.2⟩,
          fun h => ⟨a.coe_nonneg.trans_lt h.1, h.2⟩⟩
      simp [he, U]
  have hSplit : W.walshIntegral.integral g₂ =
      W.walshIntegral.integral g + W.walshIntegral.integral g₁ := by
    refine (W.walshIntegral.linear 1 1 g g₁ g₂ (ae_of_all _ fun z => ?_)).trans (by simp)
    change g₂.val z = 1 * g.val z + 1 * g₁.val z
    rw [hg, hg₁, hg₂]
    by_cases h1 : z.2.1 ∈ Ioc (0 : ℝ) (a : ℝ)
    · have h2 : z.2.1 ∈ Ioc (0 : ℝ) (b : ℝ) := ⟨h1.1, h1.2.trans hab⟩
      have h3 : z.2.1 ∉ Ioc (a : ℝ) (b : ℝ) := fun h => (not_lt_of_ge h1.2) h.1
      simp only [if_pos h1, if_pos h2, if_neg h3, one_mul, zero_add]
    · have he : z.2.1 ∈ Ioc (0 : ℝ) (b : ℝ) ↔ z.2.1 ∈ Ioc (a : ℝ) (b : ℝ) :=
        ⟨fun h => ⟨lt_of_not_ge (fun h' => h1 ⟨h.1, h'⟩), h.2⟩,
          fun h => ⟨a.coe_nonneg.trans_lt h.1, h.2⟩⟩
      simp [h1, he, U]
  have hZero := W.integral_eq_zero_of_negative_cylinder a.coe_nonneg (show (a : ℝ) ≤ b from hab)
    hK hne U hc hm g (fun z hn => by
      rw [hg] at hn
      split at hn
      · rename_i ht
        refine ⟨ht, ?_, ?_⟩
        · by_contra hx
          exact hn (by rw [hs z.2.2 hx, zero_mul])
        · by_contra hu
          exact hn (by rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hu), mul_zero])
      · exact (hn rfl).elim)
  have hAdd := Lp.coeFn_add (W.walshIntegral.integral g) (W.walshIntegral.integral g₁)
  rw [← hSplit] at hAdd
  obtain ⟨hψ, hψc, _⟩ := exists_compactSmoothTest_bounds hφ hφc
  filter_upwards [hEq₁, hEq₂, hZero, hAdd] with q h1 h2 h0 he hnegative
  have h := h0 hnegative
  change _ = W.walshIntegral.integral g₂ q at h2
  change _ = W.walshIntegral.integral g₁ q at h1
  change W.walshIntegral.integral g₂ q = W.walshIntegral.integral g q + W.walshIntegral.integral g₁ q at he
  rw [h, zero_add] at he
  -- Re-express the difference of primitives as the increment on [a,b].
  have hDifference :
      testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) b (temperedJointField j q) =
        testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) a (temperedJointField j q) :=
    h2.trans (he.trans h1.symm)
  unfold testedPathDrift at hDifference
  rw [testedPathTimeIntegral_eq_intervalIntegral _ _ b.coe_nonneg,
    testedPathTimeIntegral_eq_intervalIntegral _ _ a.coe_nonneg] at hDifference
  have hp : Continuous (testedPathPairing id (deriv (deriv φ)) (temperedJointField j q)) :=
    (continuous_testedPathPairing continuous_id hψ hψc).comp (continuous_const.prodMk continuous_id)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable (μ := volume) 0 (a : ℝ))
    (hp.intervalIntegrable (a : ℝ) (b : ℝ))
  linarith only [hadd, hDifference]

/-- A single full-measure event supports the negative-cylinder identity
for rational time and space endpoints and any countable family of tests. -/
theorem HasTentTestedWalshEquations.ae_testedHeat_on_rational_negative_cylinders
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hW : HasTentTestedWalshEquations μ W)
    {ι : Type*} [Countable ι] (test : ι → ℝ → ℝ) (h₂ : ∀ i, ContDiff ℝ 2 (test i))
    (hc : ∀ i, HasCompactSupport (test i)) :
    ∀ᵐ q : TemperedLimitSample μ ∂μ.completion, ∀ (j : Fin 2) (a b c d : ℚ) (i : ι),
      0 ≤ a → a ≤ b → c ≤ d → (∀ x ∉ Icc (c : ℝ) (d : ℝ), test i x = 0) →
      (∀ t ∈ Icc (a : ℝ) (b : ℝ), ∀ x ∈ Icc (c : ℝ) (d : ℝ),
        (temperedJointField j q).testedValue t x < 0) →
      testedPathPairing id (test i) (temperedJointField j q) b -
        testedPathPairing id (test i) (temperedJointField j q) a =
        (1 / 2) * ∫ t in (a : ℝ)..(b : ℝ),
          testedPathPairing id (deriv (deriv (test i))) (temperedJointField j q) t := by
  classical
  simp only [ae_all_iff]
  intro j a b c d i ha hab hcd hs
  let a₀ : ℝ≥0 := ⟨a, by exact_mod_cast ha⟩
  let b₀ : ℝ≥0 := ⟨b, by exact_mod_cast ha.trans hab⟩
  have hab₀ : a₀ ≤ b₀ := by
    change (a : ℝ) ≤ b
    exact_mod_cast hab
  have hcd₀ : (c : ℝ) ≤ d := by exact_mod_cast hcd
  exact hW.ae_testedHeat_on_negative_cylinder j hab₀ isCompact_Icc
    (nonempty_Icc.mpr hcd₀) (h₂ i) (hc i) hs

end SBM

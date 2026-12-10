import SBM.StoppedWalshLikelihood
import SBM.WhiteNoiseSpatialBrownian

open MeasureTheory ProbabilityTheory Set

namespace SBM

open SelectionSignedSourceMass

/-- The archived two-test cap applied on the original white-noise basis
produces a positive mean-one affine likelihood. Its conditional density
is the affine function of the stopped source-bump coordinate. -/
theorem WhiteNoise.exists_sourceBump_likelihood
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {s m D e : ℝ}
    (hs : 0 ≤ s) (hm : 0 < m) (hD : 0 < D) (he : |e| = 1)
    (x : ℝ) {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (G : Ω → ℝ → ℝ)
    (hGm : ∀ t ∈ Icc s (s + m), Measurable[F.filtration t] (fun ω => ∫ r in s..t, G ω r))
    (hGi : ∀ ω, IntervalIntegrable (G ω) volume s (s + m)) :
    ∃ Y : ℝ → Ω → ℝ, ∃ L : Ω → ℝ,
      let τ := fun ω => sourceStopTime m s D (fun t => Y t ω) (G ω)
      (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Y s =ᵐ[P] 0 ∧
      IsStoppingTime F.filtration τ ∧ Measurable L ∧ Integrable L P ∧ (∀ ω, 0 ≤ L ω) ∧
      (∫ ω, L ω ∂P) = 1 ∧ IsProbabilityMeasure (likelihoodMeasure P L) ∧
      (L =ᵐ[P] fun ω => denominator e (tilt D) (Real.sqrt m) (Y (τ ω) ω)) ∧
      (∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ 3 / 2) ∧
      (∀ t ≤ s + m, P[L | F.filtration t] =ᵐ[P] fun ω =>
        denominator e (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω)) ∧
      ∃ g : PredictableL2 F,
        (g.val = fun z => spatialWeightIntegrand (SelectionSourceBudget.sourceBump m x w) s (s + m) z.2) ∧
        ∀ t, Y t =ᵐ[P] W.walshProcess g t := by
  let b := SelectionSourceBudget.sourceBump m x w
  have hbm : Measurable b := by
    unfold b SelectionSourceBudget.sourceBump
    exact (hw.comp (by fun_prop)).const_mul _
  have hbu : (∫ y, b y ^ 2) = 1 :=
    (SelectionBrownianSource.integral_sourceBump_sq hm x w).trans hunit
  have hL2 : MemLp b 2 volume := by
    apply (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).mpr
    by_contra hn
    rw [integral_undef hn] at hbu
    exact zero_ne_one hbu
  have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
  let g : PredictableL2 F := PredictableL2.ofSpatialWeight hs hsT hbm hL2
  obtain ⟨Y, hYm, hYe, hYc⟩ := W.exists_continuous_walshProcess g
  have hcut : (g.restrictTime s).val = 0 := by
    funext z
    change (timeCut Ω s).indicator (fun z => spatialWeightIntegrand b s (s + m) z.2) z = 0
    by_cases hz : z ∈ timeCut Ω s
    · have hn : z.2.1 ∉ Ioc s (s + m) := fun h => (not_lt_of_ge hz.2.1.2) h.1
      rw [Set.indicator_of_mem hz, spatialWeightIntegrand, Set.indicator_of_notMem hn]
    · rw [Set.indicator_of_notMem hz]
  have hzero : W.walshIntegral.integral (g.restrictTime s) = 0 := by
    simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 g g (g.restrictTime s)
      (ae_of_all _ fun z => by rw [hcut]; simp)
  have hY₀ : Y s =ᵐ[P] 0 := by
    refine (hYe s).trans ((W.walshProcess_ae_eq g s).trans ?_)
    rw [hzero]
    exact Lp.coeFn_zero ℝ 2 P
  let τ (ω : Ω) := sourceStopTime m s D (fun t => Y t ω) (G ω)
  have hτ : IsStoppingTime F.filtration τ :=
    isStoppingTime_sourceStopTime F.filtration hm (fun t ht => hYm t (hs.trans ht.1))
      (fun ω => (hYc ω).continuousOn) hGm hGi
  have hτr (ω : Ω) : τ ω ∈ Icc s (s + m) :=
    (clampedFirstHit_spec hsT (fun _ hv => hv.1)).1
  have hcaps : ∀ᵐ ω ∂P, 1 / 2 ≤ denominator e (tilt D) (Real.sqrt m) (Y (τ ω) ω) ∧
      denominator e (tilt D) (Real.sqrt m) (Y (τ ω) ω) ≤ 3 / 2 := by
    filter_upwards [hY₀] with ω h₀
    have h := sourceStopTime_caps hm hD (C := fun t => Y t ω) (G := G ω)
      (hYc ω).continuousOn h₀ (hGi ω) (τ ω) ⟨(hτr ω).1, le_rfl⟩
    exact denominator_bounds he hD (Real.sqrt_pos.mpr hm) h.1
  let a := e * tilt D / Real.sqrt m
  have hden (z : ℝ) : 1 + a * z = denominator e (tilt D) (Real.sqrt m) z := by
    unfold a denominator
    ring
  obtain ⟨L, hLm, hLi, hL₀, hmean, hLlaw, hLcond⟩ :=
    W.exists_stopped_affine_likelihood g Y hYc hYe hτ hs hsT (fun ω => (hτr ω).1)
      (fun ω => (hτr ω).2) hY₀ a (hcaps.mono fun ω h => by rw [hden]; linarith [h.1])
  have hlaw : L =ᵐ[P] fun ω => denominator e (tilt D) (Real.sqrt m) (Y (τ ω) ω) := by
    simpa only [hden] using hLlaw
  have hLp : IsProbabilityMeasure (likelihoodMeasure P L) :=
    likelihoodMeasure_isProbability hLi (Filter.Eventually.of_forall hL₀) hmean
  refine ⟨Y, L, hYm, hYc, hY₀, hτ, hLm, hLi, hL₀, hmean, hLp, hlaw, ?_, ?_, ⟨g, rfl, hYe⟩⟩
  · filter_upwards [hlaw, hcaps] with ω h hcap
    rwa [h]
  · intro t ht
    simpa only [hden] using hLcond t ht

end SBM

import SBM.SelectionSourceStoppingMeasurable
import SBM.SelectionBrownianSource
import SBM.SelectionScreenedVariance

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SBM.SelectionSourceBridge

open SBM SelectionSignedSourceMass SelectionSourceBudget SelectionSourceMacrobox
open SelectionSourceStoppingMeasurable SelectionScreenedVariance SelectionScreenedHeat
open SelectionSourceTruncation SelectionBrownianMaximal

/-- Joint measurability of the spatially integrated physical rate. -/
theorem measurable_proposalRate {Ω : Type*} [MeasurableSpace Ω]
    (m x η : ℝ) {V : Ω → ℝ × ℝ → ℝ} (hV : Measurable (Function.uncurry V))
    {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (fun p : Ω × ℝ => proposalRate m x η (V p.1) w p.2) := by
  have hV' : Measurable (fun p : (Ω × ℝ) × ℝ => V p.1.1 (p.1.2, p.2)) :=
    hV.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hB : Measurable (sourceBump m x w) := by
    unfold sourceBump
    exact measurable_const.mul (hw.comp (by fun_prop))
  have hσ : Measurable (regularizedCoeff η) := by unfold regularizedCoeff; fun_prop
  exact (((hB.comp measurable_snd).mul (hσ.comp hV')).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable

/-- Compact support and continuity on the physical proposal box give
pathwise interval integrability of the spatial rate. -/
theorem proposalRate_intervalIntegrable {m s x η : ℝ} (hm : 0 < m)
    {V : ℝ × ℝ → ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hsupp : ∀ y ∉ Icc (-2 : ℝ) 2, w y = 0)
    (hV : ContinuousOn V (Icc s (s + m) ×ˢ Icc (x - 2 * Real.sqrt m) (x + 2 * Real.sqrt m))) :
    IntervalIntegrable (proposalRate m x η V w) volume s (s + m) := by
  let T := Ioc s (s + m)
  let B := Icc (x - 2 * Real.sqrt m) (x + 2 * Real.sqrt m)
  let f : ℝ × ℝ → ℝ := fun p => sourceBump m x w p.2 * regularizedCoeff η (V p)
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hb : Continuous (sourceBump m x w) := by
    unfold sourceBump
    exact continuous_const.mul (hw.comp (by fun_prop))
  have hσ : Continuous (regularizedCoeff η) := by unfold regularizedCoeff; fun_prop
  have hf : ContinuousOn f (Icc s (s + m) ×ˢ B) :=
    (hb.comp continuous_snd).continuousOn.mul (hσ.comp_continuousOn hV)
  have hi : IntegrableOn f (Icc s (s + m) ×ˢ B) ((volume : Measure ℝ).prod volume) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsmall : Integrable f ((volume.restrict T).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self (Subset.rfl))
  have hzero {z : ℝ} (hz : z ∉ B) : sourceBump m x w z = 0 := by
    unfold sourceBump
    rw [hsupp ((z - x) / Real.sqrt m) ?_, mul_zero]
    intro h
    apply hz
    change x - 2 * Real.sqrt m ≤ z ∧ z ≤ x + 2 * Real.sqrt m
    have h1 := (le_div_iff₀ hs).mp h.1
    have h2 := (div_le_iff₀ hs).mp h.2
    exact ⟨by linarith, by linarith⟩
  let S := (univ : Set ℝ) ×ˢ B
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hcut : IntegrableOn f S ((volume.restrict T).prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hsmall
  have hfull : Integrable f ((volume.restrict T).prod volume) := by
    refine (hcut.integrable_indicator hS).congr (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ S
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp]
      have hpb : p.2 ∉ B := fun h => hp ⟨trivial, h⟩
      simp [f, hzero hpb]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right hm.le)).2
    hfull.integral_prod_left

/-- An integrable normalized mass gives joint integrability of its
nonnegative physical rate once the pathwise sections are integrable. -/
theorem proposalRate_joint_integrable_of_mass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m s : ℝ} (hm : 0 < m)
    {G : Ω → ℝ → ℝ} (hG : Measurable (Function.uncurry G)) (hG₀ : ∀ ω t, 0 ≤ G ω t)
    (hsec : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (hJ : Integrable (fun ω => normalizedMass m s (G ω)) μ) :
    Integrable (Function.uncurry G) (μ.prod (volume.restrict (Ioc s (s + m)))) := by
  refine (integrable_prod_iff hG.aestronglyMeasurable).2
    ⟨ae_of_all _ fun ω => (hsec ω).1, ?_⟩
  have hEq : (fun ω => ∫ v in Ioc s (s + m), ‖G ω v‖) =
      fun ω => (m * Real.sqrt m) * normalizedMass m s (G ω) := by
    funext ω
    simp only [Real.norm_of_nonneg (hG₀ ω _), normalizedMass,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right hm.le)]
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hm.ne' (Real.sqrt_pos.mpr hm).ne'), one_mul]
  change Integrable (fun ω => ∫ v in Ioc s (s + m), ‖G ω v‖) μ
  rw [hEq]
  exact hJ.const_mul _

/-- Exact first- and second-moment constants for the normalized source.
They depend only on the two screens and the fixed bump. -/
noncomputable def sourceMeanLower (c K : ℝ) (w : ℝ → ℝ) : ℝ :=
  (Real.sqrt (c / 2) / 2 * ((c / 2) ^ 2 / K)) * ((1 / 2) * ∫ y in Icc (-1 : ℝ) 1, w y)

noncomputable def sourceSecondUpper (A : ℝ) (w : ℝ → ℝ) : ℝ :=
  2 * A * (∫ y, w y) ^ 2

theorem sourceMeanLower_pos {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    {w : ℝ → ℝ} (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hwpos : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < w y) :
    0 < sourceMeanLower c K w := by
  unfold sourceMeanLower
  rw [← sourceMeasure_occupationWindow hw hw₀]
  exact mul_pos (by positivity) (occupationWindow_positive hw hw₀ hwpos)

/-- One deterministic threshold works for every screened interval and
for either sign. -/
noncomputable def sourceThreshold (L U : ℝ) : ℝ :=
  max 1 (2 * (Real.sqrt U * Real.sqrt (1 + U)) / L)

theorem sourceThreshold_pos (L U : ℝ) : 0 < sourceThreshold L U :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem sourceThreshold_large {L : ℝ} (hL : 0 < L) (U : ℝ) :
    2 * (Real.sqrt U * Real.sqrt (1 + U)) ≤ L * sourceThreshold L U := by
  rw [mul_comm L]
  exact (div_le_iff₀ hL).mp (le_max_right _ _)

/-- The lower heat mean on the positive-age occupation window. -/
noncomputable def screenedMeanLower (c₀ : ℝ) : ℝ := kernelConstant * Real.exp (-4) * c₀

theorem screenedMeanLower_pos {c₀ : ℝ} (hc₀ : 0 < c₀) : 0 < screenedMeanLower c₀ := by
  unfold screenedMeanLower kernelConstant
  positivity

/-- Produce the four box moment inputs to the normalized-source theorem
from the exact stochastic identities and the two rescaled screens. -/
theorem screenedMacrobox_field_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : ℝ → ℝ} (hui : Integrable u)
    (hum : Measurable u) (hu₀ : ∀ y, 0 ≤ u y) {M : ℝ} (huM : ∀ y, u y ≤ M)
    {b C₀ c₀ ξ : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8) (hξ : 0 ≤ ξ)
    (huLocal : c₀ ≤ ∫ y in Icc (-1 : ℝ) 1, u y)
    (huTail : (∫ y, Real.exp (-b * y ^ 2) * u y) ≤ C₀)
    {X : Ω × (ℝ × ℝ) → ℝ} (hX : Measurable X) (hX₀ : ∀ p, 0 ≤ X p)
    (hXi : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ y, Integrable (fun ω => X (ω, r, y)) μ)
    (hmean : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ y, (∫ ω, X (ω, r, y) ∂μ) = heatFlow u r y)
    (N : ℝ → ℝ → Ω → ℝ)
    (hN : ∀ z ∈ occupationWindow, MemLp (N z.1 z.2) 2 μ)
    (hmild : ∀ z ∈ occupationWindow,
      (fun ω => X (ω, z)) =ᵐ[μ] fun ω => heatFlow u z.1 z.2 + N z.1 z.2 ω)
    (hIso : ∀ z ∈ occupationWindow, (∫ ω, N z.1 z.2 ω ^ 2 ∂μ) =
      ∫ l in Ioo 0 z.1, ∫ y, heatKernel (z.1 - l) (z.2 - y) ^ 2 *
        (∫ ω, regularizedCoeff ξ (X (ω, l, y)) ^ 2 ∂μ)) :
    (∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, (∫ ω, X (ω, z) ∂μ) ≤
      screenedMeanConstant b C₀ * z.1 ^ (-(1 / 2 : ℝ))) ∧
    (∀ z ∈ occupationWindow, screenedMeanLower c₀ ≤ ∫ ω, X (ω, z) ∂μ) ∧
    ∀ z ∈ occupationWindow, MemLp (fun ω => X (ω, z)) 2 μ ∧
      (∫ ω, X (ω, z) ^ 2 ∂μ) ≤ screenedSecondMomentConstant b C₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [hmean z.1 hz.1 z.2]
    exact heatFlow_screen_upper hui hu₀ hb₀ hb hz.1 (abs_le.mpr hz.2) huTail
  · intro z hz
    have hr : z.1 ∈ Ioc (0 : ℝ) 1 := ⟨(by norm_num : 0 < (1 / 2 : ℝ)).trans_le hz.1.1, hz.1.2⟩
    rw [hmean z.1 hr z.2]
    exact heatFlow_occupation_lower hui hu₀ huLocal hz.1 hz.2
  · intro z hz
    exact screened_point_second_moment hui hum hu₀ huM hb₀ hb hξ hz.1 hz.2 huTail hX hX₀
      (fun l hl => hXi l ⟨hl.1, hl.2.le.trans hz.1.2⟩)
      (fun l hl => hmean l ⟨hl.1, hl.2.trans hz.1.2⟩) (hN z hz) (hmild z hz) (hIso z hz)

/-- Assemble the macrobox moments, actual two-test stopping rule,
Brownian maximal estimate and through-time density identity. The
unperturbed spatial rate and stopping time are the physical ones
formed from the field. This theorem supplies their measurability,
interval integrability, and active denominator bound. -/
theorem signedMacrobox_mass_lower {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsFiniteMeasure ν]
    {m s x η e A c K D : ℝ} (hm : 0 < m) (hη : 0 ≤ η) (he : |e| = 1)
    (hc : 0 < c) (hK : 0 < K) (hD : 0 < D) (hsmall : η / Real.sqrt m ≤ c / 8)
    {w : ℝ → ℝ} (hwi : Integrable w) (hw : Continuous w) (hw₀ : ∀ y, 0 ≤ w y)
    (hsupp : ∀ y ∉ Icc (-2 : ℝ) 2, w y = 0)
    (V : Ω → ℝ × ℝ → ℝ) (hVm : Measurable (Function.uncurry V))
    (hVc : ∀ ω, ContinuousOn (V ω) (Icc s (s + m) ×ˢ
      Icc (x - 2 * Real.sqrt m) (x + 2 * Real.sqrt m)))
    {X : Ω × (ℝ × ℝ) → ℝ} (hX : Measurable X)
    (hscale : ∀ ω r y, X (ω, r, y) = rescaledField m s x (V ω) r y)
    (hX₀ : ∀ p, 0 ≤ X p)
    (hXi : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, Integrable (fun ω => X (ω, z)) μ)
    (hupper : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2,
      (∫ ω, X (ω, z) ∂μ) ≤ A * z.1 ^ (-(1 / 2 : ℝ)))
    (hmean : ∀ z ∈ occupationWindow, c ≤ ∫ ω, X (ω, z) ∂μ)
    (h2 : ∀ z ∈ occupationWindow, MemLp (fun ω => X (ω, z)) 2 μ)
    (hsq : ∀ z ∈ occupationWindow, (∫ ω, X (ω, z) ^ 2 ∂μ) ≤ K)
    {ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω)} {B : ℝ → Ω → ℝ}
    (hB₀ : B s =ᵐ[μ] 0)
    (hBc : ∀ ω, ContinuousOn (fun v => B v ω) (Icc s (s + m)))
    (hBad : ∀ v ∈ Icc s (s + m), StronglyMeasurable[ℱ v] (B v))
    (hBlaw : ∀ t ∈ Icc s (s + m), ∀ u ∈ Icc s (s + m), t ≤ u →
      HasLaw (B u - B t) (gaussianReal 0 (u - t).toNNReal) μ)
    (hBindep : ∀ t ∈ Icc s (s + m), ∀ u ∈ Icc s (s + m), t ≤ u →
      Indep ((borel ℝ).comap (B u - B t)) (ℱ t) μ)
    {G : Ω → ℝ → ℝ} (hG : G = fun ω => proposalRate m x η (V ω) w)
    {τ : Ω → ℝ} (hτ : τ = fun ω => sourceStopTime m s D (fun t => B t ω) (G ω))
    {F : Ω' → ℝ → ℝ}
    (hF : Integrable (Function.uncurry F) (ν.prod (volume.restrict (Ioc s (s + m)))))
    (hchange : ∀ᵐ v ∂volume.restrict (Ioc s (s + m)), (∫ ω, F ω v ∂ν) =
      ∫ ω, denominator e (tilt D) (Real.sqrt m) (B (min v (τ ω)) ω) *
        (e * stoppedSource e (tilt D) (Real.sqrt m) (B v ω) v (τ ω) (G ω v)) ∂μ)
    (hlarge : 2 * (Real.sqrt (sourceSecondUpper A w) * Real.sqrt (1 + sourceSecondUpper A w)) ≤
      sourceMeanLower c K w * D) :
    (tilt D * (sourceMeanLower c K w / 2)) * m ≤ ∫ ω, (∫ v in s..s + m, F ω v) ∂ν := by
  have hJ :
      MemLp (fun ω => normalizedMass m s (G ω)) 2 μ ∧
      sourceMeanLower c K w ≤ (∫ ω, normalizedMass m s (G ω) ∂μ) ∧
      (∫ ω, normalizedMass m s (G ω) ^ 2 ∂μ) ≤ sourceSecondUpper A w := by
    simpa only [hG, sourceMeanLower, sourceSecondUpper] using
      normalizedMass_macrobox_moments hm hη hwi hw.measurable hw₀ hsupp V hX hscale
        hX₀ hc hK hsmall hXi hupper hmean h2 hsq
  have hGm : Measurable (Function.uncurry G) := by
    simpa only [hG, Function.uncurry] using measurable_proposalRate m x η hVm hw.measurable
  have hGi (ω : Ω) : IntervalIntegrable (G ω) volume s (s + m) := by
    rw [hG]
    exact proposalRate_intervalIntegrable hm hw hsupp (hVc ω)
  have hG₀ (ω : Ω) (v : ℝ) : 0 ≤ G ω v := by
    rw [hG]
    exact proposalRate_nonneg hm.le x η (V ω) hw₀ v
  have hGprod := proposalRate_joint_integrable_of_mass hm hGm hG₀ hGi (hJ.1.integrable one_le_two)
  have hτm : Measurable τ := by
    rw [hτ]
    exact measurable_sourceStopTime hm (fun v hv => ((hBad v hv).mono (ℱ.le v)).measurable)
      hBc hGm hGi
  have hcap : ∀ᵐ v ∂volume.restrict (Ioc s (s + m)),
      ∀ᵐ ω ∂μ, v ≤ τ ω → |B v ω| ≤ D * Real.sqrt m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    filter_upwards [hB₀] with ω hω hvt
    have hb : B s ω = 0 := hω
    have hvτ : v ≤ sourceStopTime m s D (fun t => B t ω) (G ω) := by
      simpa only [hτ] using hvt
    exact (sourceStopTime_caps hm hD (hBc ω) hb (hGi ω) v ⟨hv.1.le, hvτ⟩).1
  have hstop : {ω | τ ω < s + m} ⊆
      {ω | ∃ v ∈ Icc s (s + m), D * Real.sqrt m ≤ |B v ω|} ∪
        {ω | D ≤ normalizedMass m s (G ω)} := by
    simpa only [hτ] using sourceStopTime_earlyStop_subset hm (fun ω v => B v ω) G hG₀ hGi
  exact signedSource_mass_lower hm hD he zero_le_one G (fun ω v => B v ω) τ F _
    hτm hG₀ hGprod hF hcap hchange hJ.1 hJ.2.1 hJ.2.2 hstop
    (brownian_interval_crossing_le hm hD hB₀ (ae_of_all _ hBc) hBad hBlaw hBindep) hlarge

end SBM.SelectionSourceBridge

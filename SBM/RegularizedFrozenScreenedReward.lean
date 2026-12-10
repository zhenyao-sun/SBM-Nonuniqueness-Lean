import SBM.RegularizedReplayTiltedRewardUnclipped
import SBM.FrozenNormalizedGapEntropy
import SBM.FrozenGapDensityTail
import SBM.ConditionalHeatInitialEvent

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2700000 in
/-- At a screened observation of the actual frozen pair, the
upper-clipped log increment has the entropy reward under the
common terminal likelihood conditioned on the selected start.
Countable localization supplies the positive start cutoffs. -/
theorem RegularizedReplayState.frozen_screened_entropy_reward
    {η s m A : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (hm : 0 < m) (center : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 s ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 s ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 (s + m) → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 (s + m) → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc s (s + m), ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {T : ℝ} (hT : s + m ≤ T) {D : ℝ → Ω → ℝ}
    (hD : Martingale D F.filtration P) (hD₀ : ∀ r ω, 0 ≤ D r ω) (hDT : (∫ ω, D T ω ∂P) = 1)
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E) (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    {d : Ω → ℝ} (hd : ∀ᵐ ω ∂P, ω ∈ E → 0 < d ω)
    (hDa : ∀ᵐ ω ∂P, ω ∈ E → D s ω = d ω * ∫ x, U.field ω s x - V.field ω s x)
    (hDb : ∀ᵐ ω ∂P, ω ∈ E → D (s + m) ω = d ω * ∫ x, U.field ω (s + m) x - V.field ω (s + m) x)
    {z K R C : ℝ} (hz : 0 ≤ z) (hK : 1 ≤ K) (hR : 0 < R)
    (hzK : z ≤ Real.exp (-(K / 2)) / K) (hηK : η / Real.sqrt m ≤ (K ^ 5)⁻¹)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1)
    (hC : 0 ≤ C) (hΔB : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x))
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    (hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let reward (ω : Ω) := min K (Real.log (D (s + m) ω / D s ω))
    let gap (ω : Ω) := ∫ x, U.field ω s x - V.field ω s x
    let Y (ω : Ω) :=
      (∫ x, Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt m) ^ 2) * V.field ω s x) / m
    let ρ := normalizedGapMeasure (fun ω x => U.field ω s x - V.field ω s x) E
    let R₂ (ω : Ω) := (∫ x, (x - center) ^ 2 ∂ρ ω) / m
    let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * R) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
    (∀ᵐ ω ∂Q₀, Integrable (fun x => (x - center) ^ 2) (ρ ω)) →
    ∀ᵐ ω ∂Q₀, gap ω / m ≤ z → Y ω ≤ R → R₂ ω ≤ R →
      (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 ≤
        Q₀[reward | F.filtration s] ω := by
  intro Q Q₀ reward gap Y ρ R₂ c h₂
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀P := hQ₀Q.trans hQP
  let M (ω : Ω) := ∫ x, U.field ω s x
  let g (ω : Ω) (x : ℝ) := (U.field ω s (center + Real.sqrt m * x) -
    V.field ω s (center + Real.sqrt m * x)) / Real.sqrt m
  let β (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let G (n : ℕ) : Set Ω := {ω | ω ∈ E ∧ β n ≤ gap ω ∧ β n ≤ D s ω ∧ M ω ≤ (n : ℝ) + 1 ∧
    gap ω / m ≤ z ∧ Y ω ≤ R ∧ Integrable (fun x => x ^ 2 * g ω x) ∧
    (∫ x, x ^ 2 * g ω x) ≤ R * ∫ x, g ω x}
  have hβ (n : ℕ) : 0 < β n := inv_pos.mpr (by positivity)
  have hUm := F.measurable_predictable_section U.field_predictable s
  have hVm := F.measurable_predictable_section V.field_predictable s
  have hG (n : ℕ) : MeasurableSet[F.filtration s] (G n) := by
    letI : MeasurableSpace Ω := F.filtration s
    have hgap : Measurable gap := (hUm.sub hVm).stronglyMeasurable.integral_prod_right'.measurable
    have hY : Measurable Y := by
      have hTest : Measurable (fun p : Ω × ℝ => Real.exp (-(3 / 16 : ℝ) *
        ((p.2 - center) / Real.sqrt m) ^ 2)) := by fun_prop
      exact (hTest.mul hVm).stronglyMeasurable.integral_prod_right'.measurable.div_const _
    have hgm : Measurable (uncurry g) := by
      have hMap : Measurable (fun p : Ω × ℝ => (p.1, center + Real.sqrt m * p.2)) := by fun_prop
      exact ((hUm.sub hVm).comp hMap).div_const _
    have hTg : Measurable (fun p : Ω × ℝ => p.2 ^ 2 * g p.1 p.2) :=
      (measurable_snd.pow_const 2).mul hgm
    exact hE.inter ((measurableSet_le measurable_const hgap).inter
      ((measurableSet_le measurable_const (hD.adapted s).measurable).inter
      ((measurableSet_le hUm.stronglyMeasurable.integral_prod_right'.measurable measurable_const).inter
      ((measurableSet_le (hgap.div_const m) measurable_const).inter
      ((measurableSet_le hY measurable_const).inter
      ((measurableSet_integrable hTg.stronglyMeasurable).inter
      (measurableSet_le hTg.stronglyMeasurable.integral_prod_right'.measurable
        (hgm.stronglyMeasurable.integral_prod_right'.measurable.const_mul R))))))))
  have hL (n : ℕ) := U.frozen_tilted_entropy_log_reward_unclipped hη hs hm center hf hfI hBf V
    hInitU hInitV hSupU hSupV hPosU hPosV hOrd hT hD hD₀ hDT (hG n)
    (hd.mono fun _ h hw => h hw.1) (hDa.mono fun _ h hw => h hw.1) (hDb.mono fun _ h hw => h hw.1)
    (hβ n) (hβ n) (fun _ hw => hw.2.1) (fun _ hw => hw.2.2.1)
    (by positivity : 0 ≤ (n : ℝ) + 1) hz hK hR hzK hηK
    (fun _ hw => hw.2.2.2.1) (fun _ hw => hw.2.2.2.2.1) (fun _ hw => hw.2.2.2.2.2.1)
    (fun _ hw => hw.2.2.2.2.2.2)
    hφ hφI hφ₀ hφB hC hΔB hcore hsupp
  have hCe := condExp_cond_event_of_condExp (F.filtration.le s) hE hEQ
    (condExp_tilted_log_bounds F.filtration hD (by linarith) hT hD₀ hDT (zero_le_one.trans hK)).1
    (integrable_condExp (μ := Q) (f := reward) (m := F.filtration s))
    stronglyMeasurable_condExp (EventuallyEq.rfl : Q[reward | F.filtration s] =ᵐ[Q] _)
  have hOn : ∀ᵐ ω ∂Q₀, ∀ n, ω ∈ G n →
      (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 ≤
        Q[reward | F.filtration s] ω :=
    hQ₀Q.ae_le (ae_all_iff.mpr hL)
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le s _ hE))
  have hPr := likelihood_density_pos_ae F.filtration hD (show s ≤ T by linarith) hD₀ hDT
  have hUI := U.integrable_spatial_field hη hf hfI hBf hs hSupU
    (fun ω x => hPosU ω s x ⟨hs, by linarith⟩)
  have hVI := V.integrable_spatial_field hη hf hfI hBf hs hSupV
    (fun ω x => hPosV ω s x ⟨hs, by linarith⟩)
  filter_upwards [hCe, hOn, hE₀, hQ₀Q.ae_le hPr, hQ₀P.ae_le hd, hQ₀P.ae_le hDa,
    hQ₀P.ae_le (hOrd s ⟨le_rfl, by linarith⟩), hQ₀P.ae_le hUI.prod_right_ae,
    hQ₀P.ae_le hVI.prod_right_ae, h₂] with ω hCe hOn he hDpos hdω hgω ho hui hvi h₂ω
  intro hGap hY hR₂
  have hgm : Measurable (fun x => U.field ω s x - V.field ω s x) :=
    (((U.field_predictable.mono F.predictable_le le_rfl).sub
      (V.field_predictable.mono F.predictable_le le_rfl)).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hgapPos : 0 < gap ω := pos_of_mul_pos_right ((hgω he) ▸ hDpos) (hdω he).le
  obtain ⟨hgi, hgR⟩ := rescaled_gap_second_of_normalized he hgm (hui.sub hvi) ho hgapPos hm center h₂ω hR₂
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hgapPos hDpos)
  obtain ⟨j, hj⟩ := exists_nat_ge (M ω)
  let i := max n j
  have hni : (n : ℝ) + 1 ≤ (i : ℝ) + 1 := add_le_add_right (by exact_mod_cast le_max_left n j) _
  have hji : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_max_right n j
  have hb : β i ≤ min (gap ω) (D s ω) := by
    have hinv := inv_anti₀ (show 0 < (n : ℝ) + 1 by positivity) hni
    exact hinv.trans (by simpa only [one_div] using hn.le)
  exact hCe ▸ hOn i ⟨he, hb.trans (min_le_left ..), hb.trans (min_le_right ..),
    hj.trans (hji.trans (by linarith)), hGap, hY, hgi, hgR⟩

end SBM

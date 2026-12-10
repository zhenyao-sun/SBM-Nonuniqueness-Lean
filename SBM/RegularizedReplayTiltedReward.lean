import SBM.RegularizedReplayConditionalReward
import SBM.CriticalRewardBayes

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2000000 in
/-- On a measurable good-start event, the physical entropy reward
bounds the actual terminally tilted conditional log ratio from below. -/
theorem RegularizedReplayState.frozen_tilted_entropy_log_reward
    {η a m A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hm : 0 < m) (center : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 (a + m) → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 (a + m) → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a (a + m), ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {T : ℝ} (hT : a + m ≤ T) {D : ℝ → Ω → ℝ}
    (hD : Martingale D F.filtration P) (hD₀ : ∀ r ω, 0 ≤ D r ω)
    (hDT : (∫ ω, D T ω ∂P) = 1)
    {G : Set Ω} (hG : MeasurableSet[F.filtration a] G)
    {d : Ω → ℝ} (hd : ∀ᵐ ω ∂P, ω ∈ G → 0 < d ω)
    (hDa : ∀ᵐ ω ∂P, ω ∈ G → D a ω = d ω * ∫ x, U.field ω a x - V.field ω a x)
    (hDb : ∀ᵐ ω ∂P, ω ∈ G → D (a + m) ω = d ω * ∫ x, U.field ω (a + m) x - V.field ω (a + m) x)
    {δ δD : ℝ}
    (hδ : 0 < δ) (hδD : 0 < δD)
    (hStart : ∀ ω ∈ G, δ ≤ ∫ x, U.field ω a x - V.field ω a x)
    (hStartD : ∀ ω ∈ G, δD ≤ D a ω)
    {mass₀ z K R Y C B : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 ≤ z) (hK : 1 ≤ K) (hR : 0 < R)
    (hzK : z ≤ Real.exp (-(K / 2)) / K) (hηK : η / Real.sqrt m ≤ (K ^ 5)⁻¹)
    (hMass₀ : ∀ ω ∈ G, (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ ω ∈ G, (∫ x, U.field ω a x - V.field ω a x) / m ≤ z)
    (hY₀ : ∀ ω ∈ G,
      (∫ x, Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt m) ^ 2) *
        V.field ω a x) / m ≤ Y)
    (hMom : ∀ ω ∈ G,
      let g (x : ℝ) := (U.field ω a (center + Real.sqrt m * x) -
        V.field ω a (center + Real.sqrt m * x)) / Real.sqrt m
      Integrable (fun x => x ^ 2 * g x) ∧ (∫ x, x ^ 2 * g x) ≤ R * ∫ x, g x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1)
    (hC : 0 ≤ C) (hΔB : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x))
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    (hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) (hB : K ≤ B) :
    let Q := likelihoodMeasure P (D T)
    let reward (ω : Ω) := max (-B) (min K (Real.log (D (a + m) ω / D a ω)))
    let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * Y) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
    ∀ᵐ ω ∂Q, ω ∈ G →
      (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 ≤
        Q[reward | F.filtration a] ω := by
  intro Q reward c
  have hB₀ : 0 ≤ B := (zero_le_one.trans hK).trans hB
  have hab : a ≤ a + m := le_add_of_nonneg_right hm.le
  have hmR : StronglyMeasurable[F.filtration (a + m)] reward :=
    (measurable_const.max (measurable_const.min (Real.measurable_log.comp
      ((hD.adapted (a + m)).measurable.div ((hD.adapted a).mono (F.filtration.mono hab)).measurable)))).stronglyMeasurable
  have hBound (ω : Ω) : |reward ω| ≤ B := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) ((min_le_left _ _).trans hB)⟩
  refine condExp_likelihoodReward_ge_on_event F.filtration hD hab hT hD₀ hDT hG hδD hStartD
    hmR hB₀ hBound ?_
  intro E hEG hE hEP
  let P₀ := P[|E]
  letI : IsProbabilityMeasure P₀ := cond_isProbabilityMeasure hEP
  let w := E.indicator (fun ω => (∫ x, U.field ω a x - V.field ω a x)⁻¹)
  let Z (ω : Ω) := w ω * ∫ x, U.field ω (a + m) x - V.field ω (a + m) x
  let X (ω : Ω) := E.indicator (fun ω => (D a ω)⁻¹) ω * D (a + m) ω
  have hQP : P₀ ≪ P := cond_absolutelyContinuous
  have hEQ : ∀ᵐ ω ∂P₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  have hE' : ∀ᵐ ω ∂P₀, ω ∈ G := hEQ.mono (fun _ h => hEG h)
  have hX : ∀ᵐ ω ∂P₀, X ω = Z ω ∧ X ω = D (a + m) ω / D a ω := by
    filter_upwards [hEQ, hQP.ae_le hd, hQP.ae_le hDa, hQP.ae_le hDb] with ω he hd' ha' hb'
    have hx : X ω = D (a + m) ω / D a ω := by simp [X, indicator_of_mem he, inv_mul_eq_div]
    refine ⟨hx.trans ?_, hx⟩
    rw [ha' (hEG he), hb' (hEG he), mul_div_mul_left _ _ (hd' (hEG he)).ne']
    simp [Z, w, indicator_of_mem he, div_eq_inv_mul]
  have hQ' : likelihoodMeasure P₀ X = likelihoodMeasure P₀ Z :=
    withDensity_congr_ae (hX.mono fun _ hh => congrArg ENNReal.ofReal hh.1)
  have hXA : likelihoodMeasure P₀ Z ≪ P₀ := withDensity_absolutelyContinuous _ _
  have hZeta := U.frozen_conditional_entropy_log_reward hη ha hm center hf hfI hBf
    V hInitU hInitV hSupU hSupV hPosU hPosV hOrd hE hEP hδ (fun ω hw => hStart ω (hEG hw))
    hmass₀ hz hK hR hzK hηK (hE'.mono hMass₀) (hE'.mono hGap₀) (hE'.mono hY₀) (hE'.mono hMom)
    hφ hφI hφ₀ hφB hC hΔB hcore hsupp
  change _ ≤ ∫ ω, reward ω ∂likelihoodMeasure P₀ X
  rw [hQ']
  refine hZeta.trans (integral_mono_ae ?_ ?_ ?_)
  · have hZme : Measurable Z := by
      have hgap (r : ℝ) : Measurable (fun ω => ∫ x, U.field ω r x - V.field ω r x) := by
        have hu := (U.field_predictable.mono F.predictable_le le_rfl).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
            Measurable (fun p : Ω × ℝ => (p.1, r, p.2)))
        have hv := (V.field_predictable.mono F.predictable_le le_rfl).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
            Measurable (fun p : Ω × ℝ => (p.1, r, p.2)))
        exact ((hu.sub hv).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      exact (((hgap a).inv.indicator (F.filtration.le a _ hE))).mul (hgap (a + m))
    have hZint : Integrable Z P₀ := by
      have hPhys := U.integrable_spatial_field hη hf hfI hBf (ha.trans_le hab) hSupU
        (fun ω x => hPosU ω _ x ⟨ha.trans_le hab, le_rfl⟩)
      have hPhysV := V.integrable_spatial_field hη hf hfI hBf (ha.trans_le hab) hSupV
        (fun ω x => hPosV ω _ x ⟨ha.trans_le hab, le_rfl⟩)
      have hi := integrable_cond_initial_event hEP ((hPhys.sub hPhysV).integral_prod_left)
      refine hi.bdd_mul ?_ ⟨δ⁻¹, ?_⟩
      · have hu := F.measurable_predictable_section U.field_predictable a
        have hv := F.measurable_predictable_section V.field_predictable a
        have hmw : StronglyMeasurable[F.filtration a] w := by
          letI : MeasurableSpace Ω := F.filtration a
          exact ((((hu.sub hv).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.inv.indicator hE)).stronglyMeasurable
        exact (hmw.mono (F.filtration.le a)).aestronglyMeasurable
      · intro ω
        by_cases he : ω ∈ E
        · have hp := hδ.trans_le (hStart ω (hEG he))
          simp only [w, indicator_of_mem he, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
          exact inv_anti₀ hδ (hStart ω (hEG he))
        · simp [w, he, inv_nonneg.mpr hδ.le]
    have hZ₀ : 0 ≤ᵐ[P₀] Z := hX.mono fun ω he => by
      rw [← he.1]
      exact mul_nonneg (indicator_nonneg (fun y _ => inv_nonneg.mpr (hD₀ a y)) ω) (hD₀ (a + m) ω)
    exact (critical_sizeBiased_clip_reward hZme hZint hZ₀ (zero_le_one.trans hK)).1
  · have hFin : IsFiniteMeasure (likelihoodMeasure P₀ Z) := by
      rw [← hQ']
      refine ⟨?_⟩
      rw [likelihoodMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hi := integrable_cond_initial_event hEP (hD.integrable (a + m))
      refine (lintegral_mono (μ := P₀) (f := fun ω => ENNReal.ofReal (X ω))
        (g := fun ω => ENNReal.ofReal (δD⁻¹ * D (a + m) ω)) (fun ω => ?_)).trans_lt ?_
      · apply ENNReal.ofReal_le_ofReal
        by_cases he : ω ∈ E
        · have heq : X ω = (D a ω)⁻¹ * D (a + m) ω := by simp [X, he]
          rw [heq]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hδD (hStartD ω (hEG he))) (hD₀ _ ω)
        · simp [X, he, mul_nonneg (inv_nonneg.mpr hδD.le) (hD₀ (a + m) ω)]
      · exact (hi.const_mul δD⁻¹).lintegral_lt_top
    exact (integrable_const B).mono' (hmR.mono (F.filtration.le _)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hBound ω)
  · filter_upwards [hXA.ae_le hX] with ω he
    change min K (Real.log (Z ω)) ≤ reward ω
    rw [← he.1, he.2]
    exact le_max_right _ _

end SBM

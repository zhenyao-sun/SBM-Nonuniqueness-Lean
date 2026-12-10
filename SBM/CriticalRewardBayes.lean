import SBM.TiltedMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 950000 in
/-- Averaging the terminal-to-initial density ratio under a start event
gives the original-law average of the terminally tilted conditional
expectation on that same event. -/
theorem integral_initialEvent_likelihoodRatio
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (hD₀ : ∀ r ω, 0 ≤ D r ω) (hDT : (∫ ω, D T ω ∂P) = 1)
    {E : Set Ω} (hE : MeasurableSet[F s] E) {δ : ℝ} (hδ : 0 < δ)
    (hStart : ∀ ω ∈ E, δ ≤ D s ω)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[F t] Z) {B : ℝ}
    (hZB : ∀ ω, |Z ω| ≤ B)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[F s] Y)
    (hYZ : (likelihoodMeasure P (D T))[Z | F s] =ᵐ[likelihoodMeasure P (D T)] Y) :
    let w := E.indicator (fun ω => (D s ω)⁻¹)
    (∫ ω, Z ω ∂likelihoodMeasure P[|E] (fun ω => w ω * D t ω)) =
      (P E).toReal⁻¹ * ∫ ω in E, Y ω ∂P := by
  intro w
  let Q := likelihoodMeasure P (D T)
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  have hw : StronglyMeasurable[F s] w := ((hD.adapted s).measurable.inv.indicator hE).stronglyMeasurable
  have hwB (ω : Ω) : |w ω| ≤ δ⁻¹ := by
    by_cases hω : ω ∈ E
    · rw [show w ω = (D s ω)⁻¹ from indicator_of_mem hω _,
        abs_of_nonneg (inv_nonneg.mpr (hD₀ s ω))]
      exact inv_anti₀ hδ (hStart ω hω)
    · rw [show w ω = 0 from indicator_of_notMem hω _, abs_zero]
      exact inv_nonneg.mpr hδ.le
  have hw₀ (ω : Ω) : 0 ≤ w ω :=
    indicator_nonneg (fun y _ => inv_nonneg.mpr (hD₀ s y)) ω
  have hZm : Measurable Z := (hZ.mono (F.le t)).measurable
  have hwm : Measurable w := (hw.mono (F.le s)).measurable
  have hZi : Integrable Z Q :=
    (integrable_const B).mono' hZm.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hZB ω)
  have hYi : Integrable Y Q := integrable_condExp.congr hYZ
  have hwmul (X : Ω → ℝ) (hXi : Integrable X Q) : Integrable (w * X) Q :=
    hXi.bdd_mul hwm.aestronglyMeasurable ⟨δ⁻¹, fun ω => by simpa only [Real.norm_eq_abs] using hwB ω⟩
  have hL : Measurable (D T) := ((hD.adapted T).mono (F.le T)).measurable
  have hZY : (∫ ω, (w * Z) ω ∂Q) = ∫ ω, (w * Y) ω ∂Q := by
    have he := condExp_mul_of_stronglyMeasurable_left hw (hwmul Z hZi) hZi
    calc
      _ = ∫ ω, Q[w * Z | F s] ω ∂Q := (integral_condExp (F.le s)).symm
      _ = _ := by
        apply integral_congr_ae
        refine he.trans ?_
        exact hYZ.mono fun ω hω => congrArg (fun x : ℝ => w ω * x) hω
  have hWeighted₁ : Integrable (D T * (w * Z)) P :=
    ((hD.integrable T).const_mul (δ⁻¹ * B)).mono'
      (hL.mul (hwm.mul hZm)).aestronglyMeasurable (ae_of_all _ fun ω => by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (hD₀ T ω), mul_comm (δ⁻¹ * B)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hwB ω) (hZB ω) (abs_nonneg _) (inv_nonneg.mpr hδ.le)) (hD₀ T ω))
  have hWeighted₂ : Integrable (D T * (w * Y)) P := by
    have hInt : Integrable (w * Y)
        (P.withDensity (fun ω => ENNReal.ofReal (D T ω))) := hwmul Y hYi
    let f (ω : Ω) := ENNReal.ofReal (D T ω)
    have hf : Measurable f := hL.ennreal_ofReal
    have hfTop : ∀ᵐ ω ∂P, f ω < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have he : Integrable (fun ω => (f ω).toReal • (w * Y) ω) P :=
      (integrable_withDensity_iff_integrable_smul' hf hfTop (g := w * Y)).mp hInt
    convert he using 1
    funext ω
    change D T ω * (w ω * Y ω) = (f ω).toReal * (w ω * Y ω)
    rw [show (f ω).toReal = D T ω from ENNReal.toReal_ofReal (hD₀ T ω)]
  have ht := setIntegral_likelihoodMeasure F t hL (hD.integrable T) (hD₀ T)
    ((hw.mono (F.mono hst)).mul hZ) hWeighted₁ (hD.condExp_ae_eq htT).symm
    (MeasurableSet.univ : MeasurableSet[F t] univ)
  have hs := setIntegral_likelihoodMeasure F s hL (hD.integrable T) (hD₀ T)
    (hw.mul hY) hWeighted₂ (hD.condExp_ae_eq (hst.trans htT)).symm
    (MeasurableSet.univ : MeasurableSet[F s] univ)
  simp only [Measure.restrict_univ] at ht hs
  have hE' : MeasurableSet E := F.le s E hE
  have hProd (ω : Ω) : D s ω * (w ω * Y ω) = E.indicator Y ω := by
    by_cases hω : ω ∈ E
    · rw [show w ω = (D s ω)⁻¹ from indicator_of_mem hω _, indicator_of_mem hω, ← mul_assoc,
        mul_inv_cancel₀ (hδ.trans_le (hStart ω hω)).ne', one_mul]
    · rw [show w ω = 0 from indicator_of_notMem hω _, indicator_of_notMem hω, zero_mul, mul_zero]
  rw [likelihoodMeasure, integral_withDensity_eq_integral_toReal_smul
    (hwm.mul ((hD.adapted t).mono (F.le t)).measurable).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (hw₀ _) (hD₀ t _)), smul_eq_mul,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
  congr 1
  rw [← integral_indicator hE']
  calc
    _ = ∫ ω, D t ω * (w * Z) ω ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        by_cases hω : ω ∈ E <;> simp [w, hω, mul_comm, mul_left_comm]
    _ = ∫ ω, (w * Z) ω ∂Q := ht.symm
    _ = ∫ ω, (w * Y) ω ∂Q := hZY
    _ = ∫ ω, D s ω * (w * Y) ω ∂P := hs
    _ = ∫ ω, E.indicator Y ω ∂P := integral_congr_ae (ae_of_all _ hProd)
    _ = _ := integral_indicator hE'


set_option maxHeartbeats 1150000 in
/-- A uniform likelihood-ratio reward on every positive start subevent
gives the corresponding conditional lower bound under terminal size bias. -/
theorem condExp_likelihoodReward_ge_on_event
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (hD₀ : ∀ r ω, 0 ≤ D r ω) (hDT : (∫ ω, D T ω ∂P) = 1)
    {G : Set Ω} (hG : MeasurableSet[F s] G) {δ : ℝ} (hδ : 0 < δ)
    (hStart : ∀ ω ∈ G, δ ≤ D s ω)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[F t] Z) {B L : ℝ} (hB : 0 ≤ B)
    (hZB : ∀ ω, |Z ω| ≤ B)
    (hReward : ∀ E ⊆ G, MeasurableSet[F s] E → P E ≠ 0 →
      L ≤ ∫ ω, Z ω ∂likelihoodMeasure P[|E] (fun ω => E.indicator (fun ω => (D s ω)⁻¹) ω * D t ω)) :
    let Q := likelihoodMeasure P (D T)
    ∀ᵐ ω ∂Q, ω ∈ G → L ≤ Q[Z | F s] ω := by
  intro Q
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  let U := Q[Z | F s]
  let Y (ω : Ω) := max (-B) (min B (U ω))
  have hUi : Integrable U Q := integrable_condExp
  have hUm : StronglyMeasurable[F s] U := stronglyMeasurable_condExp
  have hYm : StronglyMeasurable[F s] Y :=
    (measurable_const.max (measurable_const.min hUm.measurable)).stronglyMeasurable
  have hZi : Integrable Z Q := (integrable_const B).mono' (hZ.mono (F.le t)).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hZB ω)
  have hUlo : (fun _ : Ω => -B) ≤ᵐ[Q] U := by
    have he := condExp_mono (m := F s) (integrable_const (-B)) hZi (ae_of_all Q (fun ω => (abs_le.mp (hZB ω)).1))
    rwa [condExp_const (F.le s)] at he
  have hUhi : U ≤ᵐ[Q] (fun _ : Ω => B) := by
    have he := condExp_mono (m := F s) hZi (integrable_const B) (ae_of_all Q (fun ω => (abs_le.mp (hZB ω)).2))
    rwa [condExp_const (F.le s)] at he
  have hUY : U =ᵐ[Q] Y := by
    filter_upwards [hUlo, hUhi] with ω hlo hhi
    change U ω = max (-B) (min B (U ω))
    rw [min_eq_right hhi, max_eq_right hlo]
  have hYi : Integrable Y P := (integrable_const B).mono'
    (hYm.mono (F.le s)).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  let E := G ∩ {ω | Y ω < L}
  have hE : MeasurableSet[F s] E := hG.inter (measurableSet_lt hYm.measurable measurable_const)
  have hE' := F.le s E hE
  have hEG : E ⊆ G := inter_subset_left
  have hEP : P E = 0 := by
    by_contra hp
    have he := integral_initialEvent_likelihoodRatio F hD hst htT hD₀ hDT hE hδ
      (fun ω hω => hStart ω (hEG hω)) hZ hZB hYm hUY
    have hl := (hReward E hEG hE hp).trans_eq he
    have hP : 0 < (P E).toReal := ENNReal.toReal_pos hp (measure_ne_top P E)
    rw [inv_mul_eq_div, le_div_iff₀ hP, mul_comm L] at hl
    have hInt : IntegrableOn (fun ω => L - Y ω) E P := (integrable_const L).sub hYi.integrableOn
    have hPos : ∀ᵐ ω ∂P.restrict E, 0 ≤ L - Y ω :=
      (ae_restrict_mem hE').mono (fun ω hw => sub_nonneg.mpr hw.2.le)
    have hSupport : Function.support (fun ω => L - Y ω) ∩ E = E := by
      ext ω
      exact ⟨fun h => h.2, fun h => ⟨sub_ne_zero.mpr h.2.ne', h⟩⟩
    have hneg := (setIntegral_pos_iff_support_of_nonneg_ae hPos hInt).2
      (by rw [hSupport]; exact bot_lt_iff_ne_bot.mpr hp)
    rw [integral_sub (integrable_const L) hYi.integrableOn, setIntegral_const, smul_eq_mul] at hneg
    exact (not_lt_of_ge hl) (sub_pos.mp hneg)
  have hEQ : Q E = 0 := (withDensity_absolutelyContinuous _ _) hEP
  have hae : ∀ᵐ ω ∂Q, ω ∉ E := ae_iff.mpr (by simpa only [not_not] using hEQ)
  filter_upwards [hae, hUY] with ω hω he hGω
  change L ≤ U ω
  rw [he]
  exact le_of_not_gt (fun hlt => hω ⟨hGω, hlt⟩)

end SBM

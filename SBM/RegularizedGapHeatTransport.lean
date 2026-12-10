import SBM.RegularizedGapLikelihood

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F} {η : ℝ}

omit [IsProbabilityMeasure P] in
private theorem integrable_spatialTest_mul {u : Ω × ℝ → ℝ}
    (hu : Integrable u (P.prod volume)) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    Integrable (fun p : Ω × ℝ => φ p.2 * u p) (P.prod volume) := by
  refine (hu.norm.const_mul B).mono'
    ((hφ.comp measurable_snd).aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  exact ae_of_all _ fun p => by
    rw [norm_mul, Real.norm_eq_abs (φ p.2)]
    exact mul_le_mul_of_nonneg_right (hB p.2) (norm_nonneg _)

private theorem abs_integral_spatialTest_le {f φ : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    |∫ x, φ x * f x| ≤ B * ∫ x, f x := by
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hf.const_mul B) (ae_of_all _ fun x => ?_)
  change |φ x * f x| ≤ B * f x
  rw [abs_mul, abs_of_nonneg (hf₀ x)]
  exact mul_le_mul_of_nonneg_right (hB x) (hf₀ x)

/-- Given an ordered nonnegative unforced regularized pair, its
normalized gap transports bounded spatial tests by the free heat
semigroup under the terminal gap likelihood. -/
theorem RegularizedReplayState.gap_likelihood_condExp_heat
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (V : RegularizedReplayState W η (BoundedPredictableField.freeHeat g hg hBg))
    (hU : U.control = fun _ _ _ => 0) (hV : V.control = fun _ _ _ => 0)
    (hfi : Integrable f) (hgi : Integrable g) (hη : 0 ≤ η)
    (hV₀ : ∀ ω t x, 0 ≤ V.field ω t x)
    (hOrder : ∀ ω t x, V.field ω t x ≤ U.field ω t x)
    {z : ℝ} (hz : 0 < z) (hzEq : z = (∫ x, f x) - ∫ x, g x)
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t ≤ T)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    let D := regularizedGapLikelihood U.field V.field z
    let Q := likelihoodMeasure P (D T)
    let Z := fun ω r x => U.field ω r x - V.field ω r x
    Q[(fun ω => (∫ x, φ x * Z ω t x) / ∫ x, Z ω t x) | F.filtration s] =ᵐ[Q]
      fun ω => (∫ x, heatFlow φ (t - s) x * Z ω s x) / ∫ x, Z ω s x := by
  let D := regularizedGapLikelihood U.field V.field z
  let Q := likelihoodMeasure P (D T)
  let Z := fun ω r x => U.field ω r x - V.field ω r x
  let X (ω : Ω) := (∫ x, φ x * Z ω t x) / z
  let Y (ω : Ω) := (∫ x, heatFlow φ (t - s) x * Z ω s x) / z
  let ψ := heatFlow φ (t - s)
  have hPos (ω : Ω) (r x : ℝ) : 0 ≤ U.field ω r x := (hV₀ ω r x).trans (hOrder ω r x)
  have hψ : Measurable ψ :=
    (measurable_heatFlow_pair hφ).comp (measurable_const.prodMk measurable_id)
  have hBψ : ∀ x, |ψ x| ≤ B := abs_heatFlow_le hφ hB _
  obtain ⟨hD, hD₀, hMean, hDgap⟩ := U.gap_likelihood_martingale hf hg hBf hBg V hU hV
    hfi hgi hη hV₀ hOrder hz hzEq
  have hUp (r : ℝ) (hr : 0 < r) :
      Integrable (fun p : Ω × ℝ => U.field p.1 r p.2) (P.prod volume) :=
    U.integrable_unforced_spatial_field hf hBf hU hfi hr (fun ω x => hPos ω r x)
  have hVp (r : ℝ) (hr : 0 < r) :
      Integrable (fun p : Ω × ℝ => V.field p.1 r p.2) (P.prod volume) :=
    V.integrable_unforced_spatial_field hg hBg hV hgi hr (fun ω x => hV₀ ω r x)
  have hPairMeas (r : ℝ) {w : ℝ → ℝ} (hw : Measurable w) :
      StronglyMeasurable[F.filtration r] (fun ω => (∫ x, w x * Z ω r x) / z) := by
    have hUa := F.measurable_predictable_section U.field_predictable r
    have hVa := F.measurable_predictable_section V.field_predictable r
    letI : MeasurableSpace Ω := F.filtration r
    have hwZ : Measurable (fun p : Ω × ℝ => w p.2 * Z p.1 r p.2) :=
      (hw.comp measurable_snd).mul (hUa.sub hVa)
    exact ((hwZ.stronglyMeasurable.integral_prod_right').measurable.div_const z).stronglyMeasurable
  have hPairBound (r : ℝ) (hr : 0 < r) {w : ℝ → ℝ}
      (hwB : ∀ x, |w x| ≤ B) : ∀ᵐ ω ∂P, |(∫ x, w x * Z ω r x) / z| ≤ B * D r ω := by
    filter_upwards [(hUp r hr).prod_right_ae, (hVp r hr).prod_right_ae, hDgap r hr]
      with ω hUi hVi hE
    change D r ω = (∫ x, Z ω r x) / z at hE
    rw [abs_div, abs_of_pos hz, hE, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (abs_integral_spatialTest_le (hUi.sub hVi) (fun x => sub_nonneg.mpr (hOrder ω r x)) hwB)
      hz.le
  have ht := hs.trans hst
  have hUlaw := U.condExp_unforced_spatial_test hf hBf hU hfi hη hs hst hPos hφ hB
  have hVlaw := V.condExp_unforced_spatial_test hg hBg hV hgi hη hs hst hV₀ hφ hB
  have hPairDiff (r : ℝ) (hr : 0 < r) {w : ℝ → ℝ} (hw : Measurable w)
      (hwB : ∀ x, |w x| ≤ B) :
      (fun ω => ∫ x, w x * Z ω r x) =ᵐ[P]
        (fun ω => ∫ x, w x * U.field ω r x) - fun ω => ∫ x, w x * V.field ω r x := by
    filter_upwards [(integrable_spatialTest_mul (hUp r hr) hw hwB).prod_right_ae,
      (integrable_spatialTest_mul (hVp r hr) hw hwB).prod_right_ae] with ω hUi hVi
    change (∫ x, w x * (U.field ω r x - V.field ω r x)) = _
    simp_rw [mul_sub]
    exact integral_sub hUi hVi
  have hXY : P[X | F.filtration s] =ᵐ[P] Y := by
    have hc := condExp_smul (μ := P) z⁻¹ (fun ω => ∫ x, φ x * Z ω t x) (F.filtration s)
    have hTest := (condExp_congr_ae (hPairDiff t ht hφ hB)).trans
      (condExp_sub (integrable_spatialTest_mul (hUp t ht) hφ hB).integral_prod_left
        (integrable_spatialTest_mul (hVp t ht) hφ hB).integral_prod_left (F.filtration s))
    have hRight := hPairDiff s hs hψ hBψ
    filter_upwards [hc, hTest, hUlaw, hVlaw, hRight] with ω hcω htestω huω hvω hrω
    have hEq : X = z⁻¹ • fun ω => ∫ x, φ x * Z ω t x := by
      funext ω
      simp only [X, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
    rw [hEq, hcω, Pi.smul_apply, htestω, Pi.sub_apply, huω, hvω]
    simp only [Y, ψ, hrω, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
  have hTransport := condExp_likelihoodMeasure_ratio_ae F.filtration hD hst.le htT hD₀
    (hMean T (ht.le.trans htT)) (hPairMeas t hφ) (hPairMeas s hψ)
    ((abs_nonneg (φ 0)).trans (hB 0)) (hPairBound t ht hB) (hPairBound s hs hBψ) hXY
  have hAC : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hConvert (r : ℝ) (hr : 0 < r) (w : ℝ → ℝ) :
      (fun ω => ((∫ x, w x * Z ω r x) / z) / D r ω) =ᵐ[Q]
        fun ω => (∫ x, w x * Z ω r x) / ∫ x, Z ω r x := by
    filter_upwards [(hDgap r hr).filter_mono hAC.ae_le] with ω hw
    change D r ω = (∫ x, Z ω r x) / z at hw
    rw [hw, div_div_div_cancel_right₀ hz.ne']
  exact (condExp_congr_ae (hConvert t ht φ).symm).trans
    (hTransport.trans (hConvert s hs ψ))

end SBM

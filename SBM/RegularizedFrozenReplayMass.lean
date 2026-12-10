import SBM.RegularizedFrozenReplayTransport

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open private testedDriftConvolution_integrable_eq_kernel from SBM.TestedDriftConvolution

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The heat Duhamel map sends an integrable predictable source to an
integrable spatial field in the sample-space product at each fixed time. -/
theorem integrable_and_norm_driftConvolution_spatial {b : Field Ω} {t : ℝ}
    (hb : Measurable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity)) :
    Integrable (fun z : Ω × ℝ => driftConvolution b z.1 t z.2) (P.prod volume) ∧
      (∫ z : Ω × ℝ, |driftConvolution b z.1 t z.2| ∂P.prod volume) ≤
        ∫ z : Ω × SpaceTime, |b z.1 z.2.1 z.2.2| ∂P.prod intensity := by
  let d (z : Ω × ℝ) := driftConvolution b z.1 t z.2
  have hd : Measurable d := by
    let K (z : (Ω × ℝ) × SpaceTime) := convolutionKernel t z.1.2 z.2 * b z.1.1 z.2.1 z.2.2
    have hk : Measurable (fun z : (Ω × ℝ) × SpaceTime => convolutionKernel t z.1.2 z.2) := by
      have hm : Measurable (fun z : (Ω × ℝ) × SpaceTime => (t - z.2.1, z.1.2 - z.2.2)) := by fun_prop
      exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd.fst).inter
        (measurableSet_lt measurable_snd.fst measurable_const))
        (measurable_heatKernel_parameters.comp hm) measurable_const
    have hK : Measurable K := hk.mul (hb.comp (measurable_fst.fst.prodMk measurable_snd))
    exact hK.stronglyMeasurable.integral_prod_right'.measurable
  have hPath : ∀ᵐ ω ∂P, Integrable (fun x => d (ω, x)) ∧
      (∫ x, ‖d (ω, x)‖) ≤ ∫ p, |b ω p.1 p.2| ∂intensity := by
    filter_upwards [hI.prod_right_ae] with ω hω
    have hbm := hb.comp ((measurable_const (a := ω)).prodMk measurable_id)
    have hOne : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1 := fun _ => abs_one.le
    obtain ⟨_, hi⟩ := testedDriftConvolution_integrable_eq_kernel
      (φ := fun _ => 1) measurable_const hOne t hbm.abs hω.abs
    have hDi : Integrable (fun x => d (ω, x)) := by
      simpa only [one_mul] using integrable_testedDriftConvolution measurable_const hOne t hbm hω
    have hdAbs : Integrable (fun x => driftConvolution (fun ω r x => |b ω r x|) ω t x) := by
      simpa only [one_mul] using integrable_testedDriftConvolution measurable_const hOne t hbm.abs hω.abs
    refine ⟨hDi, (integral_mono hDi.norm hdAbs fun x => ?_).trans ?_⟩
    · simpa only [d, driftConvolution, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (convolutionKernel_nonneg t x _)] using
        norm_integral_le_integral_norm (μ := intensity) (fun p : SpaceTime => convolutionKernel t x p * b ω p.1 p.2)
    · simp only [one_mul] at hi
      rw [show (∫ x, driftConvolution (fun ω r x => |b ω r x|) ω t x) =
        ∫ p, testedHeatKernel (fun _ => 1) t p * |b ω p.1 p.2| ∂intensity from hi]
      have hTest (p : SpaceTime) : testedHeatKernel (fun _ => 1) t p ≤ 1 := by
        by_cases hp : 0 < p.1 ∧ p.1 < t
        · simp [testedHeatKernel, hp, heatFlow, sub_pos.mpr hp.2, integral_heatKernel_sub (sub_pos.mpr hp.2)]
        · simp [testedHeatKernel, hp]
      have hTest₀ (p : SpaceTime) : 0 ≤ testedHeatKernel (fun _ => 1) t p := by
        by_cases hp : 0 < p.1 ∧ p.1 < t
        · simp [testedHeatKernel, hp, heatFlow, sub_pos.mpr hp.2, integral_heatKernel_sub (sub_pos.mpr hp.2)]
        · simp [testedHeatKernel, hp]
      have hm := (measurable_testedHeatKernel (measurable_const (a := (1 : ℝ))) t).mul hbm.abs
      have hDom (p : SpaceTime) : testedHeatKernel (fun _ => 1) t p * |b ω p.1 p.2| ≤ |b ω p.1 p.2| :=
        mul_le_of_le_one_left (abs_nonneg _) (hTest p)
      have hi := hω.abs.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (hTest₀ p) (abs_nonneg _))]
        exact hDom p)
      exact integral_mono hi hω.abs hDom
  have hDi : Integrable d (P.prod volume) := by
    refine (integrable_prod_iff hd.aestronglyMeasurable).2 ⟨hPath.mono fun _ h => h.1, ?_⟩
    apply hI.norm.integral_prod_left.mono' hd.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hPath] with ω hω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hω.2
  refine ⟨hDi, ?_⟩
  rw [integral_prod _ hDi.abs, integral_prod _ hI.abs]
  exact integral_mono_ae hDi.abs.integral_prod_left hI.abs.integral_prod_left
    (hPath.mono fun _ h => by simpa only [Real.norm_eq_abs] using h.2)

/-- Fixed-time spatial integrability of the heat Duhamel term. -/
theorem integrable_driftConvolution_spatial {b : Field Ω} {t : ℝ}
    (hb : Measurable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity)) :
    Integrable (fun z : Ω × ℝ => driftConvolution b z.1 t z.2) (P.prod volume) :=
  (integrable_and_norm_driftConvolution_spatial hb hI).1

/-- A nonnegative replay field from integrable initial data has
integrable mass at each positive time, even with its earlier signed
forcing retained. The source is only required to be integrable and to
satisfy the already established replay moment bounds. -/
theorem RegularizedReplayState.integrable_and_integral_spatial_field
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {t T A : ℝ} (ht : 0 < t)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω x, 0 ≤ U.field ω t x) :
    Integrable (fun p : Ω × ℝ => U.field p.1 t p.2) (P.prod volume) ∧
      (∫ p : Ω × ℝ, U.field p.1 t p.2 ∂P.prod volume) ≤
        (∫ x, f x) + ∫ z : Ω × SpaceTime, |U.source z.1 z.2.1 z.2.2| ∂noiseProductMeasure P := by
  let b := U.source
  let d := driftConvolution b
  have hb := predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable
  have hbM := hb.mono F.predictable_le le_rfl
  have hu : Measurable (fun p : Ω × ℝ => U.field p.1 t p.2) :=
    (U.field_predictable.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  obtain ⟨hSrc, _⟩ := U.integrableSource_of_support hη hSupp
  obtain ⟨hDi, hBound⟩ := integrable_and_norm_driftConvolution_spatial hbM hSrc (t := t)
  have hDen : Integrable (fun x => heatFlow f t x + ∫ ω, d ω t x ∂P) :=
    (integrable_heatFlow_L1 hfI t).add hDi.integral_prod_right
  obtain ⟨_, _, hU⟩ := U.moments t
  have hUi (x : ℝ) : Integrable (fun ω => U.field ω t x) P := by
    have hm := hu.comp ((measurable_id).prodMk (measurable_const (a := x)))
    exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (hU (t, x) le_rfl).1).integrable
      (by norm_num)
  have hMean : ∀ᵐ x ∂(volume : Measure ℝ), (∫ ω, U.field ω t x ∂P) =
      heatFlow f t x + ∫ ω, d ω t x ∂P := by
    filter_upwards [hDi.prod_left_ae] with x hdx
    obtain ⟨g, _, he⟩ := U.mild t ht x
    have he' : (fun ω => U.field ω t x) =ᵐ[P] fun ω =>
        heatFlow f t x + W.walshIntegral.integral g ω + d ω t x := by
      simpa [BoundedPredictableField.freeHeat, ht.le, d, b] using he
    have hi := (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
    have hConst : Integrable (fun _ : Ω => heatFlow f t x) P := integrable_const _
    have hPlus : Integrable (fun ω => heatFlow f t x + W.walshIntegral.integral g ω) P := hConst.add hi
    rw [integral_congr_ae he', integral_add hPlus hdx, integral_add hConst hi,
      W.integral_walshIntegral_eq_zero,
      integral_const, measureReal_univ_eq_one, one_smul, add_zero]
  have hUiProd : Integrable (fun p : Ω × ℝ => U.field p.1 t p.2) (P.prod volume) := by
    refine (integrable_prod_iff' hu.aestronglyMeasurable).2 ⟨ae_of_all _ hUi, ?_⟩
    simp only [Real.norm_of_nonneg (hPos _ _)]
    exact hDen.congr (hMean.mono fun _ hx => hx.symm)
  refine ⟨hUiProd, ?_⟩
  rw [integral_prod_symm _ hUiProd, integral_congr_ae hMean,
    integral_add (integrable_heatFlow_L1 hfI t) hDi.integral_prod_right, integral_heatFlow_eq hfI t,
    ← integral_prod_symm _ hDi]
  exact add_le_add_left ((integral_mono hDi hDi.abs fun _ => le_abs_self _).trans hBound) _

/-- Fixed-time integrability of a nonnegative replay field with previous
integrable forcing. -/
theorem RegularizedReplayState.integrable_spatial_field
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {t T A : ℝ} (ht : 0 < t)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω x, 0 ≤ U.field ω t x) :
    Integrable (fun p : Ω × ℝ => U.field p.1 t p.2) (P.prod volume) :=
  (U.integrable_and_integral_spatial_field hη hf hfI hBf ht hSupp hPos).1

/-- The frozen replay mass is conditionally conserved, even when the
conditioning field is random and contains earlier source contributions. -/
theorem RegularizedReplayState.condExp_spatial_mass_after_freeze
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a s t A : ℝ} (hs : 0 < s) (has : a ≤ s) (hst : s < t)
    (hControl : ∀ ω r x, a < r → U.control ω r x = 0)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 t ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPosS : ∀ ω x, 0 ≤ U.field ω s x) (hPosT : ∀ ω x, 0 ≤ U.field ω t x) :
    P[(fun ω => ∫ x, U.field ω t x) | F.filtration s] =ᵐ[P] fun ω => ∫ x, U.field ω s x := by
  have hMass := condExp_spatialTest_of_heat F.filtration s
    (U.integrable_spatial_field hη hf hfI hBf (hs.trans hst) hSupp hPosT)
    (U.integrable_spatial_field hη hf hfI hBf hs hSupp hPosS)
    (F.measurable_predictable_section U.field_predictable s) (fun p => hPosS p.1 p.2)
    (sub_pos.mpr hst)
    (U.condExp_heatFlow_after_freeze hη hf hBf hs has hst hControl hSupp)
    (φ := fun _ => 1) measurable_const (fun _ => abs_one.le)
  have hone (x : ℝ) : heatFlow (fun _ => (1 : ℝ)) (t - s) x = 1 := by
    simp [heatFlow, sub_pos.mpr hst, integral_heatKernel_sub (sub_pos.mpr hst)]
  simpa only [one_mul, hone] using hMass

end SBM

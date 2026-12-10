import SBM.RegularizedFrozenEntropy
import SBM.CriticalNormalizedGapRates
import SBM.CriticalGapEntropyBracket

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2400000 in
/-- The actual unit-slab bracket entropy for a frozen ordered pair.
The density is its total gap divided by the initial gap mass. -/
theorem PrescribedRegularizedMildOn.frozen_normalized_bracket_entropy
    {η a : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η (a + 1) f b u)
    (V : PrescribedRegularizedMildOn W η (a + 1) f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hSrcB : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hSrcC : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => c ω p.1 p.2) intensity)
    (hFreezeB : ∀ ω r x, a < r → b ω r x = 0)
    (hFreezeC : ∀ ω r x, a < r → c ω r x = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ))) {D C : ℝ}
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1) (hD : ∀ x, |deriv φ x| ≤ D)
    (hC : 0 ≤ C) (hΔB : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x))
    (hOrder : ∀ t ∈ Icc a (a + 1), ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a (a + 1), ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L M : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a 1) (monotone_frozenSlabTime a 1)) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc (0 : ℝ) 1, L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    (hLi : Integrable (uncurry L) ((volume.restrict (Ioc (0 : ℝ) 1)).prod P))
    (hML : Martingale M (reindexFiltration F.filtration (frozenSlabTime a 1)
      (monotone_frozenSlabTime a 1)) P)
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    {mass₀ z K : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P, L 0 ω ≤ mass₀)
    (hz : 0 < z) (hK : 0 ≤ K)
    (hM₀ : M 0 =ᵐ[P] fun _ => 1)
    (hGap : ∀ t ∈ Icc (0 : ℝ) 1, M t =ᵐ[P] fun ω => (∫ x, u ω (a + t) x - v ω (a + t) x) / z) :
    let p (r : ℝ) (ω : Ω) := (∫ x, φ x * (u ω (a + r) x - v ω (a + r) x)) / z
    let α (r : ℝ) (ω : Ω) := (∫ x, φ x ^ 2 *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x)) ^ 2) / z ^ 2
    let B := ∫ ω, M 1 ω * min K (Real.log (max 1 (M 1 ω))) ∂P
    (∫⁻ w, ENNReal.ofReal
        (if 0 < p w.1 w.2 ∧ p w.1 w.2 < Real.exp K then α w.1 w.2 / p w.1 w.2 else 0)
      ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod P) ≤
      ENNReal.ofReal (2 * (4 + B + (C / 2) * (10 + B))) := by
  intro p α B
  let μ := (volume.restrict (Ioc (0 : ℝ) 1)).prod P
  let d (r : ℝ) (ω : Ω) := (∫ x, deriv (deriv φ) x * (u ω (a + r) x - v ω (a + r) x)) / (2 * z)
  let ψ := deriv (deriv φ)
  have hψ : Measurable ψ := (contDiff_one_iff_deriv.mp
    (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
  have hφm := hφ.continuous.measurable
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have ht : Measurable (fun w : (ℝ × Ω) × ℝ => (w.1.2, a + w.1.1, w.2)) :=
    measurable_fst.snd.prodMk ((measurable_const.add measurable_fst.fst).prodMk measurable_snd)
  have hu := (U.predictable.mono F.predictable_le le_rfl).comp ht
  have hv := (V.predictable.mono F.predictable_le le_rfl).comp ht
  have hpm : Measurable (uncurry p) :=
    (((hφm.comp measurable_snd).mul (hu.sub hv)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable.div_const _
  have hdm : Measurable (uncurry d) :=
    (((hψ.comp measurable_snd).mul (hu.sub hv)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable.div_const _
  have hαm : Measurable (uncurry α) :=
    (((hφm.comp measurable_snd).pow_const 2).mul (((hσ.comp hu).sub (hσ.comp hv)).pow_const 2))
      |>.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable.div_const _
  let N (r : ℝ) (ω : Ω) := (∫ x, u ω (a + r) x - v ω (a + r) x) / z
  have hNm : Measurable (uncurry N) :=
    ((hu.sub hv).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _
  have hLm : Measurable (uncurry L) := measurable_uncurry_of_continuous_of_measurable hLc
    (fun r => (hL r).measurable.mono (F.filtration.le _) le_rfl)
  have hAdd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : a + r ∈ Icc a (a + 1) :=
    ⟨le_add_of_nonneg_right hr.1, add_le_add_left hr.2 _⟩
  have hCap (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ∀ᵐ ω ∂P,
      (0 ≤ p r ω ∧ p r ω ≤ N r ω) ∧ (0 ≤ α r ω ∧ α r ω ≤ L r ω / z ^ 2) ∧
      (|d r ω| ≤ C / 2 * Real.sqrt (p r ω * N r ω) ∧ |d r ω| ≤ C / (2 * z) * L r ω) := by
    filter_upwards [hOrder _ (hAdd r hr), hSpatial _ (hAdd r hr), hMass r hr] with ω ho hi hl
    have hu' : Measurable (u ω (a + r)) :=
      (U.predictable.mono F.predictable_le le_rfl).comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))
    have hv' : Measurable (v ω (a + r)) :=
      (V.predictable.mono F.predictable_le le_rfl).comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))
    obtain ⟨h₀, h₁, hα₀, hα₁, hd⟩ := critical_normalized_gap_rates hi.1 hi.2 hu' hv' hφm hψ
      ho hφ₀ hφB hη hz hC hΔB
    have hNL : N r ω ≤ L r ω / z := by
      rw [hl]
      exact div_le_div_of_nonneg_right
        (integral_mono (hi.1.sub hi.2) hi.1 (fun x => sub_le_self _ (ho x).1)) hz.le
    have hN₀ : 0 ≤ N r ω := h₀.trans h₁
    have hs : Real.sqrt (p r ω * N r ω) ≤ L r ω / z := by
      calc
        _ ≤ Real.sqrt (N r ω ^ 2) := Real.sqrt_le_sqrt (by
          rw [pow_two]; exact mul_le_mul_of_nonneg_right h₁ hN₀)
        _ = N r ω := Real.sqrt_sq hN₀
        _ ≤ _ := hNL
    have hαL : α r ω ≤ L r ω / z ^ 2 := by
      exact hα₁.trans (by rw [pow_two, ← div_div]; exact div_le_div_of_nonneg_right hNL hz.le)
    exact ⟨⟨h₀, h₁⟩, ⟨hα₀, hαL⟩, hd,
      (hd.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq (by field_simp)⟩
  have hCapProd : ∀ᵐ w ∂μ, (0 ≤ p w.1 w.2 ∧ p w.1 w.2 ≤ N w.1 w.2) ∧
      (0 ≤ α w.1 w.2 ∧ α w.1 w.2 ≤ L w.1 w.2 / z ^ 2) ∧
      (|d w.1 w.2| ≤ C / 2 * Real.sqrt (p w.1 w.2 * N w.1 w.2) ∧
        |d w.1 w.2| ≤ C / (2 * z) * L w.1 w.2) := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact ((measurableSet_le measurable_const hpm).inter (measurableSet_le hpm hNm)).inter
        (((measurableSet_le measurable_const hαm).inter (measurableSet_le hαm (hLm.div_const _))).inter
          ((measurableSet_le hdm.abs (((hpm.mul hNm).sqrt).const_mul _)).inter
            (measurableSet_le hdm.abs (hLm.const_mul _))))
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
      exact hCap r (Ioc_subset_Icc_self hr)
  have hdi : Integrable (uncurry d) μ :=
    (hLi.const_mul (C / (2 * z))).mono' hdm.aestronglyMeasurable
      (hCapProd.mono fun w hw => (Real.norm_eq_abs _).trans_le hw.2.2.2)
  have hαi : Integrable (uncurry α) μ :=
    (hLi.div_const (z ^ 2)).mono' hαm.aestronglyMeasurable
      (hCapProd.mono fun w hw => (Real.norm_of_nonneg hw.2.1.1).trans_le hw.2.1.2)
  have hMn (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ᵐ[P] M r := by
    filter_upwards [hGap r hr, hCap r hr] with ω he h
    exact he.symm ▸ h.1.1.trans h.1.2
  have hMmean (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : (∫ ω, M r ω ∂P) = 1 := by
    let F' := reindexFiltration F.filtration (frozenSlabTime a 1) (monotone_frozenSlabTime a 1)
    rw [← integral_condExp (F'.le (0 : ℝ)),
      integral_congr_ae (hML.condExp_ae_eq hr.1), integral_congr_ae hM₀]
    simp
  let clip (x : ℝ) := x * min K (Real.log (max 1 x))
  have hClipc : Continuous clip :=
    continuous_id.mul (continuous_const.min ((continuous_const.max continuous_id).log
      (fun x => (zero_lt_one.trans_le (le_max_left (1 : ℝ) x)).ne')))
  have hClipI (t : ℝ) : Integrable (fun ω => clip (M t ω)) P :=
    ((hML.integrable t).norm.const_mul K).mono'
      (hClipc.comp_aestronglyMeasurable (hML.integrable t).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        unfold clip
        rw [norm_mul, Real.norm_of_nonneg (le_min hK (Real.log_nonneg (le_max_left _ _))), mul_comm K]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _))
  have hClip (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : (∫ ω, clip (M r ω) ∂P) ≤ B + 4 := by
    let F' := reindexFiltration F.filtration (frozenSlabTime a 1) (monotone_frozenSlabTime a 1)
    have he : P[M 1 | F' r] =ᵐ[P] M r := hML.condExp_ae_eq hr.2
    rw [← integral_congr_ae (he.mono fun ω hw => congrArg clip hw)]
    exact clippedLogMoment_condExp_le (F'.le r) hK (hML.integrable 1)
      (hMn 1 ⟨zero_le_one, le_rfl⟩) (hMmean 1 ⟨zero_le_one, le_rfl⟩)
  have hOrderP (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ∀ᵐ ω ∂P, 0 ≤ p r ω ∧ p r ω ≤ M r ω := by
    filter_upwards [hGap r hr, hCap r hr] with ω he h
    exact he.symm ▸ h.1
  have hP (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : Integrable (p r) P :=
    (hML.integrable r).mono' (hpm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((hOrderP r hr).mono fun ω hw => (Real.norm_of_nonneg hw.1).trans_le hw.2)
  have heGap : ∀ᵐ w ∂μ, M w.1 w.2 = N w.1 w.2 := by
    have hmm : Measurable (uncurry M) := measurable_uncurry_of_continuous_of_measurable hMc
      (fun r => (hML.adapted r).measurable.mono (F.filtration.le _) le_rfl)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmm hNm)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    exact hGap r (Ioc_subset_Icc_self hr)
  refine lintegral_critical_gap_bracket_le p M d α hpm hαm hK (by positivity)
    (by filter_upwards [hCapProd, heGap] with w hw he; simpa only [he] using hw.1)
    ((hOrderP 0 ⟨le_rfl, zero_le_one⟩).mono fun _ hw => hw.1)
    (hOrderP 1 ⟨zero_le_one, le_rfl⟩) hP
    (fun r hr => ⟨hML.integrable r, hMmean r hr⟩)
    (fun r hr => ⟨hClipI r, hClip r hr⟩) le_rfl hdi hαi
    (by filter_upwards [hCapProd, heGap] with w hw he
        exact ⟨hw.2.1.1, he.symm ▸ hw.2.2.1⟩) ?_
  intro ν hν _
  let χ (x : ℝ) := φ x / z
  have hχΔ : deriv (deriv χ) = fun x => ψ x / z := by
    have hdχ : deriv χ = fun x => deriv φ x / z := by
      funext x
      exact ((hφ.differentiable (by decide) x).hasDerivAt.div_const z).deriv
    rw [hdχ]
    funext x
    have hφd : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
    exact (((hφd.differentiable (by decide) x).hasDerivAt).div_const z).deriv
  have hχd : deriv χ = fun x => deriv φ x / z := by
    funext x
    exact ((hφ.differentiable (by decide) x).hasDerivAt.div_const z).deriv
  have hClock : a + 1 - a = 1 := by ring
  have hhφ₂ : Integrable (fun x => χ x ^ 2) := by
    simpa only [χ, div_pow] using hφ₂.div_const (z ^ 2)
  have he := U.frozen_test_gap_entropy (T := a + 1) (B := 1 / z) (C := D / z) (D := C / z) hη ha (le_add_of_nonneg_right zero_le_one)
    hf hfI hBf V hb hc hSrcB hSrcC hFreezeB hFreezeC (hφ.div_const z) (hφ₁.div_const z)
    hhφ₂ (by rw [hχΔ]; exact hΔ.div_const z)
    (fun x => by rw [abs_div, abs_of_pos hz, abs_of_nonneg (hφ₀ x)]
                 exact div_le_div_of_nonneg_right (hφB x) hz.le)
    (fun x => by rw [hχd, abs_div, abs_of_pos hz]; exact div_le_div_of_nonneg_right (hD x) hz.le)
    (fun x => by rw [hχΔ, abs_div, abs_of_pos hz]
                 exact div_le_div_of_nonneg_right ((hΔB x).trans (by
                   exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (hφB x)).trans_eq
                     Real.sqrt_one) hC).trans_eq (mul_one C))) hz.le)
    hOrder hSpatial L (by simpa only [hClock] using hL) hLc (by simpa only [hClock] using hMass) (by simpa only [hClock] using hLi) hmass₀ hL₀ (H := Real.exp K) hν
  simp only [hClock, hχΔ, χ, div_pow, div_mul_eq_mul_div, integral_div] at he
  simpa only [p, d, α, ψ, one_mul, div_div, mul_comm z (2 : ℝ), one_div, ← div_eq_mul_inv] using he

end SBM

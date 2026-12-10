import SBM.RegularizedMovingCutoffTest
import SBM.FrozenWalshCombination

open Filter Function MeasureTheory Set

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 3000000 in
/-- The moving generator and actual later sources in the four-field
error are carried by one tested process on the original noise. -/
theorem PrescribedRegularizedMildOn.exists_response_moving_test_process
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c d e u v w y : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (X : PrescribedRegularizedMildOn W η T f d w) (Y : PrescribedRegularizedMildOn W η T f e y)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2))
    (he : Measurable[F.predictable] (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hdi : Integrable (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2) (P.prod intensity))
    (hei : Integrable (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2) (P.prod intensity))
    {ψ ψt : ℝ → ℝ → ℝ}
    (hψ : Continuous (fun p : SpaceTime => ψ p.1 p.2))
    (hψt : Continuous (fun p : SpaceTime => ψt p.1 p.2))
    (hLap : Continuous (fun p : SpaceTime => deriv (deriv (ψ p.1)) p.2))
    (hDiff : ∀ r, ContDiff ℝ 2 (ψ r))
    (hTime : ∀ r x, HasDerivAt (fun s => ψ s x) (ψt r x) r)
    {B D L K R : ℝ} (hB : ∀ r x, |ψ r x| ≤ B) (hD : ∀ r x, |ψt r x| ≤ D)
    (hL : ∀ r x, |deriv (ψ r) x| ≤ L) (hK : ∀ r x, |deriv (deriv (ψ r)) x| ≤ K)
    (hSupport : ∀ r x, R < |x| → ψ r x = 0 ∧ ψt r x = 0 ∧ deriv (deriv (ψ r)) x = 0) :
    let G (r x : ℝ) := ψt r x + deriv (deriv (ψ r)) x / 2
    let Uerr (ω : Ω) (s x : ℝ) := (u ω s x - v ω s x) + (w ω s x - y ω s x)
    let Berr (ω : Ω) (s x : ℝ) := (b ω s x - c ω s x) + (d ω s x - e ω s x)
    let σ (ω : Ω) (s x : ℝ) :=
      (regularizedCoeff η (u ω s x) - regularizedCoeff η (v ω s x)) +
      (regularizedCoeff η (w ω s x) - regularizedCoeff η (y ω s x))
    let J (s : ℝ) (ω : Ω) := ∫ x, ψ s x * Uerr ω s x
    let S (ω : Ω) (s : ℝ) := ∫ x, ψ s x * Berr ω s x + G s x * Uerr ω s x
    ∃ g : PredictableL2 F,
      g.val = (fun z => movingHeatTestMultiplier ψ a T z.2 * σ z.1 z.2.1 z.2.2) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (S ω) volume a T) ∧
      ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, J t ω = J a ω + W.walshProcess g t ω + ∫ r in a..t, S ω r := by
  intro G Uerr Berr σ J S
  obtain ⟨kU, hU, hUi, hUeq⟩ := U.exists_moving_cutoff_test_process hη ha haT hf hfI hb hbi
    hψ hψt hLap hDiff hTime hB hD hL hK hSupport
  obtain ⟨kV, hV, hVi, hVeq⟩ := V.exists_moving_cutoff_test_process hη ha haT hf hfI hc hci
    hψ hψt hLap hDiff hTime hB hD hL hK hSupport
  obtain ⟨kX, hX, hXi, hXeq⟩ := X.exists_moving_cutoff_test_process hη ha haT hf hfI hd hdi
    hψ hψt hLap hDiff hTime hB hD hL hK hSupport
  obtain ⟨kY, hY, hYi, hYeq⟩ := Y.exists_moving_cutoff_test_process hη ha haT hf hfI he hei
    hψ hψt hLap hDiff hTime hB hD hL hK hSupport
  let kUV := kU.addScaled kV (-1)
  let kXY := kX.addScaled kY (-1)
  let g := kUV.addScaled kXY 1
  have hg : g.val = fun z => movingHeatTestMultiplier ψ a T z.2 * σ z.1 z.2.1 z.2.2 := by
    funext z
    change kU.val z + (-1) * kV.val z + 1 * (kX.val z + (-1) * kY.val z) = _
    rw [hU, hV, hX, hY]
    dsimp only [σ]
    ring
  have hψm (s : ℝ) : Measurable (ψ s) := hψ.measurable.comp (measurable_const.prodMk measurable_id)
  have hψI (s : ℝ) : Integrable (ψ s) := by
    have hI : Integrable ((Icc (-R) R).indicator (fun _ => B)) (volume : Measure ℝ) :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by simp [Real.volume_Icc]))
    refine hI.mono' (hψm s).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      exact hB s x
    · rw [indicator_of_notMem hx, (hSupport s x (lt_of_not_ge fun h => hx (abs_le.mp h))).1, norm_zero]
  have hSplit {A₁ A₂ A₃ A₄ : ℝ → ℝ} {θ : ℝ → ℝ}
      (h₁ : Integrable (fun x => θ x * A₁ x)) (h₂ : Integrable (fun x => θ x * A₂ x))
      (h₃ : Integrable (fun x => θ x * A₃ x)) (h₄ : Integrable (fun x => θ x * A₄ x)) :
      (∫ x, θ x * ((A₁ x - A₂ x) + (A₃ x - A₄ x))) =
        ((∫ x, θ x * A₁ x) - ∫ x, θ x * A₂ x) + ((∫ x, θ x * A₃ x) - ∫ x, θ x * A₄ x) := by
    have he : (fun x => θ x * ((A₁ x - A₂ x) + (A₃ x - A₄ x))) =
        ((fun x => θ x * A₁ x) - (fun x => θ x * A₂ x)) +
          ((fun x => θ x * A₃ x) - (fun x => θ x * A₄ x)) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [he]
    exact (integral_add (h₁.sub h₂) (h₃.sub h₄)).trans
      (congrArg₂ (· + ·) (integral_sub h₁ h₂) (integral_sub h₃ h₄))
  have hJ (t : ℝ) (ht : t ∈ Icc a T) : ∀ᵐ ω ∂P, J t ω =
      ((∫ x, ψ t x * u ω t x) - ∫ x, ψ t x * v ω t x) +
        ((∫ x, ψ t x * w ω t x) - ∫ x, ψ t x * y ω t x) := by
    have hT : t ∈ Icc 0 T := ⟨ha.le.trans ht.1, ht.2⟩
    filter_upwards [(U.test_integrable hT (hψm t) (hψI t)).1, (V.test_integrable hT (hψm t) (hψI t)).1,
      (X.test_integrable hT (hψm t) (hψI t)).1, (Y.test_integrable hT (hψm t) (hψI t)).1]
      with ω hu hv hw hy
    exact hSplit hu hv hw hy
  let ν := volume.restrict (Ioc a T)
  let I (z v : Field Ω) (ω : Ω) (r : ℝ) := ∫ x, ψ r x * z ω r x + G r x * v ω r x
  let C (ω : Ω) (r : ℝ) := (I b u ω r - I c v ω r) + (I d w ω r - I e y ω r)
  have hGc : Continuous (fun p : SpaceTime => G p.1 p.2) := hψt.add (hLap.div_const _)
  let A (x : ℝ) : ℝ := (Icc (-R) R).indicator (fun _ => D + K / 2) x
  have hAi : Integrable A := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp [Real.volume_Icc]))
  have hA (r x : ℝ) : |G r x| ≤ A x := by
    by_cases hx : x ∈ Icc (-R) R
    · rw [show A x = D + K / 2 from indicator_of_mem hx _]
      refine (abs_add_le _ _).trans (add_le_add (hD r x) ?_)
      rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact div_le_div_of_nonneg_right (hK r x) (by norm_num)
    · have hx' := lt_of_not_ge fun h => hx (abs_le.mp h)
      have he := hSupport r x hx'
      simp [A, hx, G, he.2.1, he.2.2]
  have hRate : ∀ᵐ ω ∂P, S ω =ᵐ[ν] C ω := by
    have hUi := U.integrable_moving_pairing (t := T) ha.le le_rfl hGc.measurable hAi
      (fun p => hA p.1 p.2)
    have hVi := V.integrable_moving_pairing (t := T) ha.le le_rfl hGc.measurable hAi
      (fun p => hA p.1 p.2)
    have hXi := X.integrable_moving_pairing (t := T) ha.le le_rfl hGc.measurable hAi
      (fun p => hA p.1 p.2)
    have hYi := Y.integrable_moving_pairing (t := T) ha.le le_rfl hGc.measurable hAi
      (fun p => hA p.1 p.2)
    filter_upwards [hbi.prod_right_ae, hci.prod_right_ae, hdi.prod_right_ae, hei.prod_right_ae,
      hUi, hVi, hXi, hYi] with ω hbω hcω hdω heω hu hv hw hy
    have hS {z : Field Ω} (hi : Integrable (fun p : SpaceTime => z ω p.1 p.2) intensity) :
        Integrable (fun p : SpaceTime => ψ p.1 p.2 * z ω p.1 p.2) (ν.prod volume) := by
      have hi' : Integrable (fun p : SpaceTime => ψ p.1 p.2 * z ω p.1 p.2)
          (intensity.restrict (Ioc a T ×ˢ (univ : Set ℝ))) :=
        (hi.bdd_mul hψ.measurable.aestronglyMeasurable
          ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hB p.1 p.2⟩).integrableOn
      rwa [intensity_restrict_interval ha.le] at hi'
    filter_upwards [(hS hbω).prod_right_ae, (hS hcω).prod_right_ae, (hS hdω).prod_right_ae,
      (hS heω).prod_right_ae, hu.prod_right_ae, hv.prod_right_ae, hw.prod_right_ae, hy.prod_right_ae]
      with r hb' hc' hd' he' hu' hv' hw' hy'
    have h₁ : Integrable (fun x => ψ r x * Berr ω r x) := by
      have he : (fun x => ψ r x * Berr ω r x) = fun x =>
          (ψ r x * b ω r x - ψ r x * c ω r x) + (ψ r x * d ω r x - ψ r x * e ω r x) := by
        funext x
        dsimp only [Berr]
        ring
      rw [he]
      exact (hb'.sub hc').add (hd'.sub he')
    have h₂ : Integrable (fun x => G r x * Uerr ω r x) := by
      have he : (fun x => G r x * Uerr ω r x) = fun x =>
          (G r x * u ω r x - G r x * v ω r x) + (G r x * w ω r x - G r x * y ω r x) := by
        funext x
        dsimp only [Uerr]
        ring
      rw [he]
      exact (hu'.sub hv').add (hw'.sub hy')
    change (∫ x, ψ r x * Berr ω r x + G r x * Uerr ω r x) = C ω r
    rw [integral_add h₁ h₂, show (∫ x, ψ r x * Berr ω r x) = _ from hSplit hb' hc' hd' he',
      show (∫ x, G r x * Uerr ω r x) = _ from hSplit hu' hv' hw' hy']
    simp only [C, I, integral_add hb' hu', integral_add hc' hv', integral_add hd' hw', integral_add he' hy']
    ring
  have hCI : ∀ᵐ ω ∂P, IntervalIntegrable (I b u ω) volume a T ∧
      IntervalIntegrable (I c v ω) volume a T ∧ IntervalIntegrable (I d w ω) volume a T ∧
      IntervalIntegrable (I e y ω) volume a T := by
    filter_upwards [hUi, hVi, hXi, hYi] with ω h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [hCI, hRate] with ω hi he
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le haT).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le haT).1
        ((hi.1.sub hi.2.1).add (hi.2.2.1.sub hi.2.2.2))).congr he.symm)
  · intro t ht
    filter_upwards [hJ t ht, hJ a ⟨le_rfl, haT⟩, hUeq t ht, hVeq t ht, hXeq t ht, hYeq t ht,
        W.walshProcess_add_scaled kU kV (-1) t, W.walshProcess_add_scaled kX kY (-1) t,
        W.walshProcess_add_scaled kUV kXY 1 t, hCI, hRate]
      with ω hJt hJa hu hv hw hy hUV hXY hG hi hR
    have hR' : (∫ r in a..t, S ω r) = ∫ r in a..t, C ω r := by
      simp only [intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hR)
    have hI (b u : Field Ω) (hi : IntervalIntegrable (I b u ω) volume a T) :
        IntervalIntegrable (I b u ω) volume a t := hi.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le haT]
      exact Icc_subset_Icc_right ht.2)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hi
    have h₁ := hI b u h₁
    have h₂ := hI c v h₂
    have h₃ := hI d w h₃
    have h₄ := hI e y h₄
    have hRsum : (∫ r in a..t, C ω r) =
        ((∫ r in a..t, I b u ω r) - ∫ r in a..t, I c v ω r) +
          ((∫ r in a..t, I d w ω r) - ∫ r in a..t, I e y ω r) := by
      change (∫ r in a..t, (I b u ω r - I c v ω r) + (I d w ω r - I e y ω r)) = _
      rw [intervalIntegral.integral_add (h₁.sub h₂) (h₃.sub h₄),
        intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_sub h₃ h₄]
    change W.walshProcess g t ω = _ at hG
    change W.walshProcess kUV t ω = _ at hUV
    change W.walshProcess kXY t ω = _ at hXY
    rw [hJt, hJa, hG, hUV, hXY, hR', hRsum]
    linarith only [hu, hv, hw, hy]

end SBM

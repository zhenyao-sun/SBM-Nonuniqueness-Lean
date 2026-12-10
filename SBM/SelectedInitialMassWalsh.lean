import SBM.PrescribedRegularizedMassProcess
import SBM.FrozenInitialConditioning
import SBM.WalshCrossRate
import SBM.SelectionGoodInitialEvent

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 2600000 in
/-- For the paired selected gap, the variation cap bounds its mean
throughout the initial interval. The exact common-noise bracket then
gives the terminal second moment under the selected law. -/
theorem WhiteNoise.selected_initial_mass_moments_of_walsh
    (W : WhiteNoise F) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    (g : PredictableL2 F) (hg : ∀ p, p.2.1 ∈ Ioc 0 a → g.val p = 0)
    {M S : ℝ → Ω → ℝ}
    (hSm : ∀ r ∈ Icc a (a + m), Measurable (S r))
    (hSrange : ∀ r ∈ Icc a (a + m), ∀ᵐ ω ∂P[|E], 0 ≤ S r ω ∧ S r ω ≤ 2 * m)
    (hM : ∀ r ∈ Icc a (a + m), M r =ᵐ[P[|E]] fun ω => S r ω + W.walshProcess g r ω)
    (hRate : ∀ r ∈ Ioc a (a + m), ∀ᵐ ω ∂P[|E], g.crossRate g ω r ≤ M r ω)
    {c : ℝ} (hMean : c * m ≤ ∫ ω, S (a + m) ω ∂P[|E]) :
    let Q := P[|E]
    MemLp (M (a + m)) 2 Q ∧ c * m ≤ (∫ ω, M (a + m) ω ∂Q) ∧
      (∫ ω, M (a + m) ω ^ 2 ∂Q) ≤ 12 * m ^ 2 := by
  intro Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  let t := a + m
  have hat : a ≤ t := le_add_of_nonneg_right hm.le
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hG₀ : (g.restrictTime a).val =ᵐ[noiseProductMeasure P] 0 := by
    apply ae_of_all
    intro p
    change (timeCut Ω a).indicator g.val p = _
    by_cases h : p ∈ timeCut Ω a
    · exact (indicator_of_mem h _).trans (hg p h.2.1)
    · exact indicator_of_notMem h _
  have hWal₀ : W.walshProcess g a =ᵐ[P] 0 := by
    have he : W.walshIntegral.integral (g.restrictTime a) = 0 := by
      simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 g g (g.restrictTime a)
        (hG₀.trans (ae_of_all _ fun _ => by simp))
    exact (W.walshProcess_ae_eq g a).trans (he ▸ Lp.coeFn_zero ℝ 2 P)
  let F' : Filtration (Icc a t) mΩ :=
    ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h, fun r => F.filtration.le r⟩
  let r₀ : Icc a t := ⟨a, le_rfl, hat⟩
  let N (r : Icc a t) := W.walshProcess g r
  let J (r : Icc a t) := W.crossCompensated g g r
  have hM'_N : Martingale N F' P := by
    have h := W.walshProcess_martingale g
    exact ⟨fun r => h.adapted r, fun r s hrs => h.condExp_ae_eq hrs⟩
  have hM'_J : Martingale J F' P := by
    let lift (r : Icc a t) : ℝ≥0 := ⟨r, ha.trans r.2.1⟩
    exact ⟨fun r => (W.crossCompensated_martingale g g).1 (lift r),
      fun r s hrs => (W.crossCompensated_martingale g g).2 (lift r) (lift s) hrs⟩
  have hNE := martingale_cond_initial_event hEP (fun r : Icc a t => F.filtration.mono r.2.1 _ hE) hM'_N
  have hJE := martingale_cond_initial_event hEP (fun r : Icc a t => F.filtration.mono r.2.1 _ hE) hM'_J
  have hNmean (r : Icc a t) : (∫ ω, N r ω ∂Q) = 0 := by
    have he := hNE.setIntegral_eq (i := r₀) (j := r) r.2.1 (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at he
    exact he.symm.trans ((integral_congr_ae (hQ.ae_le hWal₀)).trans (integral_zero _ _))
  have hMmean (r : Icc a t) :
      Integrable (M r) Q ∧ (∫ ω, M r ω ∂Q) ≤ 2 * m := by
    have hS : Integrable (S r) Q := (integrable_const (2 * m)).mono' (hSm r r.2).aestronglyMeasurable
      ((hSrange r r.2).mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
    have hI : Integrable (M r) Q := (hS.add (hNE.integrable r)).congr (hM r r.2).symm
    have hSi := integral_mono_ae hS (integrable_const (2 * m)) ((hSrange r r.2).mono fun _ h => h.2)
    refine ⟨hI, ?_⟩
    rw [integral_congr_ae (hM r r.2), integral_add hS (hNE.integrable r), hNmean r, add_zero]
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hSi
  have hEnergy₀ : g.crossEnergy g a =ᵐ[P] 0 := by
    apply ae_of_all
    intro ω
    change (∫ p, (g.restrictTime a).val (ω,p) * (g.restrictTime a).val (ω,p) ∂intensity) = _
    have he : ∀ p : SpaceTime, (g.restrictTime a).val (ω,p) = 0 := by
      intro p
      change (timeCut Ω a).indicator g.val (ω,p) = 0
      by_cases hp : p.1 ∈ Ioc 0 a
      · rw [indicator_of_mem
          (show (ω,p) ∈ timeCut Ω a from ⟨mem_univ _, hp, mem_univ _⟩), hg _ hp]
      · exact indicator_of_notMem (show (ω,p) ∉ timeCut Ω a from fun h => hp h.2.1) _
    simp only [he, mul_zero, integral_zero, Pi.zero_apply]
  let top : Icc a t := ⟨t, hat, le_rfl⟩
  have hJ₀ : J r₀ =ᵐ[Q] 0 := by
    filter_upwards [hQ.ae_le hWal₀, hQ.ae_le hEnergy₀] with ω hw he
    change W.walshProcess g a ω * W.walshProcess g a ω - g.crossEnergy g a ω = _
    simp [hw, he]
  have hJmean : (∫ ω, J top ω ∂Q) = 0 := by
    have he := hJE.setIntegral_eq (i := r₀) (j := top) hat (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at he
    exact he.symm.trans ((integral_congr_ae hJ₀).trans (integral_zero _ _))
  have hNp : MemLp (W.walshProcess g t) 2 Q :=
    ((W.memLp_walshProcess g t).restrict E).smul_measure (ENNReal.inv_ne_top.mpr hEP)
  have hEi : Integrable (g.crossEnergy g t) Q :=
    integrable_cond_initial_event hEP (g.integrable_crossEnergy g t)
  have hSecondEq : (∫ ω, W.walshProcess g t ω ^ 2 ∂Q) = ∫ ω, g.crossEnergy g t ω ∂Q := by
    have hJsum : (∫ ω, J top ω ∂Q) =
        (∫ ω, W.walshProcess g t ω ^ 2 ∂Q) - ∫ ω, g.crossEnergy g t ω ∂Q := by
      simpa only [J, top, WhiteNoise.crossCompensated, pow_two] using
        (integral_sub hNp.integrable_sq hEi)
    linarith only [hJmean, hJsum]
  have hRateI := integrable_cond_initial_event_prod (volume.restrict (Ioc a t)) hEP
    (g.integrable_crossRate g (s := a) (t := t) ha)
  have hEnergy : g.crossEnergy g t =ᵐ[Q] fun ω => ∫ r in a..t, g.crossRate g ω r := by
    filter_upwards [hQ.ae_le (g.crossEnergy_ae_eq_integral_crossRate g (ha.trans hat)),
      hQ.ae_le (g.crossEnergy_ae_eq_integral_crossRate g ha), hQ.ae_le hEnergy₀,
      hQ.ae_le (g.integrable_crossRate g (s := 0) (t := t) le_rfl).prod_right_ae] with ω ht ha₁ ha₀ hI
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hat)).2 hI
    have hs₁ : uIcc (0 : ℝ) a ⊆ uIcc 0 t := by
      rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc_right hat
    have hs₂ : uIcc a t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc_left ha
    have h₁ := hi.mono_set hs₁
    have h₂ := hi.mono_set hs₂
    have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    change (∫ r in 0..a, g.crossRate g ω r) + (∫ r in a..t, g.crossRate g ω r) =
      ∫ r in 0..t, g.crossRate g ω r at he
    change g.crossEnergy g a ω = 0 at ha₀
    rw [ht]
    rw [ha₀] at ha₁
    linarith only [ha₁, he]
  have hRateBound : (∫ ω, g.crossEnergy g t ω ∂Q) ≤ 2 * m ^ 2 := by
    rw [integral_congr_ae hEnergy]
    simp only [intervalIntegral.integral_of_le hat]
    have hFubini : (∫ ω, (∫ r in Ioc a t, g.crossRate g ω r) ∂Q) =
        ∫ r in Ioc a t, (∫ ω, g.crossRate g ω r ∂Q) :=
      (integral_prod _ hRateI).symm.trans (integral_prod_symm _ hRateI)
    rw [hFubini]
    calc
      _ ≤ ∫ r in Ioc a t, (2 * m) := by
        apply integral_mono_ae hRateI.swap.integral_prod_left (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hRateI.swap.prod_right_ae] with r hr hi
        obtain ⟨hMri, hMrm⟩ := hMmean ⟨r, hr.1.le, hr.2⟩
        exact (integral_mono_ae hi hMri (hRate r hr)).trans hMrm
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hat, smul_eq_mul]
        dsimp [t]
        ring
  let S' (ω : Ω) := max 0 (min (2 * m) (S t ω))
  have hSm' : Measurable S' := measurable_const.max (measurable_const.min (hSm t top.2))
  have hR (ω : Ω) : 0 ≤ S' ω ∧ S' ω ≤ 2 * m :=
    ⟨le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩
  have hEq : S' =ᵐ[Q] S t := (hSrange t top.2).mono fun ω hw => by
    simp only [S', min_eq_right hw.2, max_eq_right hw.1]
  have hM' : M t =ᵐ[Q] fun ω => S' ω + W.walshProcess g t ω :=
    (hM t top.2).trans (hEq.symm.add EventuallyEq.rfl)
  have hMean' : c * m ≤ ∫ ω, S' ω ∂Q := hMean.trans_eq (integral_congr_ae hEq.symm)
  have h := SelectionGoodInitialEvent.paired_mass_moments (μ := Q) hSm' hR
    (by simpa only [measureReal_univ_eq_one, mul_one] using hMean')
    hNp (hNmean top) (by simpa only [measureReal_univ_eq_one, mul_one, hSecondEq] using hRateBound) hM'
  simpa only [measureReal_univ_eq_one, mul_one] using h

end SBM

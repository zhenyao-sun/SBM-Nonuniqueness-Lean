import SBM.RegularizedFrozenWeightedProduct
import SBM.CriticalWeightedExpectedBound

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2000000 in
/-- The quantitative critical backward estimate under an initial event
and bounded initial normalization, with independent amplitude and
mass bounds for the physical absorption test. -/
theorem PrescribedRegularizedMildOn.frozen_critical_weighted_lower_initial_event
    {η a H T q₀ M₀ : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H) (hHT : H ≤ T)
    (hq₀ : 0 ≤ q₀) {f ρ : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {p q u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f p u) (V : PrescribedRegularizedMildOn W η T f q v)
    (hp : Measurable[F.predictable] (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2))
    (hq : Measurable[F.predictable] (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2))
    (hpI : Integrable (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2) (P.prod intensity))
    (hqI : Integrable (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreezeP : ∀ ω r x, a < r → p ω r x = 0)
    (hFreezeQ : ∀ ω r x, a < r → q ω r x = 0)
    {G : ℝ × ℝ → ℝ} (h : BackwardAbsorptionLogLaplaceTest ρ G H q₀)
    {D₀ : ℝ → ℝ} (hD : Integrable D₀) (hGD : ∀ s ∈ Icc 0 H, ∀ x, G (s, x) ≤ D₀ x)
    (hUpper : ∀ s ∈ Icc a H, ∀ x, G (s, x) ≤ q₀ / (1 + q₀ * (H - s) / 2))
    (hGMass : ∀ s ∈ Icc a H, (∫ x, G (s, x)) ≤ M₀)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (hOrder : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a (H - a))
      (monotone_frozenSlabTime a (H - a))) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 (H - a), L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    (hLi : ∀ t ∈ Icc 0 (H - a), MemLp (L t) 2 P)
    (hL₂ : MemLp (uncurry L) 2 ((volume.restrict (Ioc 0 (H - a))).prod P))
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {mass₀ z : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P[|E], L 0 ω ≤ mass₀)
    (hz : 0 ≤ z)
    {w : Ω → ℝ} {R : ℝ} (hw : StronglyMeasurable[F.filtration a] w) (hR : 0 ≤ R)
    (hw₀ : ∀ ω, 0 ≤ w ω) (hwB : ∀ ω, w ω ≤ R)
    (hYmean : ∀ r ∈ Icc 0 (H - a),
      (∫ ω, w ω * (∫ x, heatFlow φ (H - (a + r)) x * (u ω (a + r) x - v ω (a + r) x)) ∂P[|E]) ≤ z) :
    let S := H - a
    let X (r : ℝ) (ω : Ω) := ∫ x, G (clampTime H (a + r), x) * v ω (a + r) x
    let Y (r : ℝ) (ω : Ω) := ∫ x, heatFlow φ (H - (a + r)) x * (u ω (a + r) x - v ω (a + r) x)
    (∫ ω, Real.exp (-X 0 ω) * (w ω * Y 0 ω) ∂P[|E]) / (1 + q₀ * S / 2) -
      (Real.sqrt η * (q₀ * Real.sqrt M₀) * z) * S ≤
        ∫ ω, Real.exp (-X S ω) * (w ω * Y S ω) ∂P[|E] := by
  intro S X Y
  let ψ (s x : ℝ) := heatFlow φ (H - s) x
  let G' (s x : ℝ) := G (clampTime H s, x)
  let g (ω : Ω) (r x : ℝ) := G' (a + r) x * regularizedCoeff η (v ω (a + r) x)
  let k (ω : Ω) (r x : ℝ) := ψ (a + r) x *
    (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x))
  let D (r : ℝ) (ω : Ω) := (∫ x, (g ω r x) ^ 2) / 2 -
    ∫ x, (1 / 2 : ℝ) * G' (a + r) x ^ 2 * v ω (a + r) x
  let C (r : ℝ) (ω : Ω) := ∫ x, g ω r x * k ω r x
  let d (r : ℝ) (ω : Ω) := Real.exp (-X r ω) * (Y r ω * D r ω - C r ω)
  have hS : 0 ≤ S := sub_nonneg.mpr haH
  have hEnd : a + S = H := by unfold S; ring
  have hAdd (r : ℝ) (hr : r ∈ Icc 0 S) : a + r ∈ Icc a H :=
    ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, hEnd]⟩
  have hG₀ (s x : ℝ) : 0 ≤ G' s x :=
    (h.nonneg_bounded _ ⟨clampTime_mem_Icc (ha.le.trans haH) _, mem_univ _⟩).1
  have hGB (s x : ℝ) : |G' s x| ≤ q₀ :=
    (abs_of_nonneg (hG₀ s x)).trans_le
      (h.nonneg_bounded _ ⟨clampTime_mem_Icc (ha.le.trans haH) _, mem_univ _⟩).2
  have hG'e (s : ℝ) (hs : s ∈ Icc a H) (x : ℝ) : G' s x = G (s, x) := by
    simp [G', clampTime_eq_self (show s ∈ Icc 0 H from ⟨ha.le.trans hs.1, hs.2⟩)]
  have hψ₀ (s x : ℝ) : 0 ≤ ψ s x := heatFlow_nonneg_of_nonneg hφ₀ _ _
  have hψB (s x : ℝ) : |ψ s x| ≤ B := abs_heatFlow_le hφ.measurable hB _ _
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hGC : Continuous (fun z : ℝ × ℝ => G' z.1 z.2) :=
    h.spatial.value_continuous.comp_continuous
      (((continuous_clampTime H).comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨clampTime_mem_Icc (ha.le.trans haH) z.1, mem_univ _⟩)
  have hψm : Measurable (fun p : SpaceTime => ψ p.1 p.2) :=
    (measurable_heatFlow_pair hφ.measurable).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hTime : Measurable (fun z : (ℝ × Ω) × ℝ => (a + z.1.1, z.2)) :=
    (measurable_const.add measurable_fst.fst).prodMk measurable_snd
  have hmu := U.predictable.mono F.predictable_le le_rfl
  have hmv := V.predictable.mono F.predictable_le le_rfl
  have hum := hmu.comp (measurable_fst.snd.prodMk hTime)
  have hvm := hmv.comp (measurable_fst.snd.prodMk hTime)
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have hGm := hGC.measurable.comp hTime
  have hΦm := hψm.comp hTime
  have hXm : Measurable (uncurry X) := ((hGm.mul hvm).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hYm : Measurable (uncurry Y) := ((hΦm.mul (hum.sub hvm)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  have hgm := hGm.mul (hσ.comp hvm)
  have hkm := hΦm.mul ((hσ.comp hum).sub (hσ.comp hvm))
  have hDm : Measurable (uncurry D) :=
    (((hgm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _).sub
      ((((hGm.pow_const 2).const_mul (1 / 2 : ℝ)).mul hvm).stronglyMeasurable.integral_prod_right'
        (ν := volume)).measurable
  have hCm : Measurable (uncurry C) :=
    ((hgm.mul hkm).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hPoint (r : ℝ) (hr : r ∈ Icc 0 S) : ∀ᵐ ω ∂P,
      0 ≤ X r ω ∧ 0 ≤ Y r ω ∧ |Y r ω| ≤ B * L r ω ∧
      |D r ω| ≤ (4 * (q₀ ^ 2 + B ^ 2)) * L r ω ∧ |C r ω| ≤ (4 * (q₀ ^ 2 + B ^ 2)) * L r ω ∧
        -(q₀ / 2 / (1 + q₀ * (S - r) / 2)) * (Real.exp (-X r ω) * Y r ω) -
          Real.sqrt η * (q₀ * Real.sqrt M₀) * Y r ω ≤ d r ω ∧ d r ω ≤ 0 := by
    have hs := hAdd r hr
    filter_upwards [hOrder _ hs, hSpatial _ hs, hMass r hr] with ω ho hi hL'
    have hmap : Measurable (fun x : ℝ => (ω, a + r, x)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hUm := hmu.comp hmap
    have hVm := hmv.comp hmap
    have hG' : Measurable (G' (a + r)) := hGC.measurable.comp (measurable_const.prodMk measurable_id)
    have hψ' : Measurable (ψ (a + r)) := hψm.comp (measurable_const.prodMk measurable_id)
    have hYi : Integrable (fun x => ψ (a + r) x * (u ω (a + r) x - v ω (a + r) x)) :=
      (hi.1.sub hi.2).bdd_mul hψ'.aestronglyMeasurable ⟨B, fun x => (Real.norm_eq_abs _).trans_le (hψB _ _)⟩
    have hXv : Integrable (fun x => v ω (a + r) x * G' (a + r) x) := by
      simpa only [mul_comm (v ω (a + r) _)] using hi.2.bdd_mul hG'.aestronglyMeasurable
        ⟨q₀, fun x => (Real.norm_eq_abs _).trans_le (hGB _ _)⟩
    have hMixed : Integrable (fun x => ψ (a + r) x * G' (a + r) x * regularizedCoeff η (v ω (a + r) x) *
        (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x))) := by
      let R (x : ℝ) := regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x)
      have hm := ((hψ'.mul hG').mul (hσ.comp hVm)).mul ((hσ.comp hUm).sub (hσ.comp hVm))
      refine (hYi.const_mul (q₀ / 2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have hR : 0 ≤ R x := by
        unfold R regularizedCoeff
        exact sub_nonneg.mpr (sub_le_sub_right
          (Real.sqrt_le_sqrt (add_le_add_right (max_le_max (ho x).2 le_rfl) η)) _)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hψ₀ _ _) (hG₀ _ _))
        (regularizedCoeff_nonneg _ _)) hR)]
      have hb := regularizedCoeff_mixed_le hη (ho x).1 (ho x).2
      calc
        _ = (ψ (a + r) x * G' (a + r) x) * (regularizedCoeff η (v ω (a + r) x) * R x) := by
          unfold R
          ring
        _ ≤ (ψ (a + r) x * G' (a + r) x) * ((u ω (a + r) x - v ω (a + r) x) / 2) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (hψ₀ _ _) (hG₀ _ _))
        _ ≤ (ψ (a + r) x * q₀) * ((u ω (a + r) x - v ω (a + r) x) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hGB (a + r) x)) (hψ₀ _ _))
            (div_nonneg (sub_nonneg.mpr (ho x).2) (by norm_num))
        _ = _ := by ring
    have hx : 0 ≤ X r ω := integral_nonneg fun x => mul_nonneg (hG₀ _ _) (ho x).1
    have hy : 0 ≤ Y r ω := integral_nonneg fun x => mul_nonneg (hψ₀ _ _) (sub_nonneg.mpr (ho x).2)
    have hyL : |Y r ω| ≤ B * L r ω := by
      rw [abs_of_nonneg hy, hL', ← integral_const_mul]
      exact integral_mono hYi (hi.1.const_mul _) fun x => mul_le_mul
        ((le_abs_self _).trans (hψB _ _)) (sub_le_self _ (ho x).1) (sub_nonneg.mpr (ho x).2) hB₀
    have hRates := critical_weighted_component_rate_bounds hη hUm hVm hG' hψ' hi.1 hi.2
      (fun x => (ho x).1) (fun x => (ho x).2) (hG₀ _) (hψ₀ _) (hGB _) (hψB _)
    have hB' (x : ℝ) : G' (a + r) x ≤ q₀ / (1 + q₀ * (S - r) / 2) := by
      rw [hG'e _ hs, show S - r = H - (a + r) by unfold S; ring]
      exact hUpper _ hs x
    have hGI : Integrable (G' (a + r)) :=
      hD.mono' hG'.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hG₀ _ _), hG'e _ hs]
        exact hGD _ ⟨ha.le.trans hs.1, hs.2⟩ _)
    have hGmass' : (∫ x, G' (a + r) x) ≤ M₀ := by
      simp_rw [hG'e _ hs]
      exact hGMass _ hs
    have hRateLower := critical_weighted_drift_bounds_of_mass hη hq₀ hVm hG' hi.2 hGI hXv
      (fun x => (ho x).1) (fun x => (ho x).2) (hψ₀ _) (hG₀ _)
      (fun x => (le_abs_self _).trans (hGB _ _)) hB' hGmass' hYi hMixed
    refine ⟨hx, hy, hyL, ?_, ?_, ?_⟩
    · rw [hL']
      exact hRates.1
    · rw [hL']
      exact hRates.2.1
    · have hXEq : (∫ x, v ω (a + r) x * G' (a + r) x) = X r ω := by
        unfold X G'
        exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      have hCEq : (∫ x, ψ (a + r) x * G' (a + r) x * regularizedCoeff η (v ω (a + r) x) *
          (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x))) = C r ω := by
        unfold C g k
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
      have hDiv : q₀ / (1 + q₀ * (S - r) / 2) / 2 = q₀ / 2 / (1 + q₀ * (S - r) / 2) := by ring
      simpa only [Function.comp_apply, hXEq, hCEq, hDiv] using hRateLower
  have hYi (r : ℝ) (hr : r ∈ Icc 0 S) : Integrable (Y r) P := by
    refine ((hLi r hr).integrable (by norm_num)).norm.const_mul B |>.mono'
      (hYm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact (hPoint r hr).mono fun ω he => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact he.2.2.1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hB₀)
  have hdi (r : ℝ) (hr : r ∈ Ioo 0 S) : Integrable (d r) P := by
    have hr' := Ioo_subset_Icc_self hr
    let A := (4 * (q₀ ^ 2 + B ^ 2))
    have hA : 0 ≤ A := by unfold A; positivity
    have hm (f : ℝ → Ω → ℝ) (hf : Measurable (uncurry f)) : Measurable (f r) :=
      hf.comp (measurable_const.prodMk measurable_id)
    obtain ⟨_, hDY⟩ := integrable_mass_bounded_weight_and_product (hLi r hr') (hm D hDm) (hm Y hYm) hA
      ((hPoint r hr').mono fun _ h => h.2.2.2.1) ((hPoint r hr').mono fun _ h => h.2.2.1)
    have hCi : Integrable (C r) P :=
      ((hLi r hr').integrable (by norm_num)).norm.const_mul A |>.mono' (hm C hCm).aestronglyMeasurable
        ((hPoint r hr').mono fun ω he => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact he.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA))
    have hDY' : Integrable (fun ω => Y r ω * D r ω - C r ω) P := by
      simpa only [mul_comm (Y r _)] using hDY.sub hCi
    exact hDY'.bdd_mul' (hm X hXm).neg.exp.aestronglyMeasurable
      ((hPoint r hr').mono fun ω he => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr he.1))
  let Q := P[|E]
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  let Yw (r : ℝ) (ω : Ω) := w ω * Y r ω
  let dw (r : ℝ) (ω : Ω) := w ω * d r ω
  have hwm : Measurable w := hw.measurable.mono (F.filtration.le a) le_rfl
  have hwN (ω : Ω) : ‖w ω‖ ≤ R := by rw [Real.norm_of_nonneg (hw₀ ω)]; exact hwB ω
  have hYwi (r : ℝ) (hr : r ∈ Icc 0 S) : Integrable (Yw r) Q :=
    (integrable_cond_initial_event hEP (hYi r hr)).bdd_mul hwm.aestronglyMeasurable ⟨R, hwN⟩
  have hH (r : ℝ) (hr : r ∈ Icc 0 S) :
      Integrable (fun ω => Real.exp (-X r ω) * Yw r ω) Q ∧
        0 ≤ (∫ ω, Real.exp (-X r ω) * Yw r ω ∂Q) ∧
        (∫ ω, Real.exp (-X r ω) * Yw r ω ∂Q) ≤ z := by
    have hBound : ∀ᵐ ω ∂Q, 0 ≤ Real.exp (-X r ω) * Yw r ω ∧ Real.exp (-X r ω) * Yw r ω ≤ Yw r ω := by
      filter_upwards [hQP.ae_le (hPoint r hr)] with ω hp
      have hPos : 0 ≤ Yw r ω := mul_nonneg (hw₀ ω) hp.2.1
      exact ⟨mul_nonneg (Real.exp_pos _).le hPos,
        mul_le_of_le_one_left hPos (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.1))⟩
    have hi := (hYwi r hr).mono'
      ((hXm.comp (measurable_const.prodMk measurable_id)).neg.exp.mul
        (hwm.mul (hYm.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      (hBound.mono fun _ hw => (Real.norm_of_nonneg hw.1).trans_le hw.2)
    exact ⟨hi, integral_nonneg_of_ae (hBound.mono fun _ h => h.1),
      (integral_mono_ae hi (hYwi r hr) (hBound.mono fun _ h => h.2)).trans (hYmean r hr)⟩
  have hdm : Measurable (uncurry dw) :=
    (hwm.comp measurable_snd).mul (hXm.neg.exp.mul ((hYm.mul hDm).sub hCm))
  have hdwi (r : ℝ) (hr : r ∈ Ioo 0 S) : Integrable (dw r) Q :=
    (integrable_cond_initial_event hEP (hdi r hr)).bdd_mul hwm.aestronglyMeasurable ⟨R, hwN⟩
  apply critical_weighted_expected_lower (P := Q) hS hq₀
    (show 0 ≤ Real.sqrt η * (q₀ * Real.sqrt M₀) by positivity) hz X Yw dw hdm
    (fun r hr => ⟨hYwi r hr, hYmean r hr⟩) hH hdwi
  · intro r hr
    filter_upwards [hQP.ae_le (hPoint r (Ioo_subset_Icc_self hr))] with ω hω
    obtain ⟨hlo, hhi⟩ := hω.2.2.2.2.2
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos (hw₀ ω) hhi⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (hw₀ ω))
    dsimp only [Yw]
    ring_nf
    rfl
  · intro r hr
    have hEvol := U.frozen_pair_weighted_product_initial_event hη ha haH hHT hf hfI V hp hq hpI hqI
      hFreezeP hFreezeQ h hD hGD hφ hφI hφ₀ hB hOrder hSpatial L hL hLc hMass
      (fun r hr => (hLi r hr).integrable (by norm_num)) hL₂ hE hEP hmass₀ hL₀ hw hR hw₀ hwB r hr
    simpa only [Yw, dw, d, mul_left_comm (w _)] using hEvol

end SBM

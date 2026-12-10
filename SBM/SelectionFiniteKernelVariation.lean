import SBM.SelectionFiniteKernelRestart
import SBM.KilledHeatComparison

open MeasureTheory Set
open scoped BigOperators

namespace SBM.SelectionFiniteKernelVariation

open SBM SBM.SelectionFinitePointMild SBM.SelectionFiniteKernelComparison
open SBM.SelectionFiniteKernelRestart SBM.SelectionScreenedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

private noncomputable def freeOn (b r y x : ℝ) :=
  if b < r then heatKernel (r-b) (x-y) else 0

private theorem measurable_freeOn {σ : Type*} [MeasurableSpace σ] {b r y x : σ → ℝ}
    (hb : Measurable b) (hr : Measurable r) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p => freeOn (b p) (r p) (y p) (x p)) :=
  (measurable_heatKernel_parameters.comp ((hr.sub hb).prodMk (hx.sub hy))).ite
    (measurableSet_lt hb hr) measurable_const

private theorem measurable_finiteKernel (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {σ : Type*} [MeasurableSpace σ] {b r y x : σ → ℝ}
    (hb : Measurable b) (hr : Measurable r) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p => kernelOn V (b p) (r p) (y p) (x p)) := by
  refine measurable_kernelOn W hV.1 (B := (∑ k, m k)*kernelConstant) ?_ hb hr hy hx
  intro t ht x'
  rw [abs_of_nonneg (hV.2.1 t ht x').1, mul_assoc]
  change V (t,x') ≤ (∑ k, m k) * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹)
  rw [← finiteHeat_kernel_zero_invSqrt ht]
  exact (hV.2.1 t ht x').2.1.trans (finiteHeat_le_zero hm ht x')

private theorem kernel_abs_le_free (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {b : ℝ} (hb : 0 ≤ b) (r y x : ℝ) :
    |kernelOn V b r y x| ≤ freeOn b r y x := by
  by_cases hr : b < r
  · have h := finitePoint_kernel_mem_Icc_free W hm hV hb hr y x
    rw [kernelOn_eq hb hr, abs_of_nonneg h.1, freeOn, if_pos hr]
    exact h.2
  · simp [kernelOn, freeOn, hr]

private theorem integrable_bounded_heat_slice {d : ℝ → ℝ} (hd : Measurable d) {B : ℝ}
    (hB : ∀ y, |d y| ≤ B) {b r : ℝ} (x : ℝ) :
    Integrable (fun y => freeOn b r y x * d y) ∧
      (∫ y, ‖freeOn b r y x * d y‖) ≤ B := by
  by_cases hbr : b < r
  · have hi := (integrable_heatKernel_sub (sub_pos.mpr hbr) x).mul_const B
    have hp (y : ℝ) : ‖freeOn b r y x * d y‖ ≤ heatKernel (r-b) (x-y) * B := by
      rw [freeOn, if_pos hbr, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (hB y) (heatKernel_nonneg ..)
    have hj := hi.mono' ((measurable_freeOn measurable_const measurable_const
      measurable_id measurable_const).mul hd).aestronglyMeasurable (ae_of_all _ hp)
    exact ⟨hj, (integral_mono hj.norm hi hp).trans_eq (by
      rw [integral_mul_const, integral_heatKernel_sub (sub_pos.mpr hbr), one_mul])⟩
  · simpa [freeOn, hbr] using (hB 0 |>.trans' (abs_nonneg (d 0)))

private theorem integrable_bounded_kernel_slice (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {d : ℝ → ℝ} (hd : Measurable d) {B : ℝ} (hB : ∀ y, |d y| ≤ B)
    {b r : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    Integrable (fun y => kernelOn V b r y x * d y) ∧
      (∫ y, ‖kernelOn V b r y x * d y‖) ≤ B := by
  have hfree := integrable_bounded_heat_slice hd hB (b := b) (r := r) x
  have hbnd (y : ℝ) : ‖kernelOn V b r y x * d y‖ ≤ ‖freeOn b r y x * d y‖ := by
    have hk := kernel_abs_le_free W hm hV hb r y x
    have hn := (abs_nonneg _).trans hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have hi := hfree.1.norm.mono' ((measurable_finiteKernel W hm hV measurable_const
    measurable_const measurable_id measurable_const).mul hd).aestronglyMeasurable (ae_of_all _ hbnd)
  exact ⟨hi, (integral_mono hi.norm hfree.1.norm hbnd).trans hfree.2⟩

private theorem integrate_start_slices {ν : Measure ℝ} [IsFiniteMeasure ν]
    {G : ℝ × ℝ → ℝ} (hG : Measurable G) {B : ℝ}
    (h : ∀ᵐ b ∂ν, Integrable (fun y => G (b,y)) ∧ (∫ y, ‖G (b,y)‖) ≤ B) :
    Integrable G (ν.prod volume) ∧ (∫ p, ‖G p‖ ∂(ν.prod volume)) ≤ B * ν.real univ := by
  have hB : Integrable (fun _ : ℝ => B) ν := integrable_const B
  have hn := hG.stronglyMeasurable.norm.integral_prod_right' (ν := (volume : Measure ℝ))
  have hJ : Integrable G (ν.prod volume) := (integrable_prod_iff (μ := ν) (ν := (volume : Measure ℝ)) hG.aestronglyMeasurable).2
    ⟨h.mono fun _ hp => hp.1, hB.mono' hn.aestronglyMeasurable (h.mono fun _ hp => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hp.2)⟩
  refine ⟨hJ, ?_⟩
  rw [integral_prod _ hJ.norm]
  exact (integral_mono_ae hJ.integral_norm_prod_left hB (h.mono fun _ hp => hp.2)).trans_eq
    (by simp [mul_comm])

private theorem finite_kernel_positive_mild
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (y x : ℝ) :
    kernelOn V b s y x = freeOn b s y x +
      heatDuhamel (fun q => -(V q * kernelOn V b q.1 y q.2)) a s x := by
  by_cases hs : b < s
  · have hb := ha.trans_le hab
    have h := pointMassHeatSeries_mild (A := -V) (a := b) (T := s) (y := y)
      hV.1.neg (mul_nonneg (Finset.sum_nonneg fun k _ => hm k) (heatKernel_nonneg b 0))
      (show ∀ r ∈ Ioo b s, ∀ u, |(-V) (r,u)| ≤ (∑ k, m k)*heatKernel b 0 from by
        intro r hr u
        have hr' := hb.trans hr.1
        rw [Pi.neg_apply, abs_neg, abs_of_nonneg (hV.2.1 r hr' u).1]
        exact ((hV.2.1 r hr' u).2.1.trans (finiteHeat_le_zero hm hr' u)).trans
          (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone hb hr.1.le)
            (Finset.sum_nonneg fun k _ => hm k))) ⟨hs, le_rfl⟩ x
    rw [kernelOn_eq hb.le hs, freeOn, if_pos hs, finitePointSourceKilledHeatKernel, h]
    congr 1
    unfold heatDuhamel
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      by_cases hr : r ∈ Ioo b s
      · have hr' : r ∈ Ioo a s := ⟨hab.trans_lt hr.1, hr.2⟩
        rw [indicator_of_mem hr, indicator_of_mem hr']
        congr 1
        funext u
        simp only [Pi.neg_apply, neg_mul, kernelOn_eq hb.le hr.1, finitePointSourceKilledHeatKernel]
      · rw [indicator_of_notMem hr]
        by_cases hr' : r ∈ Ioo a s
        · rw [indicator_of_mem hr']
          have hbr : ¬b < r := fun h => hr ⟨h, hr'.2⟩
          simp [kernelOn, hbr, heatFlow]
        · rw [indicator_of_notMem hr']
  · rw [kernelOn, freeOn, if_neg (fun h => hs h.2), if_neg hs, zero_add]
    unfold heatDuhamel
    rw [show (0 : ℝ) = ∫ _r in Ioo a s, (0 : ℝ) by simp]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have hbr : ¬b < r := fun h => hs (h.trans hr.2)
    simp [kernelOn, hbr, heatFlow]


private theorem integral_heatDuhamel_prod {g : ℝ × ℝ → ℝ} {a s x : ℝ}
    (hi : Integrable (fun q => heatKernel (s-q.1) (x-q.2) * g q)
      ((volume.restrict (Ioo a s)).prod volume)) :
    (∫ q, heatKernel (s-q.1) (x-q.2) * g q ∂((volume.restrict (Ioo a s)).prod volume)) =
      heatDuhamel g a s x := by
  rw [integral_prod _ hi, heatDuhamel]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by
    simp only [heatFlow, if_pos (sub_pos.mpr hr.2)]

private theorem bounded_heatDuhamel_prod {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {a s x C : ℝ} (hC : ∀ r ∈ Ioo a s, ∀ y, |g (r,y)| ≤ C) :
    Integrable (fun q => heatKernel (s-q.1) (x-q.2) * g q)
      ((volume.restrict (Ioo a s)).prod volume) := by
  have h := integrate_start_slices (ν := volume.restrict (Ioo a s))
    (G := fun q => freeOn q.1 s q.2 x * g q)
    ((measurable_freeOn measurable_fst measurable_const measurable_snd measurable_const).mul hg)
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      integrable_bounded_heat_slice (hg.comp (measurable_const.prodMk measurable_id)) (hC r hr)
        (b := r) (r := s) x)
  apply h.1.congr
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
    fun q hq => by simp [freeOn, (show q.1 ∈ Ioo a s from hq).2]

/-- The superposition of the physical atomic kernel against a finite
measure of start times solves the forced mild equation. A time atom
represents initial data and the continuous time part represents forcing. -/
private theorem finite_kernel_superposition (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {a T B C : ℝ} (ha : 0 < a) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ b ∂ν, a ≤ b) {d : ℝ × ℝ → ℝ} (hd : Measurable d)
    (hB : ∀ᵐ b ∂ν, ∀ y, |d (b,y)| ≤ B)
    (hC : ∀ r ∈ Ioo a T, ∀ y, |V (r,y)| ≤ C) :
    let u := fun q : ℝ × ℝ => ∫ p, kernelOn V p.1 q.1 p.2 q.2 * d p ∂(ν.prod volume)
    Measurable u ∧ (∀ r x, |u (r,x)| ≤ B * ν.real univ) ∧
    ∀ s ∈ Icc a T, ∀ x, u (s,x) =
      (∫ p, freeOn p.1 s p.2 x * d p ∂(ν.prod volume)) +
        heatDuhamel (fun q => -(V q * u q)) a s x := by
  let K (q p : ℝ × ℝ) := kernelOn V p.1 q.1 p.2 q.2 * d p
  let F (q p : ℝ × ℝ) := freeOn p.1 q.1 p.2 q.2 * d p
  let π := ν.prod (volume : Measure ℝ)
  have hKm : Measurable (fun qp : (ℝ × ℝ) × (ℝ × ℝ) => K qp.1 qp.2) :=
    (measurable_finiteKernel W hm hV measurable_snd.fst measurable_fst.fst
      measurable_snd.snd measurable_fst.snd).mul (hd.comp measurable_snd)
  have hFm : Measurable (fun qp : (ℝ × ℝ) × (ℝ × ℝ) => F qp.1 qp.2) :=
    (measurable_freeOn measurable_snd.fst measurable_fst.fst
      measurable_snd.snd measurable_fst.snd).mul (hd.comp measurable_snd)
  have hK (q : ℝ × ℝ) := integrate_start_slices (ν := ν) (G := K q)
    (hKm.comp (measurable_const.prodMk measurable_id)) ((hν.and hB).mono fun b hb =>
      integrable_bounded_kernel_slice W hm hV (hd.comp (measurable_const.prodMk measurable_id))
        hb.2 (ha.le.trans hb.1) (r := q.1) q.2)
  have hF (q : ℝ × ℝ) := integrate_start_slices (ν := ν) (G := F q)
    (hFm.comp (measurable_const.prodMk measurable_id)) (hB.mono fun b hb =>
      integrable_bounded_heat_slice (hd.comp (measurable_const.prodMk measurable_id))
        hb (b := b) (r := q.1) q.2)
  let u (q : ℝ × ℝ) := ∫ p, K q p ∂π
  change Measurable u ∧ _ ∧ _
  refine ⟨hKm.stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_⟩
  · exact fun r x => abs_integral_le_integral_abs.trans (by
      simpa only [Real.norm_eq_abs] using (hK (r,x)).2)
  intro s hs x
  let νs := (volume.restrict (Ioo a s)).prod (volume : Measure ℝ)
  let L (qp : (ℝ × ℝ) × (ℝ × ℝ)) := heatKernel (s-qp.1.1) (x-qp.1.2) *
    (-(V qp.1) * K qp.1 qp.2)
  have hLm : Measurable L :=
    (measurable_heatKernel_parameters.comp
      ((measurable_const.sub measurable_fst.fst).prodMk
        (measurable_const.sub measurable_fst.snd))).mul ((hV.1.comp measurable_fst).neg.mul hKm)
  have hLi : Integrable L (νs.prod π) := by
    refine (integrable_prod_iff (μ := νs) (ν := π) hLm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun q => by simpa only [L, mul_assoc] using
        ((hK q).1.const_mul (heatKernel (s-q.1) (x-q.2) * -(V q)))
    · refine (bounded_heatDuhamel_prod (a := a) (s := s) (x := x) (C := C * (B * ν.real univ))
        (measurable_const (a := C * (B * ν.real univ)))
        (fun r hr y => ?_)).mono' (hLm.stronglyMeasurable.norm.integral_prod_right' (ν := π)).aestronglyMeasurable ?_
      · have hC₀ := (abs_nonneg _).trans (hC r ⟨hr.1, hr.2.trans_le hs.2⟩ y)
        have hB₀ := (integral_nonneg fun p => norm_nonneg (K (r,y) p)).trans (hK (r,y)).2
        rw [abs_of_nonneg (mul_nonneg hC₀ hB₀)]
      · exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
          fun q hq => by
            have hq' : q.1 ∈ Ioo a s := hq
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            simp only [L, norm_mul, norm_neg, Real.norm_eq_abs (V q),
              Real.norm_of_nonneg (heatKernel_nonneg _ _), ← mul_assoc, integral_const_mul]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hC q.1 ⟨hq'.1, hq'.2.trans_le hs.2⟩ q.2)
              (hK q).2 (integral_nonneg fun _ => norm_nonneg _) ((abs_nonneg _).trans
                (hC q.1 ⟨hq'.1, hq'.2.trans_le hs.2⟩ q.2))) (heatKernel_nonneg _ _) |>.trans_eq (by ring)
  have hJ : Integrable (fun q => heatKernel (s-q.1) (x-q.2) * -(V q * u q)) νs := by
    convert hLi.integral_prod_left using 1
    funext q
    simp only [L, ← mul_assoc, integral_const_mul, u]; ring
  have hEq : ∀ᵐ p ∂π, K (s,x) p = F (s,x) p + ∫ q, L (q,p) ∂νs := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν, hLi.prod_left_ae] with p hp hI
    have e := finite_kernel_positive_mild hm hV ha hp (s := s) p.2 x
    have hg : Integrable (fun q : ℝ × ℝ => heatKernel (s-q.1) (x-q.2) *
        (-(V q * kernelOn V p.1 q.1 p.2 q.2) * d p)) νs := by
      convert hI using 1
      funext q
      simp only [L, K]
      ring
    have hconv := integral_heatDuhamel_prod hg
    have hmul : heatDuhamel (fun q => -(V q * kernelOn V p.1 q.1 p.2 q.2) * d p) a s x =
        heatDuhamel (fun q => -(V q * kernelOn V p.1 q.1 p.2 q.2)) a s x * d p := by
      unfold heatDuhamel
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      simp only [heatFlow, if_pos (sub_pos.mpr hr.2), ← integral_mul_const, mul_assoc]
    have hL : (∫ q, L (q,p) ∂νs) =
        heatDuhamel (fun q => -(V q * kernelOn V p.1 q.1 p.2 q.2)) a s x * d p := by
      rw [← hmul, ← hconv]
      apply integral_congr_ae
      exact ae_of_all _ fun q => by simp only [L, K]; ring
    simp only [K, F, e, hL, add_mul]
  calc
    u (s,x) = ∫ p, F (s,x) p + ∫ q, L (q,p) ∂νs ∂π := integral_congr_ae hEq
    _ = (∫ p, F (s,x) p ∂π) + ∫ q, ∫ p, L (q,p) ∂π ∂νs := by
      rw [integral_add (hF (s,x)).1 hLi.integral_prod_right, ← integral_integral_swap hLi]
    _ = _ := by
      rw [← integral_heatDuhamel_prod hJ]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun q => by simp only [L, ← mul_assoc, integral_const_mul, u]; ring


private theorem split_start_integral {K : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    {a s T : ℝ} (hs : s ≤ T)
    (hK : ∀ b ≥ s, ∀ y, K (b,y) = 0)
    (hi : Integrable (fun p => K p * (if p.1 = a then f p.2 else g p))
      ((Measure.dirac a + volume.restrict (Ioo a T)).prod volume)) :
    (∫ p, K p * (if p.1 = a then f p.2 else g p)
      ∂((Measure.dirac a + volume.restrict (Ioo a T)).prod volume)) =
    (∫ y, K (a,y) * f y) +
      (∫ p, K p * g p ∂((volume.restrict (Ioo a s)).prod volume)) := by
  let Q := fun p : ℝ × ℝ => K p * (if p.1 = a then f p.2 else g p)
  let ν := (volume : Measure ℝ).restrict (Ioo a T)
  have hq := integrable_add_measure.mp (show Integrable Q ((Measure.dirac a).prod volume + ν.prod volume)
    by rw [← Measure.add_prod]; exact hi)
  change (∫ p, Q p ∂((Measure.dirac a + ν).prod volume)) = _
  rw [Measure.add_prod, integral_add_measure hq.1 hq.2, integral_prod _ hq.1, integral_dirac]
  have hsub : Ioo a s ⊆ Ioo a T := Ioo_subset_Ioo_right hs
  have hob : (volume.restrict (Ioo a s)).prod (volume : Measure ℝ) ≤ ν.prod volume := by
    rw [Measure.restrict_prod_eq_prod_univ, show ν = volume.restrict (Ioo a T) from rfl,
      Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono_set _ (Set.prod_mono hsub Subset.rfl)
  have hnew : Integrable (fun p => K p * g p) ((volume.restrict (Ioo a s)).prod volume) := by
    apply (hq.2.mono_measure hob).congr
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
      fun p hp => by have hp' : p.1 ∈ Ioo a s := hp; simp [Q, hp'.1.ne']
  rw [integral_prod _ hq.2, integral_prod _ hnew]
  simp only [Q]
  congr 1
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    by_cases hb : b ∈ Ioo a s
    · rw [indicator_of_mem (hsub hb), indicator_of_mem hb]
      simp [hb.1.ne']
    · rw [indicator_of_notMem hb]
      by_cases hc : b ∈ Ioo a T
      · rw [indicator_of_mem hc]
        have ht : s ≤ b := le_of_not_gt (fun h => hb ⟨hc.1,h⟩)
        simp [hK b ht]
      · rw [indicator_of_notMem hc]

private theorem forced_mild_difference_zero {V g w u : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hV : Measurable V) (hg : Measurable g) (hw : Measurable w) (hu : Measurable u)
    {a T C G M N : ℝ} (haT : a ≤ T) (hC : 0 ≤ C)
    (hVb : ∀ r ∈ Ioo a T, ∀ y, V (r,y) ∈ Icc 0 C)
    (hgb : ∀ r ∈ Ioo a T, ∀ y, |g (r,y)| ≤ G)
    (hwb : ∀ r ∈ Icc a T, ∀ y, |w (r,y)| ≤ M)
    (hub : ∀ r ∈ Icc a T, ∀ y, |u (r,y)| ≤ N)
    (hwEq : ∀ r ∈ Icc a T, ∀ y,
      w (r,y) = heatFlow f (r-a) y + heatDuhamel (fun p => -(V p*w p) + g p) a r y)
    (huEq : ∀ r ∈ Icc a T, ∀ y,
      u (r,y) = heatFlow f (r-a) y + heatDuhamel (fun p => -(V p*u p) + g p) a r y) :
    ∀ r ∈ Icc a T, ∀ x, w (r,x) = u (r,x) := by
  let d := fun p => w p - u p
  have hdEq (r : ℝ) (hr : r ∈ Icc a T) (x : ℝ) :
      d (r,x) = heatFlow (fun _ => 0) (r-a) x + heatDuhamel (fun p => -(V p*d p)) a r x := by
    have hv (s : ℝ) (hs : s ∈ Ioo a r) (y : ℝ) := hVb s ⟨hs.1,hs.2.trans_le hr.2⟩ y
    have hh (s : ℝ) (hs : s ∈ Ioo a r) (y : ℝ) := hgb s ⟨hs.1,hs.2.trans_le hr.2⟩ y
    have h₁ (s : ℝ) (hs : s ∈ Ioo a r) (y : ℝ) : |-(V (s,y) * w (s,y)) + g (s,y)| ≤ C*M+G := by
      refine (abs_add_le ..).trans (add_le_add ?_ (hh s hs y))
      rw [abs_neg, abs_mul, abs_of_nonneg (hv s hs y).1]
      exact mul_le_mul (hv s hs y).2 (hwb s ⟨hs.1.le,hs.2.le.trans hr.2⟩ y) (abs_nonneg _) hC
    have h₂ (s : ℝ) (hs : s ∈ Ioo a r) (y : ℝ) : |-(V (s,y) * u (s,y)) + g (s,y)| ≤ C*N+G := by
      refine (abs_add_le ..).trans (add_le_add ?_ (hh s hs y))
      rw [abs_neg, abs_mul, abs_of_nonneg (hv s hs y).1]
      exact mul_le_mul (hv s hs y).2 (hub s ⟨hs.1.le,hs.2.le.trans hr.2⟩ y) (abs_nonneg _) hC
    have he : (fun p => -(V p*d p)) =
        (fun p => (-(V p*w p) + g p) - (-(V p*u p) + g p)) := by
      funext p
      dsimp [d]
      ring
    rw [he, heatDuhamel_sub_bounded ((hV.mul hw).neg.add hg) ((hV.mul hu).neg.add hg) h₁ h₂,
      show heatFlow (fun _ => 0) (r-a) x = 0 by simp [heatFlow]]
    change w (r,x) - u (r,x) = _
    rw [hwEq r hr, huEq r hr]
    ring
  have hu₀ := abs_mildHeat_killing_le_heatFlow (f := fun _ => 0) measurable_const
    (hw.sub hu) hV haT (show 0 < C+1 by linarith) (M := 0) (B := M+N)
    (fun _ => by simp)
    (fun r hr y => (abs_sub ..).trans (add_le_add (hwb r hr y) (hub r hr y)))
    (fun r hr y => ⟨(hVb r hr y).1, (hVb r hr y).2.trans (by linarith)⟩) hdEq
  intro r hr x
  have hh := hu₀ r hr x
  simp [heatFlow] at hh
  exact sub_eq_zero.mp hh

private theorem heatDuhamel_add_bounded {g k : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hk : Measurable k) {a s G K : ℝ}
    (hG : ∀ r ∈ Ioo a s, ∀ y, |g (r,y)| ≤ G)
    (hK : ∀ r ∈ Ioo a s, ∀ y, |k (r,y)| ≤ K) (x : ℝ) :
    heatDuhamel (fun p => g p+k p) a s x = heatDuhamel g a s x + heatDuhamel k a s x := by
  have he : heatDuhamel (fun p => -k p) a s x = -heatDuhamel k a s x := by
    unfold heatDuhamel
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp [heatFlow, sub_pos.mpr hr.2, integral_neg]
  simpa only [sub_neg_eq_add, he] using heatDuhamel_sub_bounded hg hk.neg hG
    (fun r hr y => by simpa only [abs_neg] using hK r hr y) x

private theorem finite_kernel_forced_variation (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {a T C B M : ℝ} (ha : 0 < a) (hat : a < T) (hC : 0 ≤ C)
    (hVb : ∀ r ∈ Ioo a T, ∀ y, V (r,y) ∈ Icc 0 C)
    {f : ℝ → ℝ} (hf : Measurable f) (hfb : ∀ y, |f y| ≤ B)
    {g w : ℝ × ℝ → ℝ} (hg : Measurable g) (hw : Measurable w)
    (hgb : ∀ r ∈ Ioo a T, ∀ y, |g (r,y)| ≤ B)
    (hwb : ∀ r ∈ Icc a T, ∀ y, |w (r,y)| ≤ M)
    (hwEq : ∀ r ∈ Icc a T, ∀ y,
      w (r,y) = heatFlow f (r-a) y + heatDuhamel (fun p => -(V p*w p) + g p) a r y)
    (x : ℝ) :
    w (T,x) = (∫ y, kernelOn V a T y x * f y) +
      ∫ p, kernelOn V p.1 T p.2 x * g p ∂((volume.restrict (Ioc a T)).prod volume) := by
  let ν := Measure.dirac a + (volume : Measure ℝ).restrict (Ioo a T)
  let d := fun p : ℝ × ℝ => if p.1 = a then f p.2 else g p
  have hd : Measurable d :=
    (hf.comp measurable_snd).ite (measurableSet_eq_fun measurable_fst measurable_const) hg
  have hν : ∀ᵐ b ∂ν, a ≤ b := by
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
    · simp
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hb => hb.1.le
  have hB : ∀ᵐ b ∂ν, ∀ y, |d (b,y)| ≤ B := by
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
    · simpa [d] using hfb
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun b hb y => by
        simpa [d, hb.1.ne'] using hgb b hb y
  let v := fun q : ℝ × ℝ => ∫ p, kernelOn V p.1 q.1 p.2 q.2 * d p ∂(ν.prod volume)
  obtain ⟨hvm, hvb, hvEq⟩ := finite_kernel_superposition W hm hV ha hν hd hB
    (fun r hr y => by rw [abs_of_nonneg (hVb r hr y).1]; exact (hVb r hr y).2)
  let u := fun q : ℝ × ℝ => if a < q.1 then v q else f q.2
  have hu : Measurable u :=
    hvm.ite (measurableSet_lt measurable_const measurable_fst) (hf.comp measurable_snd)
  have hB₀ := (abs_nonneg _).trans (hfb 0)
  let N := B + B * ν.real univ
  have hub (r : ℝ) (_hr : r ∈ Icc a T) (y : ℝ) : |u (r,y)| ≤ N := by
    by_cases hr : a < r
    · simp only [u, if_pos hr]
      exact (hvb r y).trans (le_add_of_nonneg_left hB₀)
    · simp only [u, if_neg hr]
      exact (hfb y).trans (le_add_of_nonneg_right (mul_nonneg hB₀ measureReal_nonneg))
  have huEq (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) :
      u (r,y) = heatFlow f (r-a) y + heatDuhamel (fun p => -(V p*u p) + g p) a r y := by
    rcases hr.1.eq_or_lt with he | hlt
    · subst r
      simp [u, heatFlow, heatDuhamel]
    have hF : Integrable (fun p => freeOn p.1 r p.2 y * d p) (ν.prod volume) :=
      (integrate_start_slices
        ((measurable_freeOn measurable_fst measurable_const measurable_snd measurable_const).mul hd)
        (hB.mono fun b hb => integrable_bounded_heat_slice
          (hd.comp (measurable_const.prodMk measurable_id)) hb (b := b) (r := r) y)).1
    have hsplit := split_start_integral hr.2 (K := fun p => freeOn p.1 r p.2 y)
      (fun b hb y => by simp [freeOn, not_lt.mpr hb]) hF
    have hD := bounded_heatDuhamel_prod (x := y) hg
      (fun s hs y => hgb s ⟨hs.1, hs.2.trans_le hr.2⟩ y)
    have hD' : (∫ p, freeOn p.1 r p.2 y * g p ∂((volume.restrict (Ioo a r)).prod volume)) =
        heatDuhamel g a r y := by
      rw [← integral_heatDuhamel_prod hD]
      apply integral_congr_ae
      exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
        fun p hp => by simp [freeOn, (show p.1 ∈ Ioo a r from hp).2]
    have hVd : heatDuhamel (fun p => -(V p*v p)) a r y =
        heatDuhamel (fun p => -(V p*u p)) a r y := by
      unfold heatDuhamel
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp [u, hs.1]
    have hsum := heatDuhamel_add_bounded (a := a) (s := r) ((hV.1.mul hu).neg) hg
      (G := C * N)
      (fun s hs y => by
        have hVs := hVb s ⟨hs.1,hs.2.trans_le hr.2⟩ y
        rw [abs_neg, abs_mul, abs_of_nonneg hVs.1]
        exact mul_le_mul hVs.2 (hub s ⟨hs.1.le,hs.2.le.trans hr.2⟩ y) (abs_nonneg _) hC)
      (fun s hs y => hgb s ⟨hs.1,hs.2.trans_le hr.2⟩ y) y
    have hv : v (r,y) = _ := hvEq r hr y
    change v (r,y) = (∫ p, freeOn p.1 r p.2 y * d p ∂(ν.prod volume)) +
      heatDuhamel (fun p => -(V p*v p)) a r y at hv
    rw [show u (r,y) = v (r,y) by simp [u,hlt], hv, hsplit, hD', hVd, hsum,
      heatFlow, if_pos (sub_pos.mpr hlt)]
    simp only [freeOn, if_pos hlt]
    ring
  have hWu := forced_mild_difference_zero hV.1 hg hw hu hat.le hC hVb hgb hwb hub hwEq huEq
    T ⟨hat.le,le_rfl⟩ x
  rw [hWu, show u (T,x) = v (T,x) by simp [u,hat]]
  have hK : Integrable (fun p => kernelOn V p.1 T p.2 x * d p) (ν.prod volume) :=
    (integrate_start_slices
      ((measurable_finiteKernel W hm hV measurable_fst measurable_const measurable_snd
        measurable_const).mul hd)
      ((hν.and hB).mono fun b hb => integrable_bounded_kernel_slice W hm hV
        (hd.comp (measurable_const.prodMk measurable_id)) hb.2 (ha.le.trans hb.1) (r := T) x)).1
  rw [show v (T,x) = _ from split_start_integral le_rfl (K := fun p => kernelOn V p.1 T p.2 x)
    (fun b hb y => by simp [kernelOn, not_lt.mpr hb]) hK,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- On every positive slab the difference of the two actual zero-start
atomic kernels is propagated by the perturbed kernel. The forcing has
the sign opposite to the potential change. -/
theorem finitePoint_zero_kernel_sub_variation (W : PhysicalBridgeDrivingLaw μ)
    {m n z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) (hn : ∀ k, 0 ≤ n k)
    {U V : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U) (hV : IsFinitePointLimit n z V)
    {a t : ℝ} (ha : 0 < a) (hat : a < t) (y x : ℝ) :
    kernelOn V 0 t y x - kernelOn U 0 t y x =
      (∫ b, kernelOn V a t b x * (kernelOn V 0 a y b - kernelOn U 0 a y b)) -
      ∫ p, kernelOn V p.1 t p.2 x *
        ((V p-U p) * kernelOn U 0 p.1 y p.2) ∂((volume.restrict (Ioc a t)).prod volume) := by
  let D := fun p : ℝ × ℝ => kernelOn U 0 p.1 y p.2
  let E := fun p : ℝ × ℝ => kernelOn V 0 p.1 y p.2
  let w := fun p => E p - D p
  let g := fun p => -((V p-U p)*D p)
  let f := fun b => w (a,b)
  let R := heatKernel a 0
  let C := (∑ k, n k)*R
  let A := (∑ k, m k)*R
  have hcap {l : ι → ℝ} (hl : ∀ k, 0 ≤ l k)
      {P : ℝ × ℝ → ℝ} (hP : IsFinitePointLimit l z P)
      (r : ℝ) (hr : a ≤ r) (b : ℝ) : P (r,b) ∈ Icc 0 ((∑ k, l k)*R) := by
    have hr' := ha.trans_le hr
    exact ⟨(hP.2.1 r hr' b).1, ((hP.2.1 r hr' b).2.1.trans (finiteHeat_le_zero hl hr' b)).trans
      (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone ha hr) (Finset.sum_nonneg fun k _ => hl k))⟩
  have hR : 0 ≤ R := heatKernel_nonneg _ _
  have hC : 0 ≤ C := mul_nonneg (Finset.sum_nonneg fun k _ => hn k) hR
  have hA : 0 ≤ A := mul_nonneg (Finset.sum_nonneg fun k _ => hm k) hR
  have hD : Measurable D :=
    measurable_finiteKernel W hm hU measurable_const measurable_fst measurable_const measurable_snd
  have hE : Measurable E :=
    measurable_finiteKernel W hn hV measurable_const measurable_fst measurable_const measurable_snd
  have hw : Measurable w := hE.sub hD
  have hg : Measurable g := ((hV.1.sub hU.1).mul hD).neg
  have hf : Measurable f := hw.comp (measurable_const.prodMk measurable_id)
  have hDb (r : ℝ) (hr : a ≤ r) (b : ℝ) : |D (r,b)| ≤ R := by
    have hr' := ha.trans_le hr
    exact (kernel_abs_le_free W hm hU le_rfl r y b).trans
      (by simpa [freeOn, hr'] using (heatKernel_le_at_zero hr' (b-y)).trans (heatKernel_zero_antitone ha hr))
  have hEb (r : ℝ) (hr : a ≤ r) (b : ℝ) : |E (r,b)| ≤ R := by
    have hr' := ha.trans_le hr
    exact (kernel_abs_le_free W hn hV le_rfl r y b).trans
      (by simpa [freeOn, hr'] using (heatKernel_le_at_zero hr' (b-y)).trans (heatKernel_zero_antitone ha hr))
  have hwb (r : ℝ) (hr : a ≤ r) (b : ℝ) : |w (r,b)| ≤ R+R :=
    (abs_sub ..).trans (add_le_add (hEb r hr b) (hDb r hr b))
  have hgb (r : ℝ) (hr : a ≤ r) (b : ℝ) : |g (r,b)| ≤ (C+A)*R := by
    have hv := hcap hn hV r hr b
    have hu := hcap hm hU r hr b
    dsimp only [g]
    rw [abs_neg, abs_mul]
    exact mul_le_mul ((abs_sub ..).trans (by
      rw [abs_of_nonneg hv.1, abs_of_nonneg hu.1]
      exact add_le_add hv.2 hu.2)) (hDb r hr b) (abs_nonneg _) (add_nonneg hC hA)
  have hEq (r : ℝ) (hr : r ∈ Icc a t) (b : ℝ) :
      w (r,b) = heatFlow f (r-a) b + heatDuhamel (fun p => -(V p*w p)+g p) a r b := by
    rcases hr.1.eq_or_lt with he | hlt
    · subst r
      simp [f, heatFlow, heatDuhamel]
    simpa only [w, E, D, f, g, ← sub_eq_add_neg] using
      finitePoint_zero_kernel_sub_restart W hm hn hU hV ha hlt y b
  have hvariation := finite_kernel_forced_variation W hn hV ha hat hC
    (fun r hr b => hcap hn hV r hr.1.le b) hf
    (B := (R+R) + (C+A)*R)
    (fun b => (hwb a le_rfl b).trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg hC hA) hR)))
    hg hw (fun r hr b => (hgb r hr.1.le b).trans (le_add_of_nonneg_left (add_nonneg hR hR)))
    (fun r hr b => hwb r hr.1 b) hEq x
  simpa only [w, E, D, f, g, ← neg_mul_eq_mul_neg, integral_neg, ← sub_eq_add_neg] using hvariation

/-- The physical (L^1) strength derivative at an atom, including distinct
atom indices, with its mixed killed-kernel formula. -/
theorem finitePoint_hasDerivWithinAt_mixed [DecidableEq ι]
    (W : PhysicalBridgeDrivingLaw μ) {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (i j : ι) {t : ℝ} (ht : 0 < t)
    {U : ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ h ≥ -(m j), IsFinitePointLimit (Function.update m j (m j+h)) z (U h))
    {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hP : ∀ h ≥ -(m j), ((P h : ℝ → ℝ) =ᵐ[volume] fun x => kernelOn (U h) 0 t (z i) x)) :
    ∃ M : ℝ →₁[(volume : Measure ℝ)] ℝ, HasDerivWithinAt P (-M) (Ici (-(m j))) 0 ∧
      ((M : ℝ → ℝ) =ᵐ[volume]
        SBM.SelectionSemigroupPairing.mixedDuhamel t (fun r x y => kernelOn (U 0) r t y x)
          (fun r y => kernelOn (U 0) 0 r (z i) y) (fun r y => kernelOn (U 0) 0 r (z j) y)) ∧
      ∀ h ≥ -(m j), h ≠ 0 → ‖slope P 0 h - (-M)‖ ≤
        4 * kernelConstant * Real.sqrt t * (Real.exp (2*kernelConstant*Real.sqrt t*|h|) - 1) := by
  apply finitePoint_hasDerivWithinAt_mixed_of_restart W hm i j ht hU hP
  intro h hh _hne a ha x
  have hU₀ : IsFinitePointLimit m z (U 0) := by
    simpa only [add_zero, Function.update_eq_self] using hU 0 (neg_nonpos.mpr (hm j))
  have hmh (k : ι) : 0 ≤ Function.update m j (m j+h) k := by
    by_cases hk : k = j
    · subst k
      simpa using (show 0 ≤ m j+h by linarith)
    · simpa only [Function.update_of_ne hk] using hm k
  have he := finitePoint_zero_kernel_sub_variation W hm hmh hU₀ (hU h hh) ha.1 ha.2 (z i) x
  rw [he, sub_div]
  congr 1 <;> rw [← integral_div] <;> apply integral_congr_ae
  · exact ae_of_all _ fun y => by simp only [div_eq_mul_inv, mul_assoc]
  · exact ae_of_all _ fun p => by simp only [div_eq_mul_inv]; ring

end SBM.SelectionFiniteKernelVariation

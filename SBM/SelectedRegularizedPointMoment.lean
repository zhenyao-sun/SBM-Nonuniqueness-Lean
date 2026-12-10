import SBM.SelectedHeatMeanProfile

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open SBM.SelectionScreenedVariance

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 2300000 in
/-- Selected pointwise second moments of the actual unforced field,
using its selected heat mean, its exact Walsh variance, and a
pathwise bound on the incoming heat pairing. -/
theorem WhiteNoise.selected_regularized_point_secondMoment_le (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ t →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u r y ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E) (hEP : P E ≠ 0)
    (hInit : Integrable (fun p : Ω × ℝ => u p.1 s p.2) ((P[|E]).prod volume))
    (hPos : ∀ r ∈ Icc s t, ∀ y, 0 ≤ᵐ[P[|E]] fun ω => u ω r y)
    (x : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hHeat : ∀ᵐ ω ∂P[|E], |heatFlow (u ω s) (t - s) x| ≤ C) :
    MemLp (fun ω => u ω t x) 2 P[|E] ∧
    (∫ ω, u ω t x ^ 2 ∂P[|E]) ≤
      2 * C ^ 2 + 4 * kernelConstant * Real.sqrt (t - s) *
        heatFlow (fun y => ∫ ω, u ω s y ∂P[|E]) (t - s) x := by
  let Q := P[|E]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  let avg (y : ℝ) := ∫ ω, u ω s y ∂Q
  let H (ω : Ω) := heatFlow (u ω s) (t - s) x
  let r := t - s
  have hr : 0 < r := sub_pos.mpr hst
  have hAvg : Measurable avg :=
    (hu.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).stronglyMeasurable.integral_prod_left'.measurable
  have hAvg₀ (y : ℝ) : 0 ≤ avg y := integral_nonneg_of_ae (hPos s ⟨le_rfl, hst.le⟩ y)
  have hQle : Q ≤ (P E)⁻¹ • P := by
    intro S
    exact mul_le_mul_left' (Measure.restrict_le_self S) _
  have hPoint (v : ℝ) (hvt : v ≤ t) (y : ℝ) :
      Integrable (fun ω => u ω v y) Q ∧
      (∫ ω, |u ω v y| ∂Q) ≤ (P E).toReal⁻¹ * (1 + M) := by
    have hm := hu.comp (measurable_id.prodMk (measurable_const (a := (v, y))))
    have hi := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (hU (v,y) hvt).1).integrable (by norm_num)
    have hs := hi.abs.smul_measure (ENNReal.inv_ne_top.mpr hEP)
    refine ⟨integrable_cond_initial_event hEP hi, (integral_mono_measure hQle
      (ae_of_all _ fun _ => abs_nonneg _) hs).trans ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
    calc
      _ ≤ ∫ ω, 1 + u ω v y ^ 2 ∂P := by
        refine integral_mono hi.abs ((integrable_const _).add (hU (v,y) hvt).1) fun ω => ?_
        change |u ω v y| ≤ 1 + u ω v y ^ 2
        nlinarith only [sq_abs (u ω v y), sq_nonneg (|u ω v y| - 1 / 2)]
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (hU (v,y) hvt).1, integral_const,
          measureReal_univ_eq_one, one_smul]
        exact add_le_add_left (hU (v,y) hvt).2 _
  have hAvgB (y : ℝ) : avg y ≤ (P E).toReal⁻¹ * (1 + M) := by
    have hi := hPoint s hst.le y
    exact (integral_mono hi.1 hi.1.abs (fun _ => le_abs_self _)).trans hi.2
  obtain ⟨N, hN, hEq, hVar⟩ :=
    W.selected_regularized_heat_restart hη hf hB u hu hs hst hM hU hmild hE hEP x
  have hHm : Measurable H := by
    have hG : Measurable (fun y => heatKernel (t - s) (x - y)) :=
      (continuous_heatKernel hr).measurable.comp (measurable_const.sub measurable_id)
    change Measurable (fun ω : Ω => heatFlow (u ω s) (t - s) x)
    simp only [heatFlow, if_pos (sub_pos.mpr hst)]
    exact ((hG.comp measurable_snd).mul
      (hu.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable
  have hH : MemLp H 2 Q := MemLp.of_bound hHm.aestronglyMeasurable C (by
    simpa only [Real.norm_eq_abs] using hHeat)
  let a (p : ℝ × ℝ) := ∫ ω, regularizedCoeff η (u ω (s + p.1) p.2) ^ 2 ∂Q
  have hcomp : Measurable (fun p : Ω × (ℝ × ℝ) =>
      regularizedCoeff η (u p.1 (s + p.2.1) p.2.2) ^ 2) := by
    have hm := hu.comp (measurable_fst.prodMk ((measurable_const (a := s) |>.add measurable_snd.fst).prodMk measurable_snd.snd))
    have hσ : Measurable (regularizedCoeff η) := by unfold regularizedCoeff; fun_prop
    exact (hσ.comp hm).pow_const 2
  have ham : Measurable a := hcomp.stronglyMeasurable.integral_prod_left'.measurable
  have ha₀ (p : ℝ × ℝ) : 0 ≤ a p := integral_nonneg fun _ => sq_nonneg _
  have ha (l : ℝ) (hl : l ∈ Ioo 0 r) (y : ℝ) : a (l,y) ≤ heatFlow avg l y := by
    have hv : s + l ≤ t := by dsimp [r] at hl; linarith [hl.2]
    have hs' : s < s + l := lt_add_of_pos_right _ hl.1
    have hi := (hPoint (s + l) hv y).1
    have hφm := hcomp.comp (measurable_id.prodMk (measurable_const (a := (l, y))))
    have hDom : ∀ᵐ ω ∂Q, regularizedCoeff η (u ω (s + l) y) ^ 2 ≤ u ω (s + l) y :=
      (hPos _ ⟨hs'.le, hv⟩ y).mono fun _ h => regularizedCoeff_sq_le hη h
    have hφi : Integrable (fun ω => regularizedCoeff η (u ω (s + l) y) ^ 2) Q :=
      hi.mono' hφm.aestronglyMeasurable (hDom.mono fun _ h => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact h)
    have hMean := W.selected_regularized_mean_profile hη hf hB u hu hs hs' hM
      (fun p hp => hU p (hp.trans hv))
      (fun v hv' hvt => hmild v hv' (hvt.trans hv)) hE hInit y
    have hlag : s + l - s = l := by ring
    rw [hlag] at hMean
    exact (integral_mono_ae hφi hi hDom).trans_eq hMean
  have hV := (variance_integral_le hAvg hAvg₀ hAvgB ham ha₀ ha hr x).2
  have hVar' : (∫ ω, N ω ^ 2 ∂Q) ≤ 2 * kernelConstant * Real.sqrt r * heatFlow avg r x := by
    rw [hVar]
    let V (v : ℝ) := ∫ y, heatKernel (t - v) (x - y) ^ 2 *
        (∫ ω, regularizedCoeff η (u ω v y) ^ 2 ∂Q)
    change (∫ v in Ioc s t, V v) ≤ _
    rw [← intervalIntegral.integral_of_le hst.le]
    have he := intervalIntegral.integral_comp_add_right
      (a := (0 : ℝ)) (b := r) V s
    have hrel : r + s = t := by dsimp [r]; ring
    rw [zero_add, hrel] at he
    rw [← he, intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
    refine (le_of_eq (setIntegral_congr_fun measurableSet_Ioo (fun l _ => ?_))).trans hV
    unfold V
    rw [add_comm l s, show t - (s + l) = r - l by dsimp [r]; ring]
  have hOut : MemLp (fun ω => u ω t x) 2 Q := (memLp_congr_ae hEq).2 (hH.add hN)
  have hHsq : (∫ ω, H ω ^ 2 ∂Q) ≤ C ^ 2 := by
    refine (integral_mono_ae hH.integrable_sq (integrable_const (C ^ 2)) ?_).trans_eq ?_
    · filter_upwards [hHeat] with ω hω
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    · simp
  refine ⟨hOut, ?_⟩
  have hsquare := integral_mono_ae hOut.integrable_sq
    ((hH.integrable_sq.const_mul 2).add (hN.integrable_sq.const_mul 2)) (by
      filter_upwards [hEq] with ω hω
      change u ω t x ^ 2 ≤ 2 * H ω ^ 2 + 2 * N ω ^ 2
      rw [hω]
      nlinarith only [sq_nonneg (H ω - N ω)])
  change _ ≤ (∫ ω, 2 * H ω ^ 2 + 2 * N ω ^ 2 ∂Q) at hsquare
  rw [integral_add (hH.integrable_sq.const_mul 2) (hN.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hsquare
  exact hsquare.trans ((add_le_add (mul_le_mul_of_nonneg_left hHsq (by norm_num))
    (mul_le_mul_of_nonneg_left hVar' (by norm_num))).trans_eq (by ring))

end SBM

import SBM.SelectedWalshIsometry
import SBM.RegularizedForcedBackwardHeat
import SBM.SelectionInitialLocalization

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The finite second moments of a prescribed field make any spatial
L¹ test integrable jointly in space and probability at a fixed time. -/
theorem PrescribedRegularizedMildOn.integrable_spatial_pairing
    {η T : ℝ} {f : ℝ → ℝ} {b u : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    {r : ℝ} (hr : r ∈ Icc 0 T) {φ : ℝ → ℝ} (hφ : Integrable φ) :
    Integrable (fun p : Ω × ℝ => φ p.2 * u p.1 r p.2) (P.prod volume) := by
  obtain ⟨M, hM, hU⟩ := U.moments
  have hm (x : ℝ) : Measurable (fun ω => u ω r x) :=
    (U.predictable.mono F.predictable_le le_rfl).comp
      (measurable_id.prodMk (measurable_const (a := (r, x))))
  have hi (x : ℝ) : Integrable (fun ω => u ω r x) P :=
    ((memLp_two_iff_integrable_sq (hm x).aestronglyMeasurable).2
      (hU r hr x).1).integrable (by norm_num)
  have hBound (x : ℝ) : (∫ ω, |u ω r x| ∂P) ≤ 1 + M := by
    calc
      _ ≤ ∫ ω, 1 + u ω r x ^ 2 ∂P := by
        refine integral_mono (hi x).abs ((integrable_const _).add (hU r hr x).1) fun ω => ?_
        change |u ω r x| ≤ 1 + u ω r x ^ 2
        nlinarith only [sq_abs (u ω r x), sq_nonneg (|u ω r x| - 1 / 2)]
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (hU r hr x).1, integral_const,
          measureReal_univ_eq_one, one_smul]
        exact add_le_add_left (hU r hr x).2 _
  let V (p : ℝ × Ω) := φ p.1 * u p.2 r p.1
  have hvm : AEStronglyMeasurable V (volume.prod P) :=
    (hφ.aestronglyMeasurable.comp_fst).mul
      (((U.predictable.mono F.predictable_le le_rfl).comp
        (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aestronglyMeasurable)
  have hv : Integrable V (volume.prod P) := by
    apply (integrable_prod_iff hvm).2
    refine ⟨ae_of_all _ (fun x => (hi x).const_mul (φ x)), ?_⟩
    apply (hφ.abs.mul_const (1 + M)).mono' hvm.norm.integral_prod_right'
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [V, Real.norm_eq_abs, abs_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hBound x) (abs_nonneg _)
  exact hv.swap

set_option maxHeartbeats 2000000 in
/-- With the source turned off on the observation interval, the
backward heat pairing is a Walsh martingale. The square of a test
between zero and one is dominated by the test itself, so the second
moment of the terminal error is bounded by the initial pairing. -/
theorem PrescribedRegularizedMildOn.selected_unforced_screen_variance
    {η a t T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t) (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hb₀ : ∀ ω r x, r ∈ Ioc a t → b ω r x = 0)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    (hu₀ : ∀ r ∈ Icc a t, ∀ᵐ ω ∂P[|E], ∀ x, 0 ≤ u ω r x) :
    ∃ N : Ω → ℝ, MemLp N 2 P[|E] ∧
      (∀ᵐ ω ∂P[|E], (∫ x, φ x * u ω t x) =
        (∫ x, heatFlow φ (t - a) x * u ω a x) + N ω) ∧
      (∫ ω, N ω ^ 2 ∂P[|E]) ≤ (t - a) *
        ∫ ω, (∫ x, heatFlow φ (t - a) x * u ω a x) ∂P[|E] := by
  let Q := P[|E]
  let ψ (r x : ℝ) := heatFlow φ (t - r) x
  let Y (r : ℝ) (ω : Ω) := ∫ x, ψ r x * u ω r x
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hPair (r : ℝ) (hr : r ∈ Icc a t) :
      Integrable (fun p : Ω × ℝ => ψ r p.2 * u p.1 r p.2) (P.prod volume) :=
    U.integrable_spatial_pairing ⟨ha.le.trans hr.1, hr.2.trans htT⟩
      (integrable_heatFlow_L1 hφI (t - r))
  have hInit : Integrable (Y a) Q := integrable_cond_initial_event hEP
    (hPair a ⟨le_rfl, hat⟩).integral_prod_left
  have hφB (x : ℝ) : |φ x| ≤ 1 := by rw [abs_of_nonneg (hφ₀ x)]; exact hφ₁ x
  obtain ⟨g, hg, _, hY⟩ := U.exists_forced_backward_heat_process hη ha hat htT
    hf hfI hb hbI hφ hφI hφB
  have hbefore (p : Ω × SpaceTime) (hp : p.2.1 < a) : g.val p = 0 := by
    rw [hg, if_neg (fun h => hp.not_ge h.1)]
  have hN (r : ℝ) : MemLp (W.walshProcess g r) 2 Q :=
    ((W.memLp_walshProcess g r).restrict E).smul_measure (ENNReal.inv_ne_top.mpr hEP)
  have hU (r : ℝ) (hr : r ∈ Icc a t) : Y r =ᵐ[Q] Y a + W.walshProcess g r := by
    filter_upwards [hQ.ae_le (hY r hr)] with ω hω
    have hS : (∫ v in a..r, ∫ x, ψ v x * b ω v x) = 0 := by
      rw [intervalIntegral.integral_of_le hr.1]
      trans ∫ _v in Ioc a r, (0 : ℝ)
      · apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        simp_rw [hb₀ ω v _ ⟨hv.1, hv.2.trans hr.2⟩, mul_zero, integral_zero]
      · exact integral_zero _ _
    simpa only [Y, ψ, hS, add_zero, Pi.add_apply] using hω
  have hW₀ : W.walshProcess g a =ᵐ[Q] 0 := by
    filter_upwards [hU a ⟨le_rfl, hat⟩] with ω hω
    change Y a ω = Y a ω + W.walshProcess g a ω at hω
    change W.walshProcess g a ω = 0
    linarith only [hω]
  have hEY (r : ℝ) (hr : r ∈ Icc a t) :
      Integrable (Y r) Q ∧ (∫ ω, Y r ω ∂Q) = ∫ ω, Y a ω ∂Q := by
    have hI := (hN r).integrable (by norm_num)
    refine ⟨(hInit.add hI).congr (hU r hr).symm, ?_⟩
    rw [integral_congr_ae (hU r hr)]
    change (∫ ω, Y a ω + W.walshProcess g r ω ∂Q) = _
    rw [integral_add hInit hI]
    rw [W.selected_walsh_mean_eq_zero hr.1 hE hEP g hbefore, add_zero]
  let ν := volume.restrict (Ioc a t)
  have hR := integrable_cond_initial_event_prod ν hEP
    (g.integrable_crossRate g (s := a) (t := t) ha.le)
  have hNE : (∫ ω, W.walshProcess g t ω ^ 2 ∂Q) ≤
      (t - a) * ∫ ω, Y a ω ∂Q := by
    have hVar := W.selected_walsh_increment_secondMoment_le ha.le hat hE hEP g
      (B := ∫ ω, Y a ω ∂Q) ?_
    · refine (le_of_eq (integral_congr_ae ?_)).trans hVar
      filter_upwards [hW₀] with ω hω
      simp only [Pi.zero_apply] at hω
      rw [hω, sub_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hR.swap.prod_right_ae] with r hr hi
      have hrt : r ∈ Icc a t := ⟨hr.1.le, hr.2⟩
      obtain ⟨hYI, hEq⟩ := hEY r hrt
      rw [← hEq]
      apply integral_mono_ae hi hYI
      filter_upwards [hu₀ r hrt, hQ.ae_le (hPair r hrt).prod_right_ae] with ω hu hi
      change g.crossRate g ω r ≤ Y r ω
      by_cases h : r < t
      · unfold PredictableL2.crossRate Y
        simp only [hg, if_pos (show a ≤ r ∧ r < t from ⟨hr.1.le, h⟩)]
        apply integral_mono_of_nonneg (ae_of_all _ fun x => mul_self_nonneg _) hi
        apply ae_of_all
        intro x
        have h₀ : 0 ≤ ψ r x := SelectionScreenedVariance.heatFlow_nonneg_of_nonneg hφ₀ _ _
        have h₁ : ψ r x ≤ 1 := (le_abs_self _).trans (abs_heatFlow_le hφ.measurable hφB _ _)
        have hσ := regularizedCoeff_sq_le hη (hu x)
        calc
          _ = ψ r x ^ 2 * regularizedCoeff η (u ω r x) ^ 2 := by ring
          _ ≤ ψ r x * u ω r x :=
            mul_le_mul (by nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)])
              hσ (sq_nonneg _) h₀
      · have he : r = t := le_antisymm hr.2 (le_of_not_gt h)
        subst r
        simp only [PredictableL2.crossRate, hg, lt_self_iff_false, and_false, if_false,
          mul_zero, integral_zero]
        exact integral_nonneg fun x => mul_nonneg
          (SelectionScreenedVariance.heatFlow_nonneg_of_nonneg hφ₀ _ _) (hu x)
  refine ⟨W.walshProcess g t, hN t, ?_, hNE⟩
  filter_upwards [hU t ⟨hat, le_rfl⟩] with ω hω
  simpa only [Y, ψ, sub_self, heatFlow, lt_self_iff_false, if_false, Pi.add_apply] using hω

end SBM

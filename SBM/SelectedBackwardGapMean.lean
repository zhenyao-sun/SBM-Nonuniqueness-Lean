import SBM.RegularizedResponseBackwardHeat
import SBM.FrozenInitialConditioning
import SBM.StoppedSpatialPrimitive

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale
open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- An active Walsh integrand that vanishes before the selected start
has zero subsequent expectation under the original selected law. -/
theorem WhiteNoise.selected_walsh_mean_eq_zero (W : WhiteNoise F)
    {a t : ℝ} (hat : a ≤ t) {E : Set Ω} (hE : MeasurableSet[F.filtration a] E)
    (hEP : P E ≠ 0) (g : PredictableL2 F) (hg : ∀ p, p.2.1 < a → g.val p = 0) :
    (∫ ω, W.walshProcess g t ω ∂P[|E]) = 0 := by
  let Q := P[|E]
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hBefore : ∀ᵐ p ∂noiseProductMeasure P, p.2.1 ≠ a :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun
      (measurable_fst.comp measurable_snd)
      (measurable_const : Measurable (fun _ : Ω × SpaceTime => a))).compl)).2
      (ae_of_all _ fun _ => ae_time_ne a)
  have hG₀ : (g.restrictTime a).val =ᵐ[noiseProductMeasure P] 0 := by
    filter_upwards [hBefore] with p hp
    change (timeCut Ω a).indicator g.val p = _
    by_cases h : p ∈ timeCut Ω a
    · exact (indicator_of_mem h _).trans (hg p (lt_of_le_of_ne h.2.1.2 hp))
    · exact indicator_of_notMem h _
  have hWal₀ : W.walshProcess g a =ᵐ[P] 0 := by
    have he : W.walshIntegral.integral (g.restrictTime a) = 0 := by
      simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 g g (g.restrictTime a)
        (hG₀.trans (ae_of_all _ fun _ => by simp))
    exact (W.walshProcess_ae_eq g a).trans (he ▸ Lp.coeFn_zero ℝ 2 P)
  have hM := (W.walshProcess_martingale g).setIntegral_eq hat hE
  change (∫ ω, W.walshProcess g t ω ∂((P E)⁻¹ • P.restrict E)) = 0
  rw [integral_smul_measure, ← hM, integral_congr_ae (ae_restrict_of_ae hWal₀)]
  change (P E)⁻¹.toReal • (∫ _ in E, (0 : ℝ) ∂P) = 0
  rw [integral_zero, smul_zero]

set_option maxHeartbeats 2100000 in
/-- Exact expected backward heat pairing for the initial plus/minus
gap, under a start-measurable selection event. -/
theorem PrescribedRegularizedMildOn.selected_backward_gap_mean
    {η a t : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η t f b u)
    (V : PrescribedRegularizedMildOn W η t f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    let Q := P[|E]
    (∀ᵐ ω ∂Q, ∀ᵐ x ∂volume, u ω a x = v ω a x) →
    (∫ ω, (∫ x, φ x * (u ω t x - v ω t x)) ∂Q) =
      ∫ ω, (∫ r in a..t, ∫ x, heatFlow φ (t - r) x * (b ω r x - c ω r x)) ∂Q := by
  intro Q hAgree
  let Qc : Measure Ω := Q
  have hQ : Qc ≪ P := cond_absolutelyContinuous
  let ψ (r x : ℝ) := heatFlow φ (t - r) x
  let J (r : ℝ) (ω : Ω) := ∫ x, ψ r x * (u ω r x - v ω r x)
  let S (ω : Ω) := ∫ r in a..t, ∫ x, ψ r x * (b ω r x - c ω r x)
  obtain ⟨g, hg, _, hJ⟩ := U.exists_response_backward_heat_process hη ha hat le_rfl hf hfI
    V V V hb hc hc hc hbi hci hci hci hφ hφI hB
  have hPre (p : Ω × SpaceTime) (hp : p.2.1 < a) : g.val p = 0 := by
    rw [hg, if_neg (fun h => hp.not_ge h.1)]
  have hN₀ := W.selected_walsh_mean_eq_zero hat hE hEP g hPre
  have hInit : ∀ᵐ ω ∂Qc, J a ω = 0 := by
    filter_upwards [hAgree] with ω hw
    exact (integral_congr_ae (hw.mono fun x hx => by
      change ψ a x * (u ω a x - v ω a x) = 0
      rw [hx, sub_self, mul_zero])).trans (integral_zero _ _)
  have hEq : J t =ᵐ[Qc] fun ω => W.walshProcess g t ω + S ω := by
    filter_upwards [hQ.ae_le (hJ t ⟨hat, le_rfl⟩), hInit] with ω he h₀
    have he' : J t ω = J a ω + W.walshProcess g t ω + S ω := by
      simpa only [J, S, ψ, sub_self, add_zero] using he
    rw [he', h₀, zero_add]
  have hS : Integrable S Qc := by
    let ν := volume.restrict (Ioc a t)
    let f (p : Ω × SpaceTime) := ψ p.2.1 p.2.2 * (b p.1 p.2.1 p.2.2 - c p.1 p.2.1 p.2.2)
    have hψ : Measurable (fun p : SpaceTime => ψ p.1 p.2) :=
      (measurable_heatFlow_pair hφ.measurable).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    have hi : Integrable f (P.prod intensity) :=
      (hbi.sub hci).bdd_mul (hψ.comp measurable_snd).aestronglyMeasurable ⟨B, fun p => by
        rw [Real.norm_eq_abs]
        exact abs_heatFlow_le hφ.measurable hB _ _⟩
    have hν : intensity.restrict (Ioc a t ×ˢ (univ : Set ℝ)) = ν.prod volume :=
      intensity_restrict_interval ha.le
    have hProd : Integrable f (P.prod (ν.prod volume)) := by
      rw [← hν]
      refine hi.mono_measure (Measure.le_iff.mpr fun A hA => ?_)
      rw [Measure.prod_apply hA, Measure.prod_apply hA]
      exact lintegral_mono fun _ => Measure.restrict_le_self _
    apply integrable_cond_initial_event hEP
    refine hProd.integral_prod_left.congr ?_
    filter_upwards [hProd.prod_right_ae] with ω hw
    change (∫ p, f (ω,p) ∂ν.prod volume) = S ω
    rw [integral_prod _ hw]
    exact (intervalIntegral.integral_of_le hat).symm
  have hNi : Integrable (W.walshProcess g t) Qc :=
    integrable_cond_initial_event hEP ((W.walshProcess_martingale g).integrable t)
  have he : (∫ ω, J t ω ∂Qc) = ∫ ω, S ω ∂Qc := by
    rw [integral_congr_ae hEq, integral_add hNi hS, hN₀, zero_add]
  simpa only [J, ψ, sub_self, heatFlow, lt_self_iff_false, if_false] using he

end SBM

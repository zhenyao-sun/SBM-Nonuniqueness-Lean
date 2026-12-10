import SBM.TiltedCompensation
import SBM.TestedSourceHistory
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SBM.SelectionReciprocalPrimitive

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- A conditional density pays for the reciprocal in the absolute
cross rate. Truncation permits an unbounded terminal likelihood. -/
private theorem integrable_div_likelihood_slice
    (ℱ : Filtration ℝ mΩ) (r : ℝ) {L d g : Ω → ℝ}
    (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1)
    (hd : StronglyMeasurable[ℱ r] d) (hg : StronglyMeasurable[ℱ r] g)
    (hcond : d =ᵐ[P] P[L | ℱ r]) (hgi : Integrable g P) :
    Integrable (fun ω => g ω / d ω) (likelihoodMeasure P L) ∧
      (∫ ω, ‖g ω / d ω‖ ∂likelihoodMeasure P L) ≤ ∫ ω, ‖g ω‖ ∂P := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  let b := fun ω => g ω / d ω
  have hbm : Measurable[ℱ r] b := hg.measurable.div hd.measurable
  let f (n : ℕ) (ω : Ω) := min (n : ℝ) ‖b ω‖
  have hfm (n : ℕ) : Measurable[ℱ r] (f n) := by
    letI : MeasurableSpace Ω := ℱ r
    exact measurable_const.min hbm.norm
  have hf₀ (n : ℕ) (ω : Ω) : 0 ≤ f n ω := le_min (Nat.cast_nonneg n) (norm_nonneg _)
  have hf (n : ℕ) : Integrable (f n) Q := by
    apply (integrable_const (n : ℝ)).mono'
      ((hfm n).mono (ℱ.le r) le_rfl).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hf₀ n ω)]
      exact min_le_left _ _
  have hLf (n : ℕ) : Integrable (L * f n) P := by
    apply (hLi.norm.const_mul (n : ℝ)).mono'
      (hL.aestronglyMeasurable.mul ((hfm n).mono (ℱ.le r) le_rfl).aestronglyMeasurable)
    exact ae_of_all _ fun ω => by
      simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hf₀ n ω)]
      rw [mul_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
  have hdfle (n : ℕ) (ω : Ω) : ‖d ω * f n ω‖ ≤ ‖g ω‖ := by
    rw [norm_mul, Real.norm_of_nonneg (hf₀ n ω)]
    by_cases hn : ‖d ω‖ = 0
    · simp [hn]
    · calc
        _ ≤ ‖d ω‖ * ‖b ω‖ := mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
        _ = ‖g ω‖ := by
          change ‖d ω‖ * ‖g ω / d ω‖ = ‖g ω‖
          rw [norm_div, mul_div_cancel₀ _ hn]
  have hbound (n : ℕ) : (∫ ω, f n ω ∂Q) ≤ ∫ ω, ‖g ω‖ ∂P := by
    have hdi : Integrable (fun ω => d ω * f n ω) P := hgi.norm.mono'
      (((hd.measurable.mul (hfm n)).mono (ℱ.le r) le_rfl).aestronglyMeasurable)
      (ae_of_all _ (hdfle n))
    have he := setIntegral_likelihoodMeasure ℱ r hL hLi hL₀ (hfm n).stronglyMeasurable
      (hLf n) hcond (MeasurableSet.univ : MeasurableSet[ℱ r] univ)
    simp only [Measure.restrict_univ] at he
    rw [he]
    exact integral_mono hdi hgi.norm (fun ω => (le_abs_self _).trans (hdfle n ω))
  have hlim : (∫⁻ ω, ENNReal.ofReal ‖b ω‖ ∂Q) ≤ ENNReal.ofReal (∫ ω, ‖g ω‖ ∂P) := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂Q := by
        apply lintegral_congr_ae
        exact ae_of_all _ fun ω => by
          have hEq : (fun n : ℕ => f n ω) =ᶠ[atTop] fun _ => ‖b ω‖ :=
            (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖b ω‖).mono
              (fun n hn => min_eq_right hn)
          have hconv : Tendsto (fun n : ℕ => f n ω) atTop (𝓝 ‖b ω‖) :=
            tendsto_const_nhds.congr' hEq.symm
          exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hconv).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂Q) atTop :=
        lintegral_liminf_le' fun n => (hf n).aemeasurable.ennreal_ofReal
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ (hf₀ n))]
        exact ENNReal.ofReal_le_ofReal (hbound n))
  have hi : Integrable b Q :=
    ⟨(hbm.mono (ℱ.le r) le_rfl).aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm b).2 (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)] at hlim
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).1 hlim⟩

/-- Discharge the reciprocal primitive inputs of the compensated-martingale
transport using prefix measurability and an integrable stopped numerator.
The lower cutoff is required only when the stopped numerator is nonzero. -/
theorem reciprocal_primitive_inputs_on (ℱ : Filtration ℝ mΩ)
    {a T δ : ℝ} (hT : a ≤ T) (hδ : 0 < δ)
    {L : Ω → ℝ} (hL : Measurable L) (hLi : Integrable L P)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hmean : (∫ ω, L ω ∂P) = 1)
    (D : ℝ → Ω → ℝ) (γ : Ω → ℝ → ℝ)
    (hD : ∀ r ∈ Ioc a T, D r =ᵐ[P] P[L | ℱ r])
    (hDm : ∀ t ∈ Icc a T, Measurable[(ℱ t).prod inferInstance]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hγm : ∀ t ∈ Icc a T, Measurable[(ℱ t).prod inferInstance]
      (fun z : Ω × ℝ => if z.2 ≤ t then γ z.1 z.2 else 0))
    (hγi : Integrable (uncurry γ) (P.prod (volume.restrict (Ioc a T))))
    (hcut : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)), γ z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1) :
    let Q := likelihoodMeasure P L
    let β := fun ω r => γ ω r / D r ω
    (∀ t ∈ Icc a T, StronglyMeasurable[ℱ t] (fun ω => ∫ r in a..t, β ω r)) ∧
    (∀ r ∈ Ioc a T, StronglyMeasurable[ℱ r] (fun ω => γ ω r)) ∧
    Integrable (uncurry β) (Q.prod (volume.restrict (Ioc a T))) ∧
    (∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)), D z.2 z.1 = 0 → γ z.1 z.2 = 0) := by
  intro Q β
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  let ν : Measure ℝ := volume.restrict (Ioc a T)
  let b (t : ℝ) (z : Ω × ℝ) := if z.2 ≤ t then β z.1 z.2 else 0
  have hbm (t : ℝ) (ht : t ∈ Icc a T) : Measurable[(ℱ t).prod inferInstance] (b t) := by
    convert (hγm t ht).div (hDm t ht) using 1
    funext z
    by_cases hz : z.2 ≤ t <;> simp [b, β, hz]
  have hsections (r : ℝ) (hr : r ∈ Ioc a T) :
      StronglyMeasurable[ℱ r] (D r) ∧ StronglyMeasurable[ℱ r] (fun ω => γ ω r) := by
    letI : MeasurableSpace Ω := ℱ r
    have hp : Measurable (fun ω : Ω => (ω, r)) := measurable_id.prodMk measurable_const
    exact ⟨(by simpa [Function.comp_def] using
      ((hDm r ⟨hr.1.le, hr.2⟩).comp hp).stronglyMeasurable),
      (by simpa [Function.comp_def] using
      ((hγm r ⟨hr.1.le, hr.2⟩).comp hp).stronglyMeasurable)⟩
  refine ⟨?_, (fun r hr => (hsections r hr).2), ?_, ?_⟩
  · intro t ht
    letI : MeasurableSpace Ω := ℱ t
    have hprim := (hbm t ht).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc a t))
    convert hprim using 1
    funext ω
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [b, hr.2]
  · have he : uncurry β =ᵐ[Q.prod ν] b T := by
      have hν : ∀ᵐ r ∂ν, r ∈ Ioc a T := ae_restrict_mem measurableSet_Ioc
      have hprod : ∀ᵐ z ∂Q.prod ν, z.2 ∈ Ioc a T :=
        (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (ae_of_all _ fun _ => hν)
      exact hprod.mono fun z hz => by simp [b, uncurry, hz.2]
    have hm : AEStronglyMeasurable (uncurry β) (Q.prod ν) :=
      (((hbm T ⟨hT, le_rfl⟩).mono (sup_le_sup (MeasurableSpace.comap_mono (ℱ.le T)) le_rfl)
        le_rfl).aestronglyMeasurable).congr he.symm
    apply (integrable_prod_iff' hm).2
    have hslice : ∀ᵐ r ∂ν, Integrable (fun ω => β ω r) Q ∧
        (∫ ω, ‖β ω r‖ ∂Q) ≤ ∫ ω, ‖γ ω r‖ ∂P := by
      filter_upwards [hγi.prod_left_ae, ae_restrict_mem measurableSet_Ioc] with r hri hr
      exact integrable_div_likelihood_slice ℱ r hL hLi hL₀ hmean
        (hsections r hr).1 (hsections r hr).2 (hD r hr) hri
    exact ⟨hslice.mono fun _ hr => hr.1,
      hγi.norm.integral_prod_right.mono' hm.norm.prod_swap.integral_prod_right' (hslice.mono fun r hr => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hr.2)⟩
  · filter_upwards [hcut] with z hz hzero
    by_contra hn
    linarith [hz hn]

/-- Reciprocal primitive inputs from time zero. -/
theorem reciprocal_primitive_inputs (ℱ : Filtration ℝ mΩ)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    {L : Ω → ℝ} (hL : Measurable L) (hLi : Integrable L P)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hmean : (∫ ω, L ω ∂P) = 1)
    (D : ℝ → Ω → ℝ) (γ : Ω → ℝ → ℝ)
    (hD : ∀ r ∈ Ioc 0 T, D r =ᵐ[P] P[L | ℱ r])
    (hDm : ∀ t ∈ Icc 0 T, Measurable[(ℱ t).prod inferInstance]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hγm : ∀ t ∈ Icc 0 T, Measurable[(ℱ t).prod inferInstance]
      (fun z : Ω × ℝ => if z.2 ≤ t then γ z.1 z.2 else 0))
    (hγi : Integrable (uncurry γ) (P.prod (volume.restrict (Ioc 0 T))))
    (hcut : ∀ᵐ z ∂P.prod (volume.restrict (Ioc 0 T)), γ z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1) :
    let Q := likelihoodMeasure P L
    let β := fun ω r => γ ω r / D r ω
    (∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (fun ω => ∫ r in (0 : ℝ)..t, β ω r)) ∧
    (∀ r ∈ Ioc 0 T, StronglyMeasurable[ℱ r] (fun ω => γ ω r)) ∧
    Integrable (uncurry β) (Q.prod (volume.restrict (Ioc 0 T))) ∧
    (∀ᵐ z ∂P.prod (volume.restrict (Ioc 0 T)), D z.2 z.1 = 0 → γ z.1 z.2 = 0) :=
  reciprocal_primitive_inputs_on ℱ hT hδ hL hLi hL₀ hmean D γ hD hDm hγm hγi hcut


omit [IsFiniteMeasure P] in
/-- The prefix measurability needed above follows from predictability of
the scalar density and the spatial cross integrand. -/
theorem predictable_reciprocal_prefixes (F : StochasticBasis Ω P)
    {t : ℝ} (ht : 0 ≤ t) {D : ℝ → Ω → ℝ} {u : Field Ω}
    (hD : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.2.1 z.1))
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)) :
    Measurable[(F.filtration t).prod inferInstance]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0) ∧
    Measurable[(F.filtration t).prod inferInstance]
      (fun z : Ω × ℝ => if z.2 ≤ t then ∫ x, u z.1 z.2 x else 0) := by
  have hHist := F.measurable_history ht (fun ω r _ => D r ω) hD
  have htest := F.measurable_history_testedSource ht u (φ := fun _ => 1) hu measurable_const
  letI : MeasurableSpace Ω := F.filtration t
  have hpoint : Measurable (fun z : Ω × ℝ => (z.1, z.2, (0 : ℝ))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  refine ⟨hHist.comp hpoint, ?_⟩
  convert htest using 1
  funext z
  by_cases hz : z.2 ≤ t <;> simp [hz]

end SBM.SelectionReciprocalPrimitive

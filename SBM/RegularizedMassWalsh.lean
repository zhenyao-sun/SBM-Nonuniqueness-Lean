import SBM.RegularizedReplayMass
import SBM.WalshTestedField
import SBM.WalshApproximation

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace SBM

open private RegularizedReplayState.unforced_mild from SBM.RegularizedReplayMass

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F} {η : ℝ}

private noncomputable def massCut (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - |x| / (n + 1 : ℝ))

private theorem massCut_continuous (n : ℕ) : Continuous (massCut n) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const _))

private theorem massCut_nonneg (n : ℕ) (x : ℝ) : 0 ≤ massCut n x := le_max_left _ _

private theorem massCut_abs_le (n : ℕ) (x : ℝ) : |massCut n x| ≤ 1 := by
  rw [abs_of_nonneg (massCut_nonneg n x)]
  exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (by positivity)))

private theorem massCut_integrable (n : ℕ) : Integrable (massCut n) := by
  apply (massCut_continuous n).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(n + 1 : ℝ)) (n + 1))
    isCompact_Icc
  intro x hx
  by_contra h
  have hAbs : (n + 1 : ℝ) ≤ |x| := (lt_of_not_ge fun hle => h (abs_le.mp hle)).le
  have hdiv : 1 ≤ |x| / (n + 1 : ℝ) := (le_div_iff₀ (by positivity)).mpr (by simpa using hAbs)
  exact hx (max_eq_left (sub_nonpos.mpr hdiv))

private theorem massCut_tendsto (x : ℝ) : Tendsto (fun n => massCut n x) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  simpa only [massCut, sub_zero, max_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := |x|)).div_atTop h))

private theorem massCut_tested_integral_tendsto {q : ℝ → ℝ} (hq : Integrable q) :
    Tendsto (fun n => ∫ x, massCut n x * q x) atTop (𝓝 (∫ x, q x)) := by
  apply tendsto_integral_of_dominated_convergence (bound := fun x => |q x|)
  · exact fun n => (massCut_continuous n).aestronglyMeasurable.mul hq.aestronglyMeasurable
  · exact hq.abs
  · intro n
    exact ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (massCut_abs_le n x) (abs_nonneg (q x))
  · exact ae_of_all _ fun x => by
      simpa only [one_mul] using (massCut_tendsto x).mul_const (q x)

private theorem heatFlow_massCut_tendsto {l : ℝ} (hl : 0 < l) (x : ℝ) :
    Tendsto (fun n => heatFlow (massCut n) l x) atTop (𝓝 1) := by
  simpa only [heatFlow, if_pos hl, mul_comm (heatKernel l _), integral_heatKernel_sub hl] using
    massCut_tested_integral_tendsto (integrable_heatKernel_sub hl x)

variable {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
variable (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hB))

/-- Spatial integrability of the initial datum gives integrated actual
field mass on every finite positive-time slab. -/
theorem RegularizedReplayState.integrable_unforced_mass_slab
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f)
    (hpos : ∀ ω r x, 0 ≤ U.field ω r x) (T : ℝ) :
    Integrable ((timeCut Ω T).indicator (fun z : Ω × SpaceTime => U.field z.1 z.2.1 z.2.2))
      (noiseProductMeasure P) := by
  let V := fun z : Ω × SpaceTime => U.field z.1 z.2.1 z.2.2
  let A := Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hVm : Measurable V := U.field_predictable.mono F.predictable_le le_rfl
  rw [noiseProductMeasure]
  change Integrable ((univ ×ˢ A).indicator V) (P.prod intensity)
  rw [integrable_indicator_iff (MeasurableSet.univ.prod hA)]
  change Integrable V ((P.prod intensity).restrict (univ ×ˢ A))
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  refine (integrable_prod_iff' hVm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem hA] with p hp
    obtain ⟨g, _, he⟩ := RegularizedReplayState.unforced_mild hf hB U hU p.1 hp.1.1 p.2
    have hg : Integrable (W.walshIntegral.integral g : Ω → ℝ) P :=
      (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
    have he' : (fun ω => U.field ω p.1 p.2) =ᵐ[P]
        (fun _ => heatFlow f p.1 p.2) + (W.walshIntegral.integral g : Ω → ℝ) := he
    exact ((integrable_const _).add hg).congr he'.symm
  · have hμ : intensity.restrict A = (volume.restrict (Ioc 0 T)).prod (volume : Measure ℝ) := by
      rw [intensity, Measure.restrict_restrict_of_subset
        (show A ⊆ Ioi (0 : ℝ) ×ˢ univ from fun p hp => ⟨hp.1.1, mem_univ _⟩),
        Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
    have hm : Measurable (fun p : SpaceTime => heatFlow f p.1 p.2) := measurable_heatFlow_pair hf
    have hHeal : Integrable (fun p : SpaceTime => heatFlow f p.1 p.2) (intensity.restrict A) := by
      rw [hμ]
      apply (integrable_prod_iff hm.aestronglyMeasurable).2
      refine ⟨ae_of_all _ fun t => integrable_heatFlow_L1 hfi t, ?_⟩
      letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) := ⟨by simp [Real.volume_Ioc]⟩
      refine (integrable_const (∫ x, |f x|)).mono'
        hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      exact ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simpa only [Real.norm_eq_abs] using integral_abs_heatFlow_le hfi t
    refine hHeal.congr ?_
    filter_upwards [ae_restrict_mem hA] with p hp
    simp only [V, Real.norm_of_nonneg (hpos _ _ _), U.integral_unforced_field hf hB hU hp.1.1]

/-- The integrated mean mass on an initial time slab is its duration
times the initial spatial mass. -/
theorem RegularizedReplayState.integral_unforced_mass_slab
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f)
    (hpos : ∀ ω r x, 0 ≤ U.field ω r x) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z, (timeCut Ω T).indicator (fun p : Ω × SpaceTime => U.field p.1 p.2.1 p.2.2) z
      ∂noiseProductMeasure P) = T * ∫ x, f x := by
  let V := fun z : Ω × SpaceTime => U.field z.1 z.2.1 z.2.2
  let A := Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hprod : ((P.prod intensity).restrict (univ ×ˢ A)) =
      P.prod (intensity.restrict A) := by rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hI := U.integrable_unforced_mass_slab hf hB hU hfi hpos T
  change Integrable ((univ ×ˢ A).indicator V) (P.prod intensity) at hI
  rw [integrable_indicator_iff (MeasurableSet.univ.prod hA)] at hI
  have hV : Integrable V (P.prod (intensity.restrict A)) := hprod ▸ hI
  change (∫ z, (univ ×ˢ A).indicator V z ∂P.prod intensity) = _
  rw [integral_indicator (MeasurableSet.univ.prod hA)]
  change (∫ z, V z ∂(P.prod intensity).restrict (univ ×ˢ A)) = _
  rw [hprod, integral_prod_symm V hV]
  have hm : (fun p : SpaceTime => ∫ ω, V (ω, p) ∂P) =ᵐ[intensity.restrict A]
      fun p => heatFlow f p.1 p.2 := by
    filter_upwards [ae_restrict_mem hA] with p hp
    exact U.integral_unforced_field hf hB hU hp.1.1 p.2
  have hμ : intensity.restrict A = (volume.restrict (Ioc 0 T)).prod (volume : Measure ℝ) := by
    rw [intensity, Measure.restrict_restrict_of_subset
      (show A ⊆ Ioi (0 : ℝ) ×ˢ univ from fun p hp => ⟨hp.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hFi := hV.integral_prod_right.congr hm
  rw [hμ] at hFi
  rw [integral_congr_ae hm, hμ, integral_prod _ hFi]
  simp_rw [integral_heatFlow_eq hfi, setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT]

/-- The mass Walsh integrand contains the spatially unweighted
regularized coefficient on a finite horizon. -/
theorem RegularizedReplayState.exists_unforced_mass_integrand
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f) (hη : 0 ≤ η)
    (hpos : ∀ ω r x, 0 ≤ U.field ω r x) (T : ℝ) :
    ∃ g : PredictableL2 F,
      g.val = (timeCut Ω T).indicator
        (fun z => regularizedCoeff η (U.field z.1 z.2.1 z.2.2)) := by
  let σ (z : Ω × SpaceTime) := regularizedCoeff η (U.field z.1 z.2.1 z.2.2)
  let c := (timeCut Ω T).indicator σ
  have hσ : Measurable[F.predictable] σ := by
    unfold σ regularizedCoeff
    exact (Real.continuous_sqrt.measurable.comp
      ((U.field_predictable.max measurable_const).add_const η)).sub_const _
  have hc := hσ.indicator (F.predictable_timeCut T)
  have hI := U.integrable_unforced_mass_slab hf hB hU hfi hpos T
  have hSq : Integrable (fun z => c z ^ 2) (noiseProductMeasure P) := by
    refine hI.mono' ((hc.mono F.predictable_le le_rfl).pow_const 2).aestronglyMeasurable ?_
    refine ae_of_all _ fun r => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hr : r ∈ timeCut Ω T
    · simpa only [c, σ, indicator_of_mem hr, abs_of_nonneg (hpos _ _ _)]
        using regularizedCoeff_sq_le_abs hη (U.field r.1 r.2.1 r.2.2)
    · simp only [c, indicator_of_notMem hr, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      exact le_rfl
  exact ⟨⟨c, hc, (memLp_two_iff_integrable_sq
    (hc.mono F.predictable_le le_rfl).aestronglyMeasurable).2 hSq⟩, rfl⟩

open private ae_time_ne from SBM.RegularizedHeatConditionalMean

set_option maxHeartbeats 950000 in
/-- The space integral of a Walsh convolution is the same noise integral
with spatial weight one. This uses the integrable spatial representative
and allows the coefficient to come from a field with prescribed source. -/
theorem WhiteNoise.massIntegral_eq_walsh {t : ℝ} (ht : 0 < t) (G : PredictableL2 F)
    (hTime : ∀ p ∉ timeCut Ω t, G.val p = 0)
    {M : ℝ} (hBnd : ∀ p : SpaceTime, Integrable (fun ω => G.val (ω, p) ^ 2) P ∧
      (∫ ω, G.val (ω, p) ^ 2 ∂P) ≤ M)
    (S : Ω → ℝ → ℝ) (hS : Measurable (Function.uncurry S))
    (hSi : ∀ᵐ ω ∂P, Integrable (S ω))
    (g : ℝ → PredictableL2 F)
    (hg' : ∀ x p, (g x).val p = convolutionKernel t x p.2 * G.val p)
    (hRep : ∀ x, (W.walshIntegral.integral (g x) : Ω → ℝ) =ᵐ[P] fun ω => S ω x) :
    (W.walshIntegral.integral G : Ω → ℝ) =ᵐ[P] fun ω => ∫ x, S ω x := by
  classical
  let c := G.val
  have hc : Measurable[F.predictable] c := G.predictable
  have hcm := hc.mono F.predictable_le le_rfl
  let hci (p : SpaceTime) := (hBnd p).1
  let hcb (p : SpaceTime) := (hBnd p).2
  let K (n : ℕ) := PredictableL2.ofTestedHeat (massCut n) (massCut_continuous n).measurable
    (massCut_integrable n) (massCut_abs_le n) t c hc hci hcb
  have hTest (n : ℕ) :
      (W.walshIntegral.integral (K n) : Ω → ℝ) =ᵐ[P]
        fun ω => ∫ x, massCut n x * S ω x :=
    W.testedField_ae_eq_walshTestedHeat (massCut_continuous n) (massCut_integrable n)
      (massCut_abs_le n) ht.le c hc hci hcb g hg' hS hRep
  have hTend : Tendsto (fun n => ∫ p, ((K n).val p - c p) ^ 2 ∂noiseProductMeasure P)
      atTop (𝓝 0) := by
    have hC : Integrable (fun p => c p ^ 2) (noiseProductMeasure P) :=
      (memLp_two_iff_integrable_sq hcm.aestronglyMeasurable).1 G.squareIntegrable
    have hVal (n : ℕ) (p : Ω × SpaceTime) :
        (K n).val p = testedHeatKernel (massCut n) t p.2 * c p := rfl
    have hBound (n : ℕ) (p : Ω × SpaceTime) :
        |testedHeatKernel (massCut n) t p.2| ≤ 1 := by
      by_cases hp : 0 < p.2.1 ∧ p.2.1 < t
      · simpa only [testedHeatKernel, if_pos hp] using
          abs_heatFlow_le (massCut_continuous n).measurable (massCut_abs_le n) (t - p.2.1) p.2.2
      · simp [testedHeatKernel, hp]
    have hDCT := tendsto_integral_of_dominated_convergence
      (μ := noiseProductMeasure P) (F := fun n p => ((K n).val p - c p) ^ 2)
      (f := fun _ => 0) (bound := fun p => 4 * c p ^ 2)
      (fun n => (((K n).predictable.mono F.predictable_le le_rfl).sub hcm).aestronglyMeasurable.pow _)
      (hC.const_mul 4)
      (fun n => ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _), hVal]
        have hAbs : |testedHeatKernel (massCut n) t p.2 - 1| ≤ 2 := by
          have hh := (abs_sub _ (1 : ℝ)).trans (add_le_add_right (hBound n p) |(1 : ℝ)|)
          norm_num at hh ⊢
          exact hh
        rw [← sub_one_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [sq_abs (testedHeatKernel (massCut n) t p.2 - 1),
          mul_nonneg (show 0 ≤ |testedHeatKernel (massCut n) t p.2 - 1| + 2 by positivity)
            (sub_nonneg.mpr hAbs)])
      (by
        filter_upwards [ae_time_ne (P := P) t] with p hpt
        by_cases hp : p ∈ timeCut Ω t
        · have hp' : 0 < p.2.1 ∧ p.2.1 < t :=
            ⟨hp.2.1.1, lt_of_le_of_ne hp.2.1.2 hpt⟩
          simpa only [hVal, testedHeatKernel, if_pos hp', one_mul, sub_self,
            zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
            (((heatFlow_massCut_tendsto (sub_pos.mpr hp'.2) p.2.2).mul_const (c p)).sub_const
              (c p)).pow 2
        · have hcz : c p = 0 := hTime p hp
          simp only [hVal, hcz, mul_zero, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
          exact tendsto_const_nhds)
    simpa only [integral_zero] using hDCT
  let L (n : ℕ) := W.walshIntegral.integral (K n)
  let L₀ := W.walshIntegral.integral G
  have hSq : Tendsto (fun n => ∫ ω, (L n ω - L₀ ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [L, L₀, W.integral_sq_sub_walshIntegral] using hTend
  have hNorm (n : ℕ) : eLpNorm ((L n : Ω → ℝ) - (L₀ : Ω → ℝ)) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, (L n ω - L₀ ω) ^ 2 ∂P)) := by
    rw [((Lp.memLp (L n)).sub (Lp.memLp L₀)).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hInL : TendstoInMeasure P (fun n => (L n : Ω → ℝ)) atTop (L₀ : Ω → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => (Lp.memLp (L n)).1) (Lp.memLp L₀).1
    simp_rw [hNorm]
    simpa only [Function.comp_apply, Real.sqrt_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp hSq)
  have hInS : TendstoInMeasure P (fun n ω => ∫ x, massCut n x * S ω x)
      atTop (fun ω => ∫ x, S ω x) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact ((((massCut_continuous n).measurable.comp measurable_snd).mul hS).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · exact hSi.mono fun _ hω => massCut_tested_integral_tendsto hω
  have hLimit := tendstoInMeasure_ae_unique
    (hInL.congr (fun n => hTest n) EventuallyEq.rfl) hInS
  exact hLimit

set_option maxHeartbeats 950000 in
/-- The unforced mass at a fixed horizon is the initial mass plus the
Walsh integral with spatial weight one, on the supplied white noise. -/
theorem RegularizedReplayState.unforced_mass_eq_walsh
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f) (hη : 0 ≤ η)
    (hpos : ∀ ω r x, 0 ≤ U.field ω r x) {t : ℝ} (ht : 0 < t)
    (G : PredictableL2 F) (hG : G.val = (timeCut Ω t).indicator
      (fun z => regularizedCoeff η (U.field z.1 z.2.1 z.2.2))) :
    ∀ᵐ ω ∂P, (∫ x, U.field ω t x) = (∫ x, f x) + W.walshIntegral.integral G ω := by
  classical
  let c := G.val
  have hCeq : c = (timeCut Ω t).indicator
      (fun z => regularizedCoeff η (U.field z.1 z.2.1 z.2.2)) := hG
  have hc : Measurable[F.predictable] c := G.predictable
  have hcm : Measurable c := hc.mono F.predictable_le le_rfl
  obtain ⟨M, hM, hUm⟩ := U.moments t
  have hBnd (p : SpaceTime) : Integrable (fun ω => c (ω, p) ^ 2) P ∧
      (∫ ω, c (ω, p) ^ 2 ∂P) ≤ 1 + M := by
    by_cases hp : p.1 ∈ Ioc 0 t
    · have hVal (ω : Ω) : c (ω, p) = regularizedCoeff η (U.field ω p.1 p.2) :=
        hCeq ▸ indicator_of_mem (show (ω, p) ∈ timeCut Ω t from
          ⟨mem_univ _, hp, mem_univ _⟩) _
      have hDom (ω : Ω) : c (ω, p) ^ 2 ≤ 1 + U.field ω p.1 p.2 ^ 2 := by
        rw [hVal]
        refine (regularizedCoeff_sq_le_abs hη _).trans ?_
        nlinarith only [sq_abs (U.field ω p.1 p.2), sq_nonneg (|U.field ω p.1 p.2| - 1)]
      have hi := (integrable_const (1 : ℝ)).add (hUm p hp.2).1
      have hm := (hcm.comp (measurable_id.prodMk (measurable_const (a := p)))).pow_const 2
      have hi' := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hDom ω)
      refine ⟨hi', (integral_mono hi' hi hDom).trans ?_⟩
      change (∫ ω, 1 + U.field ω p.1 p.2 ^ 2 ∂P) ≤ 1 + M
      rw [integral_add (integrable_const _) (hUm p hp.2).1, integral_const,
        measureReal_univ_eq_one, one_smul]
      exact add_le_add_left (hUm p hp.2).2 _
    · have hVal (ω : Ω) : c (ω, p) = 0 := hCeq ▸ indicator_of_notMem
        (show (ω, p) ∉ timeCut Ω t from fun h => hp h.2.1) _
      simp only [hVal, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, by positivity⟩
  let hci (p : SpaceTime) := (hBnd p).1
  let hcb (p : SpaceTime) := (hBnd p).2
  choose g hg hEq using fun x => RegularizedReplayState.unforced_mild hf hB U hU t ht x
  have hg' (x : ℝ) (p : Ω × SpaceTime) :
      (g x).val p = convolutionKernel t x p.2 * c p := by
    rw [hg]
    change convolutionKernel t x p.2 * regularizedCoeff η (U.field p.1 p.2.1 p.2.2) = _
    by_cases hp : 0 < p.2.1 ∧ p.2.1 < t
    · have hp' : p ∈ timeCut Ω t := ⟨mem_univ _, ⟨hp.1, hp.2.le⟩, mem_univ _⟩
      have hEqC : c p = regularizedCoeff η (U.field p.1 p.2.1 p.2.2) :=
        hCeq ▸ indicator_of_mem hp' _
      rw [hEqC]
    · simp [convolutionKernel, hp]
  let S (ω : Ω) (x : ℝ) := U.field ω t x - heatFlow f t x
  have hS : Measurable (Function.uncurry S) := by
    have hu : Measurable (fun p : Ω × ℝ => U.field p.1 t p.2) :=
      (U.field_predictable.mono F.predictable_le le_rfl).comp
        (measurable_fst.prodMk ((measurable_const (a := t)).prodMk measurable_snd))
    have hDet : Measurable (heatFlow f t) :=
      (measurable_heatFlow_pair hf).comp (measurable_const.prodMk measurable_id)
    exact hu.sub (hDet.comp measurable_snd)
  have hRep (x : ℝ) :
      (W.walshIntegral.integral (g x) : Ω → ℝ) =ᵐ[P] fun ω => S ω x := by
    filter_upwards [hEq x] with ω he
    simp [S, he]
  have hSi : ∀ᵐ ω ∂P, Integrable (S ω) :=
    (U.integrable_unforced_spatial_field hf hB hU hfi ht (fun ω x => hpos ω t x)).prod_right_ae.mono
      (fun _ hω => hω.sub (integrable_heatFlow_L1 hfi t))
  have hLimit := W.massIntegral_eq_walsh ht G
    (fun p hp => by rw [hG, indicator_of_notMem hp]) hBnd S hS hSi g hg' hRep
  filter_upwards [hLimit, (U.integrable_unforced_spatial_field hf hB hU hfi ht
    (fun ω x => hpos ω t x)).prod_right_ae] with ω hω hUi
  rw [show W.walshIntegral.integral G ω = ∫ x, S ω x from hω]
  change _ = _ + ∫ x, U.field ω t x - heatFlow f t x
  rw [integral_sub hUi (integrable_heatFlow_L1 hfi t), integral_heatFlow_eq hfi t]
  ring

/-- A single Walsh integrand represents the entire mass process on a
fixed bounded horizon. Its continuous version agrees at every
deterministic observation time. -/
theorem RegularizedReplayState.exists_continuous_unforced_mass
    (hU : U.control = fun _ _ _ => 0) (hfi : Integrable f) (hη : 0 ≤ η)
    (hpos : ∀ ω r x, 0 ≤ U.field ω r x) (T : ℝ) :
    ∃ G : PredictableL2 F,
      G.val = (timeCut Ω T).indicator (fun z => regularizedCoeff η (U.field z.1 z.2.1 z.2.2)) ∧
      ∃ M : ℝ → Ω → ℝ,
        (∀ ω, Continuous fun t => M t ω) ∧
        (∀ t ≥ 0, Measurable[F.filtration t] (M t)) ∧
        (∀ t, M t =ᵐ[P] fun ω => (∫ x, f x) + W.walshProcess G t ω) ∧
        ∀ t ∈ Ioc 0 T, M t =ᵐ[P] fun ω => ∫ x, U.field ω t x := by
  obtain ⟨G, hG⟩ := U.exists_unforced_mass_integrand hf hB hU hfi hη hpos T
  obtain ⟨Y, hYm, hYe, hYc⟩ := W.exists_continuous_walshProcess G
  refine ⟨G, hG, (fun t ω => (∫ x, f x) + Y t ω),
    (fun ω => continuous_const.add (hYc ω)),
    (fun t ht => (hYm t ht).const_add _),
    (fun t => (hYe t).mono fun _ he => congrArg (_ + ·) he), ?_⟩
  intro t ht
  have hCut : (G.restrictTime t).val = (timeCut Ω t).indicator
      (fun p => regularizedCoeff η (U.field p.1 p.2.1 p.2.2)) := by
    funext p
    change (timeCut Ω t).indicator G.val p = _
    rw [hG]
    by_cases hp : p ∈ timeCut Ω t
    · have hp' : p ∈ timeCut Ω T := ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.trans ht.2⟩, hp.2.2⟩
      rw [indicator_of_mem hp, indicator_of_mem hp', indicator_of_mem hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  have he := U.unforced_mass_eq_walsh hf hB hU hfi hη hpos ht.1 (G.restrictTime t) hCut
  filter_upwards [he, hYe t, W.walshProcess_ae_eq G t] with ω hω hY hW
  rw [hω, hY, hW]

end SBM

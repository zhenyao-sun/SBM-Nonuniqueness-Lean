import SBM.FrozenGapStoppedTest
import SBM.RegularizedReplayMass

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The weak test of the four-field response has an integrable primitive,
including at zero. Its stochastic term is the exact sum of both
common-noise differences. -/
theorem PrescribedRegularizedMildOn.exists_testedWeakGapPrimitive
    {η T : ℝ} (hη : 0 ≤ η) (hT : 0 < T) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b c d e u v w y : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (X : PrescribedRegularizedMildOn W η T f d w) (Y : PrescribedRegularizedMildOn W η T f e y)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2))
    (he : Measurable[F.predictable] (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2))
    (hSrcB : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hSrcC : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => c ω p.1 p.2) intensity)
    (hSrcD : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => d ω p.1 p.2) intensity)
    (hSrcE : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => e ω p.1 p.2) intensity)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B C E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hC : ∀ x, |deriv φ x| ≤ C)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) :
    let D (ω : Ω) (t x : ℝ) := (u ω t x - v ω t x) + (w ω t x - y ω t x)
    let S (ω : Ω) (t x : ℝ) := (b ω t x - c ω t x) + (d ω t x - e ω t x)
    let κ (ω : Ω) (t x : ℝ) := (regularizedCoeff η (u ω t x) - regularizedCoeff η (v ω t x)) +
      (regularizedCoeff η (w ω t x) - regularizedCoeff η (y ω t x))
    let B (ω : Ω) (r : ℝ) :=
      (1 / 2) * (∫ x, deriv (deriv φ) x * D ω r x) + ∫ x, φ x * S ω r x
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < T then φ z.2.2 * κ z.1 z.2.1 z.2.2 else 0) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (B ω) volume 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, (∫ x, φ x * D ω t x) =
        W.walshProcess N t ω + ∫ r in 0..t, B ω r := by
  intro D S κ drift
  obtain ⟨N, hN, hEq⟩ := U.exists_testedWeakGapSum hη hT hf hfI hBf V X Y hb hc hd he
    hSrcB hSrcC hSrcD hSrcE hφ hφ₁ hφ₂ hΔ hB hC hE
  have hS : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => S ω p.1 p.2) intensity := by
    filter_upwards [hSrcB, hSrcC, hSrcD, hSrcE] with ω hb hc hd he
    exact (hb.sub hc).add (hd.sub he)
  let ψ := deriv (deriv φ)
  have hψ : Measurable ψ :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
  have ht' : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hGen : ∀ᵐ ω ∂P, IntervalIntegrable (fun r => ∫ x, ψ x * D ω r x) volume 0 T := by
    filter_upwards [(U.test_integrable ht' hψ hΔ).2, (V.test_integrable ht' hψ hΔ).2,
      (X.test_integrable ht' hψ hΔ).2, (Y.test_integrable ht' hψ hΔ).2] with ω hu hv hw hy
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
      ((hu.2.sub hv.2).add (hw.2.sub hy.2))
    refine hi.congr ?_
    filter_upwards [hu.1, hv.1, hw.1, hy.1] with r hu hv hw hy
    simp only [D, mul_add, mul_sub]
    have hi₁ : Integrable (fun x => ψ x * u ω r x - ψ x * v ω r x) := hu.sub hv
    have hi₂ : Integrable (fun x => ψ x * w ω r x - ψ x * y ω r x) := hw.sub hy
    rw [integral_add hi₁ hi₂, integral_sub hu hv, integral_sub hw hy]
  have hForce : ∀ᵐ ω ∂P, IntervalIntegrable (fun r => ∫ x, φ x * S ω r x) volume 0 T := by
    filter_upwards [hS] with ω hs
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
    have hi : Integrable (fun p : SpaceTime => φ p.2 * S ω p.1 p.2) intensity :=
      hs.bdd_mul (hφ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hB p.2⟩
    have hμ : intensity.restrict (Ioc 0 T ×ˢ (univ : Set ℝ)) =
        (volume.restrict (Ioc 0 T)).prod (volume : Measure ℝ) :=
      intensity_restrict_interval (s := 0) (t := T) le_rfl
    have hi' := hi.integrableOn (s := Ioc 0 T ×ˢ (univ : Set ℝ))
    rw [IntegrableOn, hμ] at hi'
    exact hi'.integral_prod_left
  refine ⟨N, hN, ?_, ?_⟩
  · filter_upwards [hGen, hForce] with ω hg hs
    exact (hg.const_mul _).add hs
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with he | he
    · subst t
      have h0 {z : Field Ω} {b : Field Ω} (Z : PrescribedRegularizedMildOn W η T f b z) :
          ∀ᵐ ω ∂P, (fun x => z ω 0 x) =ᵐ[volume] f := by
        have hm : Measurable (fun p : Ω × ℝ => z p.1 0 p.2) :=
          (Z.predictable.mono F.predictable_le le_rfl).comp
            (measurable_fst.prodMk ((measurable_const (a := (0 : ℝ))).prodMk measurable_snd))
        have hx : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ ω ∂P, z ω 0 x = f x := ae_of_all _ Z.initial
        have hSet : MeasurableSet {p : Ω × ℝ | z p.1 0 p.2 = f p.2} :=
          measurableSet_eq_fun hm (hf.comp measurable_snd)
        exact (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℝ))
          (p := fun ω x => z ω 0 x = f x) hSet).2 hx
      filter_upwards [h0 U, h0 V, h0 X, h0 Y, W.condExp_walshIntegral_nonpos N (s := 0) le_rfl] with
        ω hu hv hw hy hm
      change W.walshProcess N 0 ω = 0 at hm
      rw [hm, intervalIntegral.integral_same, zero_add]
      have hZero : (fun x => φ x * D ω 0 x) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hu, hv, hw, hy] with x hu hv hw hy
        simp [D, hu, hv, hw, hy]
      exact (integral_congr_ae hZero).trans (integral_zero _ _)
    · filter_upwards [hEq t ⟨he, ht.2⟩, hGen, hForce, hS] with ω he hg hs hSi
      have hSub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
        simpa only [uIcc_of_le ht.1, uIcc_of_le hT.le] using
          (Icc_subset_Icc_right ht.2 : Icc (0 : ℝ) t ⊆ Icc 0 T)
      have hg' := hg.mono_set hSub
      have hs' := hs.mono_set hSub
      have hSource := tested_source_eq_time_primitive ht.1 hSi hφ.continuous.measurable hB
      change (∫ x, φ x * D ω t x) = W.walshProcess N t ω +
        ∫ r in 0..t, (1 / 2) * (∫ x, ψ x * D ω r x) + ∫ x, φ x * S ω r x
      rw [intervalIntegral.integral_add (hg'.const_mul _) hs', intervalIntegral.integral_const_mul, ← hSource]
      linarith only [he]


/-- Specialize the terminal-likelihood identity to the actual four-field
response. The tilted drift is the tested source and generator up to the
stop, together with the spatial common-noise product divided by the
current gap mass. -/
theorem PrescribedRegularizedMildOn.exists_tiltedWeakGapSum
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (haT : a ≤ T) (hT : 0 < T)
    (k : PredictableL2 F) (j : Field Ω)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun z => j z.1 z.2.1 z.2.2)))
    {M : ℝ → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM₀ : ∀ t ω, 0 ≤ M t ω)
    (hMm : ∀ t ≥ a, Measurable[F.filtration t] (M t))
    (hMw : ∀ t ∈ Icc a T, M t =ᵐ[P] fun ω => M a ω + W.walshProcess k t ω)
    {A : Set Ω} (hA : MeasurableSet[F.filtration a] A)
    {ε δ : ℝ} (hε : 0 < ε) (hStart : ∀ ω ∈ A, ε ≤ M a ω) (hδ : 0 < δ) (hδ₁ : δ < 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b c d e u v w y : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (X : PrescribedRegularizedMildOn W η T f d w) (Y : PrescribedRegularizedMildOn W η T f e y)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2))
    (he : Measurable[F.predictable] (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2))
    (hSrcB : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hSrcC : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => c ω p.1 p.2) intensity)
    (hSrcD : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => d ω p.1 p.2) intensity)
    (hSrcE : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => e ω p.1 p.2) intensity)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B C E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hC : ∀ x, |deriv φ x| ≤ C)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) :
    let ℱ : Filtration (Icc a T) _ := ⟨fun t => F.filtration t, fun _ _ h => F.filtration.mono h,
      fun t => F.filtration.le t⟩
    let D (ω : Ω) (t x : ℝ) := (u ω t x - v ω t x) + (w ω t x - y ω t x)
    let S (ω : Ω) (t x : ℝ) := (b ω t x - c ω t x) + (d ω t x - e ω t x)
    let κ (ω : Ω) (t x : ℝ) := (regularizedCoeff η (u ω t x) - regularizedCoeff η (v ω t x)) +
      (regularizedCoeff η (w ω t x) - regularizedCoeff η (y ω t x))
    let B (ω : Ω) (r : ℝ) :=
      (1 / 2) * (∫ x, deriv (deriv φ) x * D ω r x) + ∫ x, φ x * S ω r x
    ∃ (L : ℝ → Ω → ℝ) (τ : Ω → ℝ) (H : ℝ → Ω → ℝ) (N : Icc a T → Ω → ℝ),
      let Q := likelihoodMeasure P (L T)
      IsStoppingTime F.filtration τ ∧ (∀ ω, τ ω ∈ Icc a T) ∧
      (∀ ω r, r ∈ Icc a (τ ω) → δ ≤ L r ω) ∧ Q.real {ω | τ ω < T} ≤ 2 * δ ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t => H t ω) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, H t =ᵐ[P] fun ω => ∫ x, φ x * D ω t x) ∧ Martingale N ℱ Q ∧
      ∀ t : Icc a T, (fun ω => H (min (t : ℝ) (τ ω)) ω) =ᵐ[Q] fun ω => N t ω +
        (∫ r in 0..(t : ℝ), if r ≤ τ ω then B ω r else 0) +
        ∫ r in a..(t : ℝ), A.indicator
          (fun ω' => if r ≤ τ ω' then (∫ x, φ x * κ ω' r x * j ω' r x) / M r ω' else 0) ω := by
  intro ℱ D S κ drift
  obtain ⟨G, hG, hBint, hEq⟩ := U.exists_testedWeakGapPrimitive hη hT hf hfI hBf
    V X Y hb hc hd he hSrcB hSrcC hSrcD hSrcE hφ hφ₁ hφ₂ hΔ hB hC hE
  have hk₀ (z : Ω × SpaceTime) (hz : z.2.1 ∈ Ioc 0 a) : k.val z = 0 := by
    rw [hk, indicator_of_notMem]
    exact fun h => h ⟨mem_univ _, hz, mem_univ _⟩
  obtain ⟨L, τ, hτ, hτ₀, hτB, hCap, _, _, _, _, hDown, H, N, hH, hPoint, hN, hStop⟩ :=
    W.exists_frozenGap_stopped_test ha haT G k hk₀ hMc hM₀ hMm hMw hA hε hStart hδ hδ₁
      (fun t ω => ∫ x, φ x * D ω t x) (fun _ => 0) drift hBint
      (fun t ht => by simpa only [zero_add] using hEq t ht)
  refine ⟨L, τ, H, N, hτ, hτB, hCap, hDown, hH, hPoint, hN, ?_⟩
  intro t
  filter_upwards [hStop t] with ω hω
  rw [hω, zero_add]
  congr 1
  rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le t.property.1]
  apply integral_congr_ae
  have hTime : ∀ᵐ r : ℝ ∂volume.restrict (Ioc a (t : ℝ)), r ∈ Ioo a T := by
    have hNe : ∀ᵐ r : ℝ ∂volume.restrict (Ioc a (t : ℝ)), r ≠ T := by
      exact ae_restrict_le (ae_iff.mpr (by simp : volume {r : ℝ | ¬ r ≠ T} = 0))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hNe] with r hr hn
    exact ⟨hr.1, lt_of_le_of_ne (hr.2.trans t.property.2) hn⟩
  filter_upwards [hTime] with r hr
  by_cases hωA : ω ∈ A
  · rw [indicator_of_mem hωA, indicator_of_mem hωA, k.crossRate_frozen_test G ha j κ φ hk hG hτ hτ₀ hr ω]
    by_cases hz : r ≤ τ ω <;> simp only [hz, if_true, if_false, zero_div]
  · rw [indicator_of_notMem hωA, indicator_of_notMem hωA]

end SBM

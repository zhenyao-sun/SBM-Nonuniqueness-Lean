import SBM.RegularizedReplayWeakDifference
import SBM.FrozenGapTiltedWalsh

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- A single Walsh process represents the fixed cutoff integrands of a
tested field at all deterministic times on the observation horizon. -/
theorem WhiteNoise.walshProcess_of_fixed_test (W : WhiteNoise F)
    {G g : PredictableL2 F} {t T : ℝ} (ht : t ≤ T) (c : Ω × SpaceTime → ℝ)
    (hG : ∀ z, G.val z = if 0 < z.2.1 ∧ z.2.1 < T then c z else 0)
    (hg : ∀ z, g.val z = if 0 < z.2.1 ∧ z.2.1 < t then c z else 0) :
    W.walshProcess G t =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ) := by
  have hae : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≠ t := by
    have hm : MeasurableSet {z : Ω × SpaceTime | z.2.1 ≠ t} :=
      (measurable_snd.fst (measurableSet_singleton t)).compl
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ fun _ => ae_time_ne t)
  have hVal : (G.restrictTime t).val =ᵐ[noiseProductMeasure P] g.val := by
    filter_upwards [hae] with z hz
    rw [hg]
    change (timeCut Ω t).indicator G.val z = _
    by_cases h : 0 < z.2.1 ∧ z.2.1 < t
    · have hm : z ∈ timeCut Ω t := ⟨mem_univ _, ⟨h.1, h.2.le⟩, mem_univ _⟩
      rw [indicator_of_mem hm, hG, if_pos h, if_pos ⟨h.1, h.2.trans_le ht⟩]
    · have hm : z ∉ timeCut Ω t := fun hh => h ⟨hh.2.1.1, lt_of_le_of_ne hh.2.1.2 hz⟩
      rw [indicator_of_notMem hm, if_neg h]
  have hInt : W.walshIntegral.integral (G.restrictTime t) = W.walshIntegral.integral g := by
    simpa only [one_mul, zero_mul, add_zero, one_smul, zero_smul] using
      W.walshIntegral.linear 1 0 g g (G.restrictTime t) (hVal.mono fun _ h => by simpa using h)
  exact (W.walshProcess_ae_eq G t).trans (hInt ▸ EventuallyEq.rfl)

/-- On a fixed horizon, every tested difference observation is
represented by one genuine Walsh martingale on the common noise. -/
theorem PrescribedRegularizedMildOn.exists_testedWeakDifferenceProcess
    {η T : ℝ} (hη : 0 ≤ η) (hT : 0 < T) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf) {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hSrcB : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hSrcC : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => c ω p.1 p.2) intensity)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < T then
        φ z.2.2 * (regularizedCoeff η (u z.1 z.2.1 z.2.2) -
          regularizedCoeff η (v z.1 z.2.1 z.2.2)) else 0) ∧
      Martingale (W.walshProcess N) F.filtration P ∧
      ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂P, (∫ x, φ x * (u ω t x - v ω t x)) =
        W.walshProcess N t ω +
        (1 / 2) * (∫ s in 0..t, ∫ x, deriv (deriv φ) x * (u ω s x - v ω s x)) +
        ∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * (b ω p.1 p.2 - c ω p.1 p.2) ∂intensity := by
  obtain ⟨N, hN, _⟩ := U.exists_testedWeakDifference hη hf hfI hBf V hb hc hSrcB hSrcC
    hφ hφ₁ hφ₂ hΔ hB hD hE ⟨hT, le_rfl⟩
  refine ⟨N, hN, W.walshProcess_martingale N, fun t ht => ?_⟩
  obtain ⟨g, hg, he⟩ := U.exists_testedWeakDifference hη hf hfI hBf V hb hc hSrcB hSrcC
    hφ hφ₁ hφ₂ hΔ hB hD hE ht
  have hcut := W.walshProcess_of_fixed_test ht.2 _ hN hg
  filter_upwards [he, hcut] with ω h₁ h₂
  simpa only [h₂] using h₁



/-- The sum of the two upper-envelope gaps has the exact fixed-test
identity. Its coefficient is the sum of the two noise differences
and its source is the sum of the two forcing differences. -/
theorem PrescribedRegularizedMildOn.exists_testedWeakGapSum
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
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < T then φ z.2.2 * κ z.1 z.2.1 z.2.2 else 0) ∧
      ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂P, (∫ x, φ x * D ω t x) =
        W.walshProcess N t ω +
        (1 / 2) * (∫ s in 0..t, ∫ x, deriv (deriv φ) x * D ω s x) +
        ∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * S ω p.1 p.2 ∂intensity := by
  intro D S κ
  obtain ⟨N₁, hN₁, _, hEq₁⟩ := U.exists_testedWeakDifferenceProcess hη hT hf hfI hBf V hb hc
    hSrcB hSrcC hφ hφ₁ hφ₂ hΔ hB hC hE
  obtain ⟨N₂, hN₂, _, hEq₂⟩ := X.exists_testedWeakDifferenceProcess hη hT hf hfI hBf Y hd he
    hSrcD hSrcE hφ hφ₁ hφ₂ hΔ hB hC hE
  let N : PredictableL2 F :=
    ⟨N₁.val + N₂.val, N₁.predictable.add N₂.predictable, N₁.squareIntegrable.add N₂.squareIntegrable⟩
  refine ⟨N, ?_, ?_⟩
  · intro p
    change N₁.val p + N₂.val p = _
    rw [hN₁, hN₂]
    by_cases hp : 0 < p.2.1 ∧ p.2.1 < T <;> simp [hp, κ, mul_add]
  · intro t ht
    have hI : W.walshIntegral.integral N = W.walshIntegral.integral N₁ + W.walshIntegral.integral N₂ := by
      simpa only [one_smul] using W.walshIntegral.linear 1 1 N₁ N₂ N (ae_of_all _ fun _ => by simp [N])
    have hInt (g : PredictableL2 F) : Integrable (W.walshIntegral.integral g : Ω → ℝ) P :=
      (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
    have hProcess : W.walshProcess N t =ᵐ[P] W.walshProcess N₁ t + W.walshProcess N₂ t := by
      unfold WhiteNoise.walshProcess
      rw [hI]
      exact (condExp_congr_ae (Lp.coeFn_add _ _)).trans (condExp_add (hInt N₁) (hInt N₂) _)
    let ψ := deriv (deriv φ)
    have hψ : Measurable ψ :=
      (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
    have hφM := hφ.continuous.measurable
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    filter_upwards [hEq₁ t ht, hEq₂ t ht, hProcess,
      (U.test_integrable ht' hφM hφ₁).1, (V.test_integrable ht' hφM hφ₁).1,
      (X.test_integrable ht' hφM hφ₁).1, (Y.test_integrable ht' hφM hφ₁).1,
      (U.test_integrable ht' hψ hΔ).2, (V.test_integrable ht' hψ hΔ).2,
      (X.test_integrable ht' hψ hΔ).2, (Y.test_integrable ht' hψ hΔ).2,
      hSrcB, hSrcC, hSrcD, hSrcE] with ω h1 h2 hN hu hv hw hy hdu hdv hdw hdy hb hc hd he
    have hEval :
        (∫ x, φ x * D ω t x) =
          (∫ x, φ x * (u ω t x - v ω t x)) + ∫ x, φ x * (w ω t x - y ω t x) := by
      simp only [D, mul_add]
      refine integral_add ?_ ?_
      · simpa only [mul_sub] using hu.sub hv
      · simpa only [mul_sub] using hw.sub hy
    let F₁ (s : ℝ) := ∫ x, ψ x * (u ω s x - v ω s x)
    let F₂ (s : ℝ) := ∫ x, ψ x * (w ω s x - y ω s x)
    have hGenSplit :
        (fun s => ∫ x, ψ x * D ω s x) =ᵐ[volume.restrict (Ioc 0 t)] fun s => F₁ s + F₂ s := by
      filter_upwards [hdu.1, hdv.1, hdw.1, hdy.1] with r hu hv hw hy
      simp only [D, F₁, F₂, mul_add]
      refine integral_add ?_ ?_
      · simpa only [mul_sub] using hu.sub hv
      · simpa only [mul_sub] using hw.sub hy
    have hGenInt {p q : Field Ω}
        (hp : (∀ᵐ s ∂volume.restrict (Ioc 0 t), Integrable (fun x => ψ x * p ω s x)) ∧
          IntervalIntegrable (fun s => ∫ x, ψ x * p ω s x) volume 0 t)
        (hq : (∀ᵐ s ∂volume.restrict (Ioc 0 t), Integrable (fun x => ψ x * q ω s x)) ∧
          IntervalIntegrable (fun s => ∫ x, ψ x * q ω s x) volume 0 t) :
        IntervalIntegrable (fun s => ∫ x, ψ x * (p ω s x - q ω s x)) volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      have hpq := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).1 (hp.2.sub hq.2)
      refine hpq.congr ?_
      filter_upwards [hp.1, hq.1] with r hrp hrq
      simpa only [mul_sub] using (integral_sub hrp hrq).symm
    have hGen :
        (∫ r in 0..t, ∫ x, ψ x * D ω r x) = (∫ r in 0..t, F₁ r) + ∫ r in 0..t, F₂ r := by
      refine Eq.trans ?_ (intervalIntegral.integral_add (hGenInt hdu hdv) (hGenInt hdw hdy))
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
      exact integral_congr_ae hGenSplit
    let a (p : SpaceTime) : ℝ := if 0 < p.1 ∧ p.1 < t then φ p.2 else 0
    have hAm : Measurable a := Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)) (hφM.comp measurable_snd) measurable_const
    have hAb : ∃ L, ∀ p : SpaceTime, ‖a p‖ ≤ L := by
      refine ⟨B, fun p => ?_⟩
      by_cases hp : 0 < p.1 ∧ p.1 < t
      · simpa [a, hp, Real.norm_eq_abs] using hB p.2
      · simpa [a, hp] using (abs_nonneg (φ p.2)).trans (hB p.2)
    have hSource : (∫ p, a p * S ω p.1 p.2 ∂intensity) =
        (∫ p, a p * (b ω p.1 p.2 - c ω p.1 p.2) ∂intensity) +
          ∫ p, a p * (d ω p.1 p.2 - e ω p.1 p.2) ∂intensity := by
      simp only [S, mul_add]
      exact integral_add ((hb.sub hc).bdd_mul hAm.aestronglyMeasurable hAb)
        ((hd.sub he).bdd_mul hAm.aestronglyMeasurable hAb)
    change (∫ x, φ x * D ω t x) =
      W.walshProcess N t ω + (1 / 2) * (∫ r in 0..t, ∫ x, ψ x * D ω r x) +
        ∫ p, a p * S ω p.1 p.2 ∂intensity
    rw [hEval, hGen, hSource, hN, Pi.add_apply]
    unfold F₁ F₂
    linarith only [h1, h2]

end SBM

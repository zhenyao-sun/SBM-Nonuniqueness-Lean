import SBM.RegularizedContinuumComparison
import SBM.RegularizedSourceMomentDifference

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace SBM

open SelectionWalshKernelStability SelectionHeatKernelGain
open private regularized_coeff_uniform_sq from SBM.RegularizedLatticeStability
open private ae_le_of_tendstoInMeasure_pair from SBM.RegularizedContinuumComparison

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Realize a prescribed predictable source with a uniform second moment and bounded initial data. -/
theorem WhiteNoise.exists_prescribedRegularizedMildOn (W : WhiteNoise F)
    {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b : Field Ω} (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    {B : ℝ} (hSq : ∀ p : SpaceTime,
      Integrable (fun ω => b ω p.1 p.2 ^ 2) P ∧ (∫ ω, b ω p.1 p.2 ^ 2 ∂P) ≤ B) :
    ∃ u : Field Ω, PrescribedRegularizedMildOn W η T f b u := by
  obtain ⟨u, hu, hInit, hMom, hMild⟩ := W.exists_regularized_prescribed_forcing hη hT
    (BoundedPredictableField.freeHeat f hf hBf) b hb (fun p => (hSq p).1) (fun p => (hSq p).2)
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · exact fun x => ae_of_all _ fun ω => by
      simpa [BoundedPredictableField.freeHeat, heatFlow] using hInit ω 0 x le_rfl
  · obtain ⟨M, hM₀, hM⟩ := hMom T
    exact ⟨M, hM₀, fun t ht x => hM (t, x) ht.2⟩
  · intro t ht x
    obtain ⟨g, hg, he⟩ := hMild t ht x
    refine ⟨g, hg, ?_⟩
    simpa only [BoundedPredictableField.freeHeat, if_pos ht.1.le] using he

private theorem WhiteNoise.exists_boundedPrescribedMildOn (W : WhiteNoise F)
    {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b : Field Ω} (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    {B : ℝ} (hBound : ∀ ω t x, |b ω t x| ≤ B) :
    ∃ u : Field Ω, PrescribedRegularizedMildOn W η T f b u := by
  have hbm := hb.mono F.predictable_le le_rfl
  have hSq (p : SpaceTime) :
      Integrable (fun ω => b ω p.1 p.2 ^ 2) P ∧ (∫ ω, b ω p.1 p.2 ^ 2 ∂P) ≤ B ^ 2 := by
    have hm := hbm.comp (measurable_id.prodMk (measurable_const (a := p)))
    have hPt (ω : Ω) : b ω p.1 p.2 ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (b ω p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound ω p.1 p.2) 2
    have hi := (integrable_const (μ := P) (B ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt ω)
    refine ⟨hi, ?_⟩
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono hi (integrable_const (B ^ 2)) hPt
  exact W.exists_prescribedRegularizedMildOn hη hT hf hBf hb hSq

/-- Pointwise source moment bounds give well-defined differences of
Duhamel terms with the exact heat-kernel moment estimate. -/
private theorem driftConvolution_sub_sq_bound {b c : Field Ω}
    (hb : Measurable (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    (hc : Measurable (fun p : Ω × SpaceTime => c p.1 p.2.1 p.2.2))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) {B C D : ℝ}
    (hB : ∀ p : SpaceTime, p.1 ∈ Ioo 0 t →
      Integrable (fun ω => b ω p.1 p.2 ^ 2) P ∧ (∫ ω, b ω p.1 p.2 ^ 2 ∂P) ≤ B)
    (hC : ∀ p : SpaceTime, p.1 ∈ Ioo 0 t →
      Integrable (fun ω => c ω p.1 p.2 ^ 2) P ∧ (∫ ω, c ω p.1 p.2 ^ 2 ∂P) ≤ C)
    (hD : ∀ p : SpaceTime, p.1 ∈ Ioo 0 t →
      Integrable (fun ω => (b ω p.1 p.2 - c ω p.1 p.2) ^ 2) P ∧
        (∫ ω, (b ω p.1 p.2 - c ω p.1 p.2) ^ 2 ∂P) ≤ D) :
    Integrable (fun ω => (driftConvolution b ω t x - driftConvolution c ω t x) ^ 2) P ∧
      (∫ ω, (driftConvolution b ω t x - driftConvolution c ω t x) ^ 2 ∂P) ≤ t ^ 2 * D := by
  obtain ⟨hbi, _, _⟩ := driftConvolution_secondMoment_bound hb ht x hB
  obtain ⟨hci, _, _⟩ := driftConvolution_secondMoment_bound hc ht x hC
  obtain ⟨_, hi, he⟩ := driftConvolution_secondMoment_bound (d := fun ω r y => b ω r y - c ω r y)
    (hb.sub hc) ht x hD
  have hEq : (fun ω => driftConvolution (fun r s y => b r s y - c r s y) ω t x ^ 2) =ᵐ[P]
      fun ω => (driftConvolution b ω t x - driftConvolution c ω t x) ^ 2 := by
    filter_upwards [hbi, hci] with ω hbi hci
    unfold driftConvolution
    simp_rw [mul_sub]
    rw [integral_sub hbi hci]
  exact ⟨hi.congr hEq, (integral_congr_ae hEq.symm).trans_le he⟩

/-- Stability inputs for two actual continuum fields with the same initial
profile and different explicit sources. Only the source budget remains. -/
private theorem PrescribedRegularizedMildOn.source_comparisonInputs
    {η T a ρ B D Bb Bc : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a)
    {f : ℝ → ℝ} {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    (V : PrescribedRegularizedMildOn W η T f c v)
    (hb : Measurable (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    (hc : Measurable (fun p : Ω × SpaceTime => c p.1 p.2.1 p.2.2))
    (hU : ∀ t ∈ Icc 0 T, ∀ x, Integrable (fun ω => u ω t x ^ 2) P ∧
      (∫ ω, u ω t x ^ 2 ∂P) ≤ B)
    {C : ℝ}
    (hV : ∀ t ∈ Icc 0 T, ∀ x, Integrable (fun ω => v ω t x ^ 2) P ∧
      (∫ ω, v ω t x ^ 2 ∂P) ≤ C)
    (hGain : ∀ (t : Icc (0 : ℝ) T) x,
      Integrable (weightedRow a t (convolutionKernel t x)) intensity ∧
      (∫ p, weightedRow a t (convolutionKernel t x) p ∂intensity) ≤ ρ)
    (hBb : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => b ω p.1 p.2 ^ 2) P ∧ (∫ ω, b ω p.1 p.2 ^ 2 ∂P) ≤ Bb)
    (hBc : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => c ω p.1 p.2 ^ 2) P ∧ (∫ ω, c ω p.1 p.2 ^ 2 ∂P) ≤ Bc)
    (hD : 0 ≤ D) (hErr : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => (b ω p.1 p.2 - c ω p.1 p.2) ^ 2) P ∧
        (∫ ω, (b ω p.1 p.2 - c ω p.1 p.2) ^ 2 ∂P) ≤ D) :
    ComparisonInputs (W.continuumKernelMild f b u U.initial U.mild)
      (W.continuumKernelMild f c v V.initial V.mild) a ρ 0 0 (T ^ 2 * D) (1 + C) := by
  have hu := U.predictable.mono F.predictable_le le_rfl
  have hv := V.predictable.mono F.predictable_le le_rfl
  have hInt (t : Icc (0 : ℝ) T) (x : ℝ) :
      Integrable (fun ω => (u ω t x - v ω t x) ^ 2) P := by
    have hm : Measurable (fun ω : Ω => (ω, ((t : ℝ), x))) := measurable_id.prodMk measurable_const
    have h₁ := (memLp_two_iff_integrable_sq (hu.comp hm).aestronglyMeasurable).2 (hU t t.property x).1
    have h₂ := (memLp_two_iff_integrable_sq (hv.comp hm).aestronglyMeasurable).2 (hV t t.property x).1
    exact (memLp_two_iff_integrable_sq ((hu.sub hv).comp hm).aestronglyMeasurable).1 (h₁.sub h₂)
  have hWeight (t : Icc (0 : ℝ) T) :
      Real.exp (-a * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) t.property.1)
  refine ⟨fun t x => ⟨measurable_convolutionKernel t x, measurable_convolutionKernel t x⟩, ?_,
    hGain, ?_, hu.sub hv, ?_, hInt, ⟨2 * B + 2 * C, ?_⟩, ?_, ?_, ?_⟩
  · intro t x z hz
    have hn : ¬(0 < z.1 ∧ z.1 < (t : ℝ)) := fun h => hz ⟨h.1.le, h.2.le⟩
    simp [convolutionKernel, hn]
  · intro t x
    simp
  · exact (Real.continuous_sqrt.measurable.comp
      ((hv.max (measurable_const (a := (0 : ℝ)))).add_const η)).sub_const _
  · intro t x
    have h₁ := (hU t t.property x).1.const_mul (2 : ℝ)
    have h₂ := (hV t t.property x).1.const_mul (2 : ℝ)
    have hE := integral_mono (hInt t x) (h₁.add h₂) fun ω => show
        (u ω t x - v ω t x) ^ 2 ≤ 2 * u ω t x ^ 2 + 2 * v ω t x ^ 2 by
      nlinarith [sq_nonneg (u ω t x + v ω t x)]
    simp only [Pi.add_apply] at hE
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hE
    exact (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (hWeight t)).trans
      (hE.trans (add_le_add (mul_le_mul_of_nonneg_left (hU t t.property x).2 (by norm_num))
        (mul_le_mul_of_nonneg_left (hV t t.property x).2 (by norm_num))))
  · intro t x
    exact regularized_coeff_uniform_sq hη
      (hv.comp (measurable_id.prodMk (measurable_const (a := ((t : ℝ), x)))))
      (hV t t.property x).1 (hV t t.property x).2
  · intro t x
    change Integrable (fun ω : Ω => (heatFlow f t x - heatFlow f t x) ^ 2) P ∧
      weightedMeanSquare P a t (fun _ => heatFlow f t x - heatFlow f t x) ≤ 0
    simp [weightedMeanSquare]
  · intro t x
    have hTime (p : SpaceTime) (hp : p.1 ∈ Ioo 0 (t : ℝ)) : p.1 ∈ Icc 0 T :=
      ⟨hp.1.le, hp.2.le.trans t.property.2⟩
    obtain ⟨hi, he⟩ := driftConvolution_sub_sq_bound hb hc t.property.1 x
      (fun p hp => hBb p (hTime p hp)) (fun p hp => hBc p (hTime p hp))
      (fun p hp => hErr p (hTime p hp))
    refine ⟨hi, ?_⟩
    change Real.exp (-a * (t : ℝ)) *
      (∫ ω, (driftConvolution b ω t x - driftConvolution c ω t x) ^ 2 ∂P) ≤ T ^ 2 * D
    exact (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (hWeight t)).trans
      (he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.property.1 t.property.2 2) hD))

private def clipSource (A x : ℝ) : ℝ := max (-A) (min A x)

private theorem clipSource_mono (A : ℝ) : Monotone (clipSource A) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private theorem clipSource_abs_le {A : ℝ} (hA : 0 ≤ A) (x : ℝ) : |clipSource A x| ≤ A :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hA) (min_le_left _ _)⟩

private theorem clipSource_error {A : ℝ} (hA : 0 < A) (x : ℝ) :
    (clipSource A x - x) ^ 2 ≤ A⁻¹ ^ 2 * x ^ 4 := by
  by_cases hlo : x < -A
  · rw [clipSource, min_eq_right (by linarith), max_eq_left hlo.le]
    have h₁ : (-A - x) ^ 2 ≤ x ^ 2 := by nlinarith
    have h₂ : A ^ 2 ≤ x ^ 2 := by nlinarith
    refine h₁.trans ?_
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg x)]
  · by_cases hhi : A < x
    · rw [clipSource, min_eq_left hhi.le, max_eq_right (by linarith)]
      have h₁ : (A - x) ^ 2 ≤ x ^ 2 := by nlinarith
      have h₂ : A ^ 2 ≤ x ^ 2 := by nlinarith
      refine h₁.trans ?_
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg x)]
    · simp [clipSource, min_eq_right (le_of_not_gt hhi), max_eq_right (le_of_not_gt hlo)]
      positivity

private theorem clampedSource_tendstoInMeasure
    {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T) {f : ℝ → ℝ}
    {b v : Field Ω} (V : PrescribedRegularizedMildOn W η T f b v)
    (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hFour : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => b ω p.1 p.2 ^ 4) P ∧ (∫ ω, b ω p.1 p.2 ^ 4 ∂P) ≤ C)
    {u : ℕ → Field Ω} (U : ∀ n : ℕ, PrescribedRegularizedMildOn W η T f
      (fun ω t x => clipSource ((n : ℝ) + 1) (b ω t x)) (u n))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    TendstoInMeasure P (fun n ω => u n ω t x) atTop (fun ω => v ω t x) := by
  let A (n : ℕ) : ℝ := (n : ℝ) + 1
  let c (n : ℕ) : Field Ω := fun ω t x => clipSource (A n) (b ω t x)
  have hA (n : ℕ) : 0 < A n := by unfold A; positivity
  have hc (n : ℕ) : Measurable[F.predictable] (fun p : Ω × SpaceTime => c n p.1 p.2.1 p.2.2) :=
    measurable_const.max (measurable_const.min hb)
  have hbM := hb.mono F.predictable_le le_rfl
  have hcM (n : ℕ) := (hc n).mono F.predictable_le le_rfl
  have hbSq (p : SpaceTime) (hp : p.1 ∈ Icc 0 T) :
      Integrable (fun ω => b ω p.1 p.2 ^ 2) P ∧ (∫ ω, b ω p.1 p.2 ^ 2 ∂P) ≤ 1 + C := by
    have hpM := hbM.comp (measurable_id.prodMk (measurable_const (a := p)))
    have hdom : Integrable (fun ω => 1 + b ω p.1 p.2 ^ 4) P :=
      (integrable_const (1 : ℝ)).add (hFour p hp).1
    have hPt (ω : Ω) : b ω p.1 p.2 ^ 2 ≤ 1 + b ω p.1 p.2 ^ 4 := by
      nlinarith [sq_nonneg (b ω p.1 p.2 ^ 2 - 1 / 2)]
    have hi := hdom.mono' (hpM.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPt ω)
    refine ⟨hi, (integral_mono hi hdom hPt).trans ?_⟩
    rw [integral_add (integrable_const _) (hFour p hp).1, integral_const, measureReal_univ_eq_one, one_smul]
    exact add_le_add_left (hFour p hp).2 1
  have hcSq (n : ℕ) (p : SpaceTime) :
      Integrable (fun ω => c n ω p.1 p.2 ^ 2) P ∧ (∫ ω, c n ω p.1 p.2 ^ 2 ∂P) ≤ A n ^ 2 := by
    have hpM := (hcM n).comp (measurable_id.prodMk (measurable_const (a := p)))
    have hPt (ω : Ω) : c n ω p.1 p.2 ^ 2 ≤ A n ^ 2 := by
      rw [← sq_abs (c n ω p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clipSource_abs_le (hA n).le _) 2
    have hi := (integrable_const (μ := P) (A n ^ 2)).mono' (hpM.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt ω)
    exact ⟨hi, by simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono hi (integrable_const _) hPt⟩
  have hErr (n : ℕ) (p : SpaceTime) (hp : p.1 ∈ Icc 0 T) :
      Integrable (fun ω => (c n ω p.1 p.2 - b ω p.1 p.2) ^ 2) P ∧
        (∫ ω, (c n ω p.1 p.2 - b ω p.1 p.2) ^ 2 ∂P) ≤ (A n)⁻¹ ^ 2 * C := by
    have hpM := ((hcM n).sub hbM).comp (measurable_id.prodMk (measurable_const (a := p)))
    have hdom := (hFour p hp).1.const_mul ((A n)⁻¹ ^ 2)
    have hi := hdom.mono' (hpM.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact clipSource_error (hA n) _)
    refine ⟨hi, (integral_mono hi hdom fun ω => clipSource_error (hA n) (b ω p.1 p.2)).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hFour p hp).2 (sq_nonneg _)
  let L := (2 * Real.sqrt η)⁻¹ ^ 2
  have hL : 0 < L := by unfold L; positivity
  let ρ := (12 * L)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (by positivity)
  have hSmall : 6 * (2 * Real.sqrt η)⁻¹ ^ 2 * ρ < 1 := by
    change 6 * L * (12 * L)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨a, ha, hGain⟩ := exists_heat_weightedRow_gain (T := T) hρ
  obtain ⟨B, hB, hV⟩ := V.moments
  let ε (n : ℕ) := T ^ 2 * ((A n)⁻¹ ^ 2 * C)
  have hInv : Tendsto (fun n => (A n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hLim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (((hInv.pow 2).mul_const C).const_mul (T ^ 2))
  refine (convergence_of_kernel_errors hη hT (W.continuumKernelMild f b v V.initial V.mild)
    (fun n => W.continuumKernelMild f (c n) (u n) (U n).initial (U n).mild)
    ha (show 0 ≤ 1 + B by positivity) hSmall (εK := 0) (εI := 0) (εS := ε)
    (fun _ => le_rfl) tendsto_const_nhds tendsto_const_nhds hLim ?_ t x).2
  intro n
  obtain ⟨_, _, hU⟩ := (U n).moments
  exact PrescribedRegularizedMildOn.source_comparisonInputs hη.le ha (U n) V (hcM n) hbM hU hV hGain
    (fun p _ => hcSq n p) hbSq (mul_nonneg (sq_nonneg _) hC) (hErr n)

/-- Same-noise order for actual continuum mild fields with predictable
additive sources having uniform fourth moments on the observation horizon. -/
theorem PrescribedRegularizedMildOn.compare_sources
    {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {f g : ℝ → ℝ} {Cf Cg : ℝ≥0} (hf : LipschitzWith Cf f) (hg : LipschitzWith Cg g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg) (hfg : ∀ x, g x ≤ f x)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    (V : PrescribedRegularizedMildOn W η T g c v)
    (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    (hc : Measurable[F.predictable] (fun p : Ω × SpaceTime => c p.1 p.2.1 p.2.2))
    {Bb Bc : ℝ} (hBb : 0 ≤ Bb) (hBc : 0 ≤ Bc)
    (hB : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => b ω p.1 p.2 ^ 4) P ∧ (∫ ω, b ω p.1 p.2 ^ 4 ∂P) ≤ Bb)
    (hC : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => c ω p.1 p.2 ^ 4) P ∧ (∫ ω, c ω p.1 p.2 ^ 4 ∂P) ≤ Bc)
    (hbc : ∀ ω r x, c ω r x ≤ b ω r x) :
    ∀ t ∈ Icc 0 T, ∀ x, (fun ω => v ω t x) ≤ᵐ[P] fun ω => u ω t x := by
  let A (n : ℕ) := (n : ℝ) + 1
  let b' (n : ℕ) : Field Ω := fun ω t x => clipSource (A n) (b ω t x)
  let c' (n : ℕ) : Field Ω := fun ω t x => clipSource (A n) (c ω t x)
  have hA (n : ℕ) : 0 ≤ A n := by unfold A; positivity
  have hb' (n : ℕ) : Measurable[F.predictable] (fun p : Ω × SpaceTime => b' n p.1 p.2.1 p.2.2) :=
    measurable_const.max (measurable_const.min hb)
  have hc' (n : ℕ) : Measurable[F.predictable] (fun p : Ω × SpaceTime => c' n p.1 p.2.1 p.2.2) :=
    measurable_const.max (measurable_const.min hc)
  have hB' (n : ℕ) (ω : Ω) (r x : ℝ) : |b' n ω r x| ≤ A n := clipSource_abs_le (hA n) _
  have hC' (n : ℕ) (ω : Ω) (r x : ℝ) : |c' n ω r x| ≤ A n := clipSource_abs_le (hA n) _
  choose u' hU using fun n => W.exists_boundedPrescribedMildOn hη hT.le hf.continuous.measurable hBf
    (hb' n) (hB' n)
  choose v' hV using fun n => W.exists_boundedPrescribedMildOn hη hT.le hg.continuous.measurable hBg
    (hc' n) (hC' n)
  intro t ht x
  have hUlim := clampedSource_tendstoInMeasure hη hT.le U hb hBb hB hU ⟨t, ht⟩ x
  have hVlim := clampedSource_tendstoInMeasure hη hT.le V hc hBc hC hV ⟨t, ht⟩ x
  exact ae_le_of_tendstoInMeasure_pair hUlim hVlim fun n =>
    (hU n).compare_bounded_sources hη hT hf hg hBf hBg hfg (hV n) (hb' n) (hc' n)
      (hA n) (hA n) (hB' n) (hC' n)
      (fun ω r x => clipSource_mono _ (hbc ω r x)) t ht x

end SBM

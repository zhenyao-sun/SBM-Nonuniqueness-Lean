import SBM.PredictableConvolution

open MeasureTheory Set Function

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

private theorem measurable_convolutionKernel_endpoints :
    Measurable (fun q : SpaceTime × SpaceTime => convolutionKernel q.1.1 q.1.2 q.2) := by
  have ht : Measurable (fun q : SpaceTime × SpaceTime => q.1.1 - q.2.1) := by fun_prop
  have hx : Measurable (fun q : SpaceTime × SpaceTime => q.1.2 - q.2.2) := by fun_prop
  unfold convolutionKernel heatKernel
  refine Measurable.ite ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)))
    ?_ measurable_const
  refine Measurable.ite (measurableSet_lt measurable_const ht) ?_ measurable_const
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul ht)).inv.mul
    (Real.continuous_exp.measurable.comp ((hx.pow_const 2).neg.div (measurable_const.mul ht)))

private theorem StochasticBasis.measurable_positive_projection (F : StochasticBasis Ω P) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => if 0 < z.2.1 then z.2 else (0, 0)) := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  intro B hB
  let S : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ (univ : Set SpaceTime)}
  have hS : MeasurableSet S := F.predictable_spaceTime MeasurableSet.univ
  have heq : (fun z : Ω × SpaceTime => if 0 < z.2.1 then z.2 else (0, 0)) ⁻¹' B =
      {z | 0 < z.2.1 ∧ z.2 ∈ B} ∪ (if ((0, 0) : SpaceTime) ∈ B then Sᶜ else ∅) := by
    ext z
    by_cases hz : 0 < z.2.1 <;> by_cases hzB : ((0, 0) : SpaceTime) ∈ B <;>
      simp [S, hz, hzB]
  rw [heq]
  apply (F.predictable_spaceTime hB).union
  split
  · exact hS.compl
  · exact MeasurableSet.empty

/-- The deterministic heat convolution of a space-time field. -/
noncomputable def driftConvolution (D : Field Ω) (ω : Ω) (t x : ℝ) : ℝ :=
  ∫ p, convolutionKernel t x p * D ω p.1 p.2 ∂intensity

/-- Deterministically integrating a predictable source against the causal
heat kernel gives a predictable field. -/
theorem StochasticBasis.predictable_driftConvolution (F : StochasticBasis Ω P)
    (D : Field Ω) (hD : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2)) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => driftConvolution D z.1 z.2.1 z.2.2) := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  let Q := (Ω × SpaceTime) × SpaceTime
  let E : Set Q := {z | 0 < z.2.1 ∧ z.2.1 < z.1.2.1}
  let T (z : Ω × SpaceTime) := if 0 < z.2.1 then z.2 else (0, 0)
  have hmT : Measurable T := F.measurable_positive_projection
  have hE : MeasurableSet E := by
    have heq : E = {z : Q | 0 < z.2.1 ∧ z.2.1 < (T z.1).1} := by
      ext z
      by_cases hz : 0 < z.1.2.1
      · simp [E, T, hz]
      · change (0 < z.2.1 ∧ z.2.1 < z.1.2.1) ↔
          (0 < z.2.1 ∧ z.2.1 < (T z.1).1)
        rw [show (T z.1).1 = 0 by simp [T, hz]]
        exact ⟨fun h => (hz (h.1.trans h.2)).elim,
          fun h => (h.1.asymm h.2).elim⟩
    rw [heq]
    exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (hmT.comp measurable_fst)))
  have hsource : Measurable (fun z : E => (z.1.1.1, z.1.2)) := by
    refine measurable_generateFrom ?_
    intro A hA
    rcases hA with ⟨r, B, hB, rfl⟩ | ⟨B, C, _, _, rfl⟩
    · have heq : (fun z : E => (z.1.1.1, z.1.2)) ⁻¹' (B ×ˢ r.region) =
          (Subtype.val : E → Q) ⁻¹' (futureEvent B r.start ×ˢ r.region) := by
        ext z
        simp only [mem_preimage, mem_prod, futureEvent]
        exact ⟨fun hz => ⟨⟨hz.1, ⟨hz.2.1.1.trans z.2.2, mem_univ _⟩⟩, hz.2⟩,
          fun hz => ⟨hz.1.1, hz.2⟩⟩
      rw [heq]
      exact measurable_subtype_coe
        ((F.predictable_futureEvent B r.start r.nonneg_start hB).prod r.measurableSet_region)
    · have heq : (fun z : E => (z.1.1.1, z.1.2)) ⁻¹' (B ×ˢ ({0} ×ˢ C)) = ∅ := by
        ext z
        simp [ne_of_gt z.2.1]
      rw [heq]
      exact MeasurableSet.empty
  let D₀ : Q → ℝ := Function.extend (Subtype.val : E → Q)
    (fun z : E => D z.1.1.1 z.1.2.1 z.1.2.2) (fun _ => 0)
  have hmD₀ : Measurable D₀ := (MeasurableEmbedding.subtype_coe hE).measurable_extend
    (hD.comp hsource) measurable_const
  have hk : Measurable (fun z : Q => convolutionKernel (T z.1).1 (T z.1).2 z.2) :=
    measurable_convolutionKernel_endpoints.comp ((hmT.comp measurable_fst).prodMk measurable_snd)
  have hprod : Measurable (fun z : Q =>
      convolutionKernel (T z.1).1 (T z.1).2 z.2 * D₀ z) := hk.mul hmD₀
  have heq : (fun z : Q => convolutionKernel z.1.2.1 z.1.2.2 z.2 * D z.1.1 z.2.1 z.2.2) =
      fun z => convolutionKernel (T z.1).1 (T z.1).2 z.2 * D₀ z := by
    funext z
    by_cases hz : z ∈ E
    · have ht : 0 < z.1.2.1 := hz.1.trans hz.2
      have hsub : D₀ z = D z.1.1 z.2.1 z.2.2 := by
        exact Subtype.val_injective.extend_apply (fun z : E => D z.1.1.1 z.1.2.1 z.1.2.2)
          (fun _ => 0) ⟨z, hz⟩
      rw [hsub]
      simp [T, ht]
    · have hnr : z ∉ range (Subtype.val : E → Q) := by
        simpa only [Subtype.range_coe] using hz
      have hcut : ¬(0 < z.2.1 ∧ z.2.1 < z.1.2.1) := hz
      simp [convolutionKernel, hcut, D₀, Function.extend_apply' _ _ _ hnr]
  have hactual : Measurable (fun z : Q =>
      convolutionKernel z.1.2.1 z.1.2.2 z.2 * D z.1.1 z.2.1 z.2.2) := heq.symm ▸ hprod
  exact hactual.stronglyMeasurable.integral_prod_right'.measurable

theorem convolutionKernel_nonneg (t x : ℝ) (p : SpaceTime) : 0 ≤ convolutionKernel t x p := by
  unfold convolutionKernel
  split
  · exact heatKernel_nonneg _ _
  · exact le_rfl

theorem delayedConvolutionKernel_nonneg (a t x : ℝ) (p : SpaceTime) :
    0 ≤ delayedConvolutionKernel a t x p := by
  unfold delayedConvolutionKernel
  split
  · exact convolutionKernel_nonneg _ _ _
  · exact le_rfl

private theorem integral_delayedConvolutionKernel_slice {a t x r : ℝ} (ha : 0 ≤ a) :
    (∫ y, delayedConvolutionKernel a t x (r, y)) = (Ioo a t).indicator (fun _ => 1) r := by
  by_cases hr : r ∈ Ioo a t
  · have hpos : 0 < r := ha.trans_lt hr.1
    simp only [delayedConvolutionKernel, convolutionKernel, if_pos hr.1,
      if_pos (show 0 < r ∧ r < t from ⟨hpos, hr.2⟩), indicator_of_mem hr]
    exact integral_heatKernel_sub (sub_pos.mpr hr.2) x
  · by_cases har : a < r
    · have hn : ¬r < t := fun h => hr ⟨har, h⟩
      simp [delayedConvolutionKernel, convolutionKernel, har, hn]
    · simp [delayedConvolutionKernel, har]

theorem integrable_delayedConvolutionKernel {a t : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    Integrable (delayedConvolutionKernel a t x) intensity := by
  rw [intensity_eq_prod]
  refine (integrable_prod_iff (measurable_delayedConvolutionKernel a t x).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun r => ?_), ?_⟩
  · by_cases har : a < r
    · have hr : 0 < r := ha.trans_lt har
      by_cases hrt : r < t
      · simpa only [delayedConvolutionKernel, convolutionKernel, if_pos har, if_pos (And.intro hr hrt)]
          using integrable_heatKernel_sub (sub_pos.mpr hrt) x
      · simp [delayedConvolutionKernel, convolutionKernel, har, hrt]
    · simp [delayedConvolutionKernel, har]
  · simp_rw [Real.norm_of_nonneg (delayedConvolutionKernel_nonneg a t x _),
      integral_delayedConvolutionKernel_slice ha]
    apply Integrable.mono_measure _ Measure.restrict_le_self
    rw [integrable_indicator_iff measurableSet_Ioo]
    letI : IsFiniteMeasure (volume.restrict (Ioo a t)) := ⟨by simp [Real.volume_Ioo]⟩
    exact integrable_const _

/-- The deterministic delayed kernel has mass equal to its time length. -/
theorem integral_delayedConvolutionKernel {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (x : ℝ) :
    (∫ p, delayedConvolutionKernel a t x p ∂intensity) = t - a := by
  have hi := integrable_delayedConvolutionKernel (t := t) ha x
  rw [intensity_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_delayedConvolutionKernel_slice ha]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo a t ⊆ Ioi 0 from fun _ h => ha.trans_lt h.1),
    integral_const, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hat), smul_eq_mul, mul_one]

private theorem delayedConvolutionKernel_zero (t x : ℝ) :
    delayedConvolutionKernel 0 t x = convolutionKernel t x := by
  funext p
  by_cases hp : 0 < p.1 <;> simp [delayedConvolutionKernel, convolutionKernel, hp]

theorem integrable_convolutionKernel (t x : ℝ) : Integrable (convolutionKernel t x) intensity := by
  rw [← delayedConvolutionKernel_zero]
  exact integrable_delayedConvolutionKernel (t := t) le_rfl x

theorem integral_convolutionKernel {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (∫ p, convolutionKernel t x p ∂intensity) = t := by
  rw [← delayedConvolutionKernel_zero, integral_delayedConvolutionKernel le_rfl ht, sub_zero]

/-- The deterministic convolution driven only by source times after an
intermediate time. -/
noncomputable def driftConvolutionAfter (D : Field Ω) (a : ℝ) (ω : Ω) (t x : ℝ) : ℝ :=
  ∫ p, delayedConvolutionKernel a t x p * D ω p.1 p.2 ∂intensity

theorem StochasticBasis.predictable_driftConvolutionAfter (F : StochasticBasis Ω P)
    (D : Field Ω)
    (hD : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    {a : ℝ} (ha : 0 ≤ a) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => driftConvolutionAfter D a z.1 z.2.1 z.2.2) := by
  let D' : Field Ω := fun ω r y => (futureEvent (univ : Set Ω) a).indicator
    (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2) (ω, r, y)
  have hpred : Measurable[F.predictable] (fun z : Ω × SpaceTime => D' z.1 z.2.1 z.2.2) :=
    hD.indicator (F.predictable_futureEvent univ a ha MeasurableSet.univ)
  have heq (z : Ω × SpaceTime) :
      driftConvolution D' z.1 z.2.1 z.2.2 = driftConvolutionAfter D a z.1 z.2.1 z.2.2 := by
    unfold driftConvolution driftConvolutionAfter
    apply integral_congr_ae
    exact ae_of_all _ (fun p => by
      by_cases hp : a < p.1 <;> simp [D', futureEvent, delayedConvolutionKernel, hp])
  simpa only [heq] using F.predictable_driftConvolution D' hpred

private theorem integrable_weight_mul_of_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (w f : Y → ℝ) (hw : Measurable w) (hf : Measurable f) (hw₀ : ∀ y, 0 ≤ w y)
    (hwI : Integrable w μ) (hF : Integrable (fun y => w y * f y ^ 2) μ) :
    Integrable (fun y => w y * f y) μ := by
  exact (hwI.add hF).mono' (hw.mul hf).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₀ y)]
      calc
        _ ≤ w y * (1 + f y ^ 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [sq_abs (f y), sq_nonneg (|f y| - 1 / 2)]) (hw₀ y)
        _ = _ := by dsimp; ring)

private theorem integral_sq_of_weighted_integral_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (w f : Y → ℝ) (hw : Measurable w) (hf : Measurable f) (hw₀ : ∀ y, 0 ≤ w y)
    (hwI : Integrable w μ) (hF : Integrable (fun y => w y * f y ^ 2) μ)
    (hmass : 0 < ∫ y, w y ∂μ) :
    (∫ y, w y * f y ∂μ) ^ 2 ≤ (∫ y, w y ∂μ) * ∫ y, w y * f y ^ 2 ∂μ := by
  have hA := integrable_weight_mul_of_sq w f hw hf hw₀ hwI hF
  let A := ∫ y, w y * f y ∂μ
  let B := ∫ y, w y ∂μ
  let C := ∫ y, w y * f y ^ 2 ∂μ
  let d := A / B
  have hEq : (∫ y, w y * (f y - d) ^ 2 ∂μ) = C - A ^ 2 / B := by
    have hpoint (y : Y) :
        w y * (f y - d) ^ 2 = (w y * f y ^ 2 - 2 * d * (w y * f y)) + d ^ 2 * w y := by ring
    simp_rw [hpoint]
    have hsub : Integrable (fun y => w y * f y ^ 2 - 2 * d * (w y * f y)) μ :=
      hF.sub (hA.const_mul _)
    rw [integral_add hsub (hwI.const_mul _), integral_sub hF (hA.const_mul _), integral_const_mul,
      integral_const_mul]
    change C - 2 * d * A + d ^ 2 * B = C - A ^ 2 / B
    unfold d
    field_simp [show B ≠ 0 from hmass.ne']
    ring
  have hn : 0 ≤ ∫ y, w y * (f y - d) ^ 2 ∂μ :=
    integral_nonneg fun y => mul_nonneg (hw₀ y) (sq_nonneg _)
  rw [hEq] at hn
  exact ((div_le_iff₀ hmass).mp (sub_nonneg.mp hn)).trans_eq (mul_comm C B)

set_option maxHeartbeats 600000 in
/-- A uniform pointwise second moment on the source bounds the squared
deterministic convolution by the squared elapsed time. -/
theorem StochasticBasis.driftConvolutionAfter_sq_bound (F : StochasticBasis Ω P) [SFinite P]
    (D : Field Ω)
    (hD : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    {M : ℝ} (hi : ∀ p : SpaceTime, Integrable (fun ω => D ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, D ω p.1 p.2 ^ 2 ∂P) ≤ M)
    {a t : ℝ} (ha : 0 ≤ a) (ht : a < t) (x : ℝ) :
    Integrable (fun ω => driftConvolutionAfter D a ω t x ^ 2) P ∧
      (∫ ω, driftConvolutionAfter D a ω t x ^ 2 ∂P) ≤ (t - a) ^ 2 * M := by
  have hm : Measurable (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2) :=
    hD.mono F.predictable_le le_rfl
  let w := delayedConvolutionKernel a t x
  let A : Ω × SpaceTime → ℝ := fun z => w z.2 * D z.1 z.2.1 z.2.2 ^ 2
  have hw := measurable_delayedConvolutionKernel a t x
  have hwi := integrable_delayedConvolutionKernel (t := t) ha x
  have hmass := integral_delayedConvolutionKernel ha ht.le x
  obtain ⟨hA, hAb⟩ := integral_noise_weight_mul_le w hw (delayedConvolutionKernel_nonneg a t x)
    hwi (fun z => D z.1 z.2.1 z.2.2 ^ 2) (hm.pow_const 2) (fun _ => sq_nonneg _) hi hb
  have hAi : Integrable A (P.prod intensity) := hA
  have hside : Integrable (fun ω => (t - a) * ∫ p, A (ω, p) ∂intensity) P :=
    hAi.integral_prod_left.const_mul _
  have hpoint : ∀ᵐ ω ∂P, driftConvolutionAfter D a ω t x ^ 2 ≤
      (t - a) * ∫ p, A (ω, p) ∂intensity := by
    filter_upwards [hAi.prod_right_ae] with ω hω
    have hf : Measurable (fun p : SpaceTime => D ω p.1 p.2) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have h := integral_sq_of_weighted_integral_le w (fun p => D ω p.1 p.2) hw hf
      (delayedConvolutionKernel_nonneg a t x) hwi hω (by simpa only [w, hmass] using sub_pos.mpr ht)
    simpa only [w, driftConvolutionAfter, hmass, A] using h
  have hpred := (F.predictable_driftConvolutionAfter D hD ha).mono F.predictable_le le_rfl
  have hs : Measurable (fun ω : Ω => (ω, (t, x))) := measurable_id.prodMk measurable_const
  have hmeas : Measurable (fun ω => driftConvolutionAfter D a ω t x ^ 2) :=
    (hpred.comp hs).pow_const 2
  have hdi : Integrable (fun ω => driftConvolutionAfter D a ω t x ^ 2) P :=
    hside.mono' hmeas.aestronglyMeasurable (hpoint.mono fun ω hω => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hdi, ?_⟩
  calc
    _ ≤ ∫ ω, (t - a) * ∫ p, A (ω, p) ∂intensity ∂P := integral_mono_ae hdi hside hpoint
    _ = (t - a) * ∫ z, A z ∂noiseProductMeasure P := by rw [integral_const_mul, ← integral_prod _ hAi]; rfl
    _ ≤ (t - a) * (M * (t - a)) := mul_le_mul_of_nonneg_left (by simpa only [w, hmass] using hAb) (sub_nonneg.mpr ht.le)
    _ = _ := by ring

theorem StochasticBasis.driftConvolution_sq_bound (F : StochasticBasis Ω P) [SFinite P]
    (D : Field Ω)
    (hD : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    {M : ℝ} (hi : ∀ p : SpaceTime, Integrable (fun ω => D ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, D ω p.1 p.2 ^ 2 ∂P) ≤ M)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun ω => driftConvolution D ω t x ^ 2) P ∧
      (∫ ω, driftConvolution D ω t x ^ 2 ∂P) ≤ t ^ 2 * M := by
  simpa only [driftConvolutionAfter, delayedConvolutionKernel_zero, driftConvolution, sub_zero]
    using F.driftConvolutionAfter_sq_bound D hD hi hb le_rfl ht x

/-- The source has integrable delayed convolution sections almost surely
under a uniform pointwise second-moment bound. -/
theorem ae_integrable_delayedSource [SFinite P] (D : Field Ω)
    (hD : Measurable (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    {M : ℝ} (hi : ∀ p : SpaceTime, Integrable (fun ω => D ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, D ω p.1 p.2 ^ 2 ∂P) ≤ M)
    {a : ℝ} (ha : 0 ≤ a) (t x : ℝ) :
    ∀ᵐ ω ∂P, Integrable (fun p => delayedConvolutionKernel a t x p * D ω p.1 p.2) intensity := by
  let w := delayedConvolutionKernel a t x
  have hw := measurable_delayedConvolutionKernel a t x
  have hwi := integrable_delayedConvolutionKernel (t := t) ha x
  have hwn := delayedConvolutionKernel_nonneg a t x
  obtain ⟨hA, _⟩ := integral_noise_weight_mul_le w hw hwn hwi
    (fun z => D z.1 z.2.1 z.2.2 ^ 2) (hD.pow_const 2) (fun _ => sq_nonneg _) hi hb
  change Integrable (fun z : Ω × SpaceTime => w z.2 * D z.1 z.2.1 z.2.2 ^ 2) (P.prod intensity) at hA
  filter_upwards [hA.prod_right_ae] with ω hω
  exact integrable_weight_mul_of_sq w _ hw
    (hD.comp (measurable_const.prodMk measurable_id)) hwn hwi hω

theorem ae_integrable_convolutionSource [SFinite P] (D : Field Ω)
    (hD : Measurable (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    {M : ℝ} (hi : ∀ p : SpaceTime, Integrable (fun ω => D ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, D ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (t x : ℝ) :
    ∀ᵐ ω ∂P, Integrable (fun p => convolutionKernel t x p * D ω p.1 p.2) intensity := by
  simpa only [delayedConvolutionKernel_zero] using ae_integrable_delayedSource D hD hi hb le_rfl t x

end SBM

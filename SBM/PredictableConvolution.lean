import SBM.ConvolutionEnergy

open MeasureTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A deterministic spatial event restricted to a bounded positive time interval
is predictable, even for a spatial event of infinite volume. -/
theorem StochasticBasis.predictable_timeCut_spatial (F : StochasticBasis Ω P)
    {t : ℝ} (ht : 0 ≤ t) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet[F.predictable] (univ ×ˢ (Ioc 0 t ×ˢ B)) := by
  let r (n : ℕ) : Rectangle :=
    { noiseWindow n with
      stop := t
      start_le_stop := ht
      spatial := B ∩ (noiseWindow n).spatial
      measurable_spatial := hB.inter (noiseWindow n).measurable_spatial
      finite_spatial := (measure_mono inter_subset_right).trans_lt (noiseWindow n).finite_spatial }
  have hgen (n : ℕ) : MeasurableSet[F.predictable] (univ ×ˢ (r n).region) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨r n, univ, MeasurableSet.univ, rfl⟩)
  have heq : (univ : Set Ω) ×ˢ (Ioc 0 t ×ˢ B) = ⋃ n, univ ×ˢ (r n).region := by
    ext z
    simp only [r, Rectangle.region, noiseWindow, mem_prod, mem_univ, true_and, mem_iUnion,
      mem_inter_iff, mem_Icc]
    refine ⟨fun hz => ?_, fun ⟨_, hn⟩ => ⟨hn.1, hn.2.1⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |z.2.2|
    exact ⟨n, hz.1, hz.2, (abs_lt.mp hn).1.le, (abs_lt.mp hn).2.le⟩
  rw [heq]
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  exact MeasurableSet.iUnion hgen

private noncomputable def clippedSpaceTime (t : ℝ) (z : Ω × SpaceTime) : SpaceTime :=
  (max z.2.1 0, (timeCut Ω t).indicator (fun z : Ω × SpaceTime => z.2.2) z)

private theorem StochasticBasis.measurable_clippedSpaceTime (F : StochasticBasis Ω P)
    {t : ℝ} (ht : 0 ≤ t) : Measurable[F.predictable] (clippedSpaceTime (Ω := Ω) t) := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  let τ (z : Ω × SpaceTime) : ℝ := (clippedSpaceTime t z).1
  have hτ : Measurable τ := by
    apply measurable_of_Iic
    intro a
    by_cases ha : 0 ≤ a
    · have heq : τ ⁻¹' Iic a = timeCut Ω a ∪ {z : Ω × SpaceTime | z.2.1 ≤ 0} := by
        ext z
        simp only [τ, clippedSpaceTime, mem_preimage, mem_Iic, max_le_iff, ha, and_true, timeCut,
          mem_union, mem_prod, mem_univ, true_and, and_true, mem_Ioc, mem_setOf_eq]
        constructor
        · intro hz
          rcases le_or_gt z.2.1 0 with h | h
          · exact Or.inr h
          · exact Or.inl ⟨h, hz⟩
        · exact fun h => h.elim And.right (fun h => h.trans ha)
      rw [heq]
      have hnonpos : {z : Ω × SpaceTime | z.2.1 ≤ 0} = (⋃ n : ℕ, timeCut Ω n)ᶜ := by
        ext z
        simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, timeCut, mem_prod, mem_univ,
          true_and, and_true, mem_Ioc]
        constructor
        · exact fun hz ⟨_, hn⟩ => (not_lt_of_ge hz) hn.1
        · exact fun hz => le_of_not_gt fun hp =>
            hz ⟨_, hp, (exists_nat_gt z.2.1).choose_spec.le⟩
      rw [hnonpos]
      exact (F.predictable_timeCut a).union
        (MeasurableSet.iUnion fun n : ℕ => F.predictable_timeCut n).compl
    · have heq : τ ⁻¹' Iic a = ∅ := by
        ext z
        simp [τ, clippedSpaceTime, ha]
      rw [heq]
      exact MeasurableSet.empty
  let ξ (z : Ω × SpaceTime) : ℝ := (clippedSpaceTime t z).2
  have hξ : Measurable ξ := by
    intro B hB
    have hpre : ξ ⁻¹' B =
        (univ ×ˢ (Ioc 0 t ×ˢ B)) ∪ (if (0 : ℝ) ∈ B then (timeCut Ω t)ᶜ else ∅) := by
      ext z
      by_cases h : z ∈ timeCut Ω t
      · have hn : 0 < z.2.1 ∧ z.2.1 ≤ t := by simpa [timeCut] using h
        by_cases hb : (0 : ℝ) ∈ B <;> simp [ξ, clippedSpaceTime, h, hn, hb]
      · have hn : ¬(0 < z.2.1 ∧ z.2.1 ≤ t) := by simpa [timeCut] using h
        by_cases hb : (0 : ℝ) ∈ B <;> simp [ξ, clippedSpaceTime, h, hn, hb]
    rw [hpre]
    apply (F.predictable_timeCut_spatial ht hB).union
    split
    · exact (F.predictable_timeCut t).compl
    · exact MeasurableSet.empty
  exact hτ.prodMk hξ

/-- A Borel space-time set becomes predictable when restricted to positive time. -/
theorem StochasticBasis.predictable_spaceTime (F : StochasticBasis Ω P)
    {B : Set SpaceTime} (hB : MeasurableSet B) :
    MeasurableSet[F.predictable] {z : Ω × SpaceTime | 0 < z.2.1 ∧ z.2 ∈ B} := by
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  have hmeas (n : ℕ) :
      MeasurableSet (timeCut Ω n ∩ clippedSpaceTime (Ω := Ω) n ⁻¹' B) :=
    (F.predictable_timeCut n).inter ((F.measurable_clippedSpaceTime (Nat.cast_nonneg n)) hB)
  have heq : {z : Ω × SpaceTime | 0 < z.2.1 ∧ z.2 ∈ B} =
      ⋃ n : ℕ, timeCut Ω n ∩ clippedSpaceTime (Ω := Ω) n ⁻¹' B := by
    ext z
    have hclip (n : ℕ) (hz : z ∈ timeCut Ω n) : clippedSpaceTime (Ω := Ω) n z = z.2 := by
      have hpos : 0 < z.2.1 := (show 0 < z.2.1 ∧ z.2.1 ≤ n by simpa [timeCut] using hz).1
      simp [clippedSpaceTime, hpos.le, hz]
    refine ⟨fun ⟨ht, hz⟩ => ?_, fun hz => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt z.2.1
      have hcut : z ∈ timeCut Ω n := by simp [timeCut, ht, hn.le]
      exact mem_iUnion.mpr ⟨n, hcut, by simpa only [mem_preimage, hclip n hcut] using hz⟩
    · obtain ⟨n, hcut, hz⟩ := mem_iUnion.mp hz
      exact ⟨(show 0 < z.2.1 ∧ z.2.1 ≤ n by simpa [timeCut] using hcut).1,
        by simpa only [mem_preimage, hclip n hcut] using hz⟩
  rw [heq]
  exact MeasurableSet.iUnion hmeas

/-- Deterministic heat kernel weights in the stochastic convolution are predictable. -/
theorem StochasticBasis.predictable_convolutionKernel (F : StochasticBasis Ω P)
    (t x : ℝ) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => convolutionKernel t x z.2) := by
  classical
  by_cases ht : 0 ≤ t
  · have heq : (fun z : Ω × SpaceTime => convolutionKernel t x z.2) =
        fun z => convolutionKernel t x (clippedSpaceTime t z) := by
      funext z
      by_cases hs : 0 < z.2.1
      · by_cases hst : z.2.1 < t
        · have hz : z ∈ timeCut Ω t := by simp [timeCut, hs, hst.le]
          simp [clippedSpaceTime, hs.le, hz]
        · simp [convolutionKernel, clippedSpaceTime, hs.le, hst]
      · simp [convolutionKernel, clippedSpaceTime, hs, le_of_not_gt hs]
    rw [heq]
    exact (measurable_convolutionKernel t x).comp (F.measurable_clippedSpaceTime ht)
  · have heq : (fun z : Ω × SpaceTime => convolutionKernel t x z.2) = fun _ => 0 := by
      funext z
      exact if_neg fun h => ht (h.1.trans h.2).le
    rw [heq]
    exact measurable_const

/-- Construct the predictable Walsh integrand for a regularized convolution
from pointwise second-moment control of the predictable input field. -/
noncomputable def PredictableL2.ofRegularizedConvolution {F : StochasticBasis Ω P}
    [IsProbabilityMeasure P] {η : ℝ} (hη : 0 ≤ η) (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ}
    (hi : ∀ p : SpaceTime, Integrable (fun ω => u ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : PredictableL2 F := by
  let D (z : Ω × SpaceTime) := regularizedCoeff η (u z.1 z.2.1 z.2.2)
  have hpred : Measurable[F.predictable] D := by
    unfold D regularizedCoeff
    exact (Real.continuous_sqrt.measurable.comp ((hu.max measurable_const).add_const η)).sub_const _
  have hval : Measurable[F.predictable] (regularizedConvolutionIntegrand η u t x) :=
    (F.predictable_convolutionKernel t x).mul hpred
  refine ⟨regularizedConvolutionIntegrand η u t x, hval,
    (memLp_two_iff_integrable_sq (hval.mono F.predictable_le le_rfl).aestronglyMeasurable).mpr ?_⟩
  have hm : Measurable D := hpred.mono F.predictable_le le_rfl
  have hbound (z : Ω × SpaceTime) : D z ^ 2 ≤ 1 + u z.1 z.2.1 z.2.2 ^ 2 := by
    let a := u z.1 z.2.1 z.2.2
    have hc : D z ^ 2 ≤ max a 0 := by
      change regularizedCoeff η a ^ 2 ≤ max a 0
      simpa [regularizedCoeff, max_eq_left (le_max_right a 0)] using
        regularizedCoeff_sq_le hη (le_max_right a 0)
    refine hc.trans (max_le ?_ (by positivity))
    nlinarith [sq_nonneg (a - 1 / 2)]
  have hDi (p : SpaceTime) : Integrable (fun ω => D (ω, p) ^ 2) P :=
    ((integrable_const 1).add (hi p)).mono'
      (((hm.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg (D (ω, p)))]
        exact hbound (ω, p))
  have hDb (p : SpaceTime) : (∫ ω, D (ω, p) ^ 2 ∂P) ≤ 1 + M := by
    calc
      _ ≤ ∫ ω, (1 + u ω p.1 p.2 ^ 2) ∂P :=
        integral_mono (hDi p) ((integrable_const 1).add (hi p)) (fun ω => hbound (ω, p))
      _ ≤ _ := by rw [integral_add (integrable_const _) (hi p)]; simpa using hb p
  obtain ⟨hwi, _⟩ := integral_convolutionEnergy_le ht x (fun z => D z ^ 2)
    (hm.pow_const 2) (fun _ => sq_nonneg _) hDi hDb
  simpa only [regularizedConvolutionIntegrand, mul_pow, D] using hwi

end SBM

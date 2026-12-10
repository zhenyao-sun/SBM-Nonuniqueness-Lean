import SBM.RandomSourceBump
import SBM.WhiteNoiseSpatialBrownian

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal

namespace SBM

open SelectionSourceBudget

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private theorem WhiteNoise.integral_bump_congr_on_past (W : WhiteNoise F)
    {s : ℝ} (hs : 0 ≤ s) (A : Set Ω) (hA : MeasurableSet[F.filtration s] A)
    (g h : PredictableL2 F)
    (hzero : ∀ (z : Ω × SpaceTime), z.2.1 ≤ s → g.val z = 0 ∧ h.val z = 0)
    (heq : ∀ (z : Ω × SpaceTime), z.1 ∈ A → g.val z = h.val z) :
    (W.walshIntegral.integral g : Ω → ℝ) =ᵐ[P.restrict A] W.walshIntegral.integral h := by
  let S := futureEvent A s
  have hS : MeasurableSet[F.predictable] S := F.predictable_futureEvent A s hs hA
  have hz (u : PredictableL2 F) (hu : ∀ z : Ω × SpaceTime, z.2.1 ≤ s → u.val z = 0) :
      W.walshIntegral.integral (u.restrictTime s) = 0 := by
    have hcut : (u.restrictTime s).val = 0 := by
      ext z
      change (timeCut Ω s).indicator u.val z = 0
      by_cases hz : z ∈ timeCut Ω s
      · rw [indicator_of_mem hz, hu z hz.2.1.2]
      · rw [indicator_of_notMem hz]
    simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 u u (u.restrictTime s)
      (ae_of_all _ fun z => by simp [hcut])
  have hg := W.integral_futureEvent g A s hs hA
  have hh := W.integral_futureEvent h A s hs hA
  have hEq : W.walshIntegral.integral (g.restrict S hS) =
      W.walshIntegral.integral (h.restrict S hS) := by
    have he : ∀ᵐ z ∂noiseProductMeasure P, (g.restrict S hS).val z =
        1 * (h.restrict S hS).val z + 0 * (h.restrict S hS).val z := by
      apply ae_of_all
      intro z
      change S.indicator g.val z = 1 * S.indicator h.val z + 0 * S.indicator h.val z
      by_cases hz : z ∈ S
      · simp only [indicator_of_mem hz, one_mul, zero_mul, add_zero, heq z hz.1]
      · simp only [indicator_of_notMem hz, mul_zero, add_zero]
    simpa only [one_smul, zero_smul, add_zero] using
      W.walshIntegral.linear 1 0 (h.restrict S hS) (h.restrict S hS) (g.restrict S hS) he
  have hzeroG := hz g (fun z hz => (hzero z hz).1)
  have hzeroH := hz h (fun z hz => (hzero z hz).2)
  have hAE : A.indicator (fun ω => W.walshIntegral.integral g ω -
      W.walshIntegral.integral (g.restrictTime s) ω) =ᵐ[P]
      A.indicator (fun ω => W.walshIntegral.integral h ω -
        W.walshIntegral.integral (h.restrictTime s) ω) :=
    hg.symm.trans (hEq ▸ hh)
  filter_upwards [ae_restrict_of_ae hAE, ae_restrict_mem (F.filtration.le s A hA),
    ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 P)] with ω hω hmem h0
  simpa only [indicator_of_mem hmem, hzeroG, hzeroH, h0, Pi.zero_apply, sub_zero] using hω

set_option maxHeartbeats 700000 in
/-- A source bump chosen measurably at the start from a countable family
has the same Gaussian increment law as a fixed bump, independently
of the entire filtration at that start. -/
theorem WhiteNoise.countableSourceBump_law_indep (W : WhiteNoise F)
    {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {s t m : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hm : 0 < m)
    (c : ι → ℝ) (hc : Measurable c) {J : Ω → ι} (hJ : Measurable[F.filtration s] J)
    {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) :
    let g := PredictableL2.ofStartMeasurableBump hs hst hm (hc.comp hJ) hw hunit
    let I : Ω → ℝ := W.walshIntegral.integral g
    HasLaw I (gaussianReal 0 (t - s).toNNReal) P ∧
      Indep ((borel ℝ).comap I) (F.filtration s) P := by
  classical
  intro g I
  let N := gaussianReal 0 (t - s).toNNReal
  let A (j : ι) := J ⁻¹' {j}
  have hAm (j : ι) : MeasurableSet[F.filtration s] (A j) := hJ (measurableSet_singleton j)
  let b (j : ι) := sourceBump m (c j) w
  have hbm (j : ι) : Measurable (b j) := by
    unfold b sourceBump
    exact (hw.comp (by fun_prop)).const_mul _
  have hbu (j : ι) : (∫ y, b j y ^ 2) = 1 :=
    (SelectionBrownianSource.integral_sourceBump_sq hm (c j) w).trans hunit
  have hLp (j : ι) : MemLp (b j) 2 volume := by
    apply (memLp_two_iff_integrable_sq (hbm j).aestronglyMeasurable).mpr
    by_contra h
    have hnorm := hbu j
    rw [integral_undef h] at hnorm
    exact zero_ne_one hnorm
  let g' (j : ι) : PredictableL2 F := PredictableL2.ofSpatialWeight hs hst (hbm j) (hLp j)
  let I' (j : ι) : Ω → ℝ := W.walshIntegral.integral (g' j)
  have hlocal (j : ι) : I =ᵐ[P.restrict (A j)] I' j := by
    apply W.integral_bump_congr_on_past hs (A j) (hAm j)
    · intro z hz
      have hh : z.2.1 ∉ Ioc s t := fun h => hz.not_gt h.1
      change spatialWeightIntegrand (sourceBump m (c (J z.1)) w) s t z.2 = 0 ∧
        spatialWeightIntegrand (b j) s t z.2 = 0
      simp only [spatialWeightIntegrand, indicator_of_notMem hh, and_self]
    · intro z hz
      have hj : J z.1 = j := hz
      change spatialWeightIntegrand (sourceBump m (c (J z.1)) w) s t z.2 =
        spatialWeightIntegrand (b j) s t z.2
      rw [hj]
  have hIm : AEMeasurable I P := (Lp.aestronglyMeasurable _).aemeasurable
  have hpiece (j : ι) (S : Set Ω) (hS : MeasurableSet[F.filtration s] S)
      (T : Set ℝ) (hT : MeasurableSet T) :
      P ((S ∩ A j) ∩ I ⁻¹' T) = P (S ∩ A j) * N T := by
    have hAstd := F.filtration.le s _ (hAm j)
    have hSstd := F.filtration.le s _ (hS.inter (hAm j))
    have hm' : AEMeasurable (I' j) P := (Lp.aestronglyMeasurable _).aemeasurable
    have he0 : I =ᵐ[P.restrict (S ∩ A j)] I' j :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hlocal j)
    have he : P ((S ∩ A j) ∩ I ⁻¹' T) = P ((S ∩ A j) ∩ I' j ⁻¹' T) := by
      have h := measure_congr (he0.preimage T)
      have hle := Measure.restrict_le_self (μ := P) (s := S ∩ A j)
      rw [Measure.restrict_apply₀ ((hIm.mono_measure hle).nullMeasurable hT), Measure.restrict_apply₀
        ((hm'.mono_measure hle).nullMeasurable hT), inter_comm (I ⁻¹' T), inter_comm (I' j ⁻¹' T)] at h
      exact h
    have ⟨hLaw, hInd⟩ := W.spatialWeight_law_indep hs hst (hbm j) (hLp j)
    have hLaw' : HasLaw (I' j) N P := by simpa only [I', g', hbu j, mul_one, N] using hLaw
    rw [he, (Indep_iff _ _ _).mp hInd.symm _ _
      (hS.inter (hAm j)) (measurableSet_comap.mpr ⟨T, hT, rfl⟩)]
    rw [← Measure.map_apply_of_aemeasurable hm' hT, hLaw'.map_eq]
  have hfactor (S : Set Ω) (hS : MeasurableSet[F.filtration s] S)
      (T : Set ℝ) (hT : MeasurableSet T) : P (S ∩ I ⁻¹' T) = P S * N T := by
    have hSstd := F.filtration.le s _ hS
    have hDis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.symm.trans hj)
    have hUn : (⋃ j, S ∩ A j) = S := by
      ext ω
      rw [mem_iUnion]
      exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨J ω, h, rfl⟩⟩
    have hUn' : (⋃ j, (S ∩ A j) ∩ I ⁻¹' T) = S ∩ I ⁻¹' T := by
      rw [← iUnion_inter, hUn]
    have hAd (j : ι) : MeasurableSet (S ∩ A j) :=
      hSstd.inter (F.filtration.le s _ (hAm j))
    rw [← hUn', measure_iUnion₀
      (fun _ _ h => (Disjoint.mono (inter_subset_left.trans inter_subset_right)
        (inter_subset_left.trans inter_subset_right) (hDis h)).aedisjoint)
      (fun j => (hAd j).nullMeasurableSet.inter (hIm.nullMeasurable hT))]
    simp_rw [hpiece _ S hS T hT]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion (fun _ _ h =>
      Disjoint.mono inter_subset_right inter_subset_right (hDis h)) hAd, hUn]
  have hLaw : HasLaw I N P := by
    refine ⟨hIm, ?_⟩
    apply Measure.ext
    intro T hT
    rw [Measure.map_apply_of_aemeasurable hIm hT]
    simpa only [univ_inter, measure_univ, one_mul] using hfactor univ MeasurableSet.univ T hT
  refine ⟨hLaw, ?_⟩
  apply Indep.symm
  rw [Indep_iff]
  intro S T hS hT
  obtain ⟨U, hU, rfl⟩ := measurableSet_comap.mp hT
  rw [hfactor S hS U hU, ← hLaw.map_eq, Measure.map_apply_of_aemeasurable hIm hU]

end SBM

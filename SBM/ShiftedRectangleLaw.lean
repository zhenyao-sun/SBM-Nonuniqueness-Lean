import SBM.ShiftedRectangleValue
import SBM.ShiftedWalshFiniteSum
import SBM.RectangleSliceVariance
import SBM.GaussianPartitionSum
import SBM.FiniteVectorIndependence

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 650000 in
/-- The scalar shifted spatial laws determine the exact rectangle
covariance and future independence for every finite rectangle family. -/
theorem WhiteNoise.shiftedRectangle_linear_law_indep (W : WhiteNoise F) (k : PredictableL2 F)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    {T : ℝ} (hT : 0 ≤ T) (hG : W.HasShiftedSpatialLaw k Q hT)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {n : ℕ} (R : Fin n → Rectangle)
    (hs : ∀ j, t ≤ (R j).start) (he : ∀ j, (R j).stop ≤ T) (a : Fin n → ℝ) :
    let X (ω : Ω) := ∑ j, a j * W.shiftedRectangleValue k hT (R j) ω
    HasLaw X (gaussianReal 0 (∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)).toNNReal) Q ∧
      Indep ((borel ℝ).comap X) (F.filtration t) Q := by
  classical
  intro X
  let S := insert t ((Finset.univ.image fun j => (R j).start) ∪
    (Finset.univ.image fun j => (R j).stop))
  have hSt : t ∈ S := Finset.mem_insert_self _ _
  have hSs (j : Fin n) : (R j).start ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hSe (j : Fin n) : (R j).stop ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hST {x : ℝ} (hx : x ∈ S) : x ∈ Icc t T := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, htT⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨hs j, (R j).start_le_stop.trans (he j)⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hs j).trans (R j).start_le_stop, he j⟩
  obtain ⟨N, c, hc, hcS, hSc⟩ := exists_endpoint_clock S ⟨t, hSt⟩
  have hcT (i : ℕ) : c i ∈ Icc (0 : ℝ) T :=
    ⟨ht.trans (hST (hcS i)).1, (hST (hcS i)).2⟩
  have hstarts : ∀ j, ∃ i ≤ N, c i = (R j).start := fun j => hSc _ (hSs j)
  have hstops : ∀ j, ∃ i ≤ N, c i = (R j).stop := fun j => hSc _ (hSe j)
  let w (i : ℕ) := rectangleSliceWeight R a (c i) (c (i + 1))
  have hw (i : ℕ) : Measurable (w i) := measurable_rectangleSliceWeight R a _ _
  have hW (i : ℕ) : MemLp (w i) 2 volume := memLp_rectangleSliceWeight R a _ _
  let Δ (i : ℕ) := W.shiftedSpatialValue k hT (hw i) (hW i) (c (i + 1)) -
    W.shiftedSpatialValue k hT (hw i) (hW i) (c i)
  let v (i : ℕ) := (c (i + 1) - c i) * ∫ y, w i y ^ 2
  have hlaw (i : ℕ) : HasLaw (Δ i) (gaussianReal 0 (v i).toNNReal) Q ∧
      Indep ((borel ℝ).comap (Δ i)) (F.filtration (c i)) Q := by
    simpa only [Δ, v, mul_comm] using hG (hw i) (hW i) (c i) (hcT i) (c (i + 1)) (hcT _) (hc i.le_succ)
  have hsum := gaussian_partition_sum_law_indep F.filtration c hc (hST (hcS 0)).1 Δ v N
    (fun i _ => W.shiftedSpatialValue_increment_measurable k hT (hw i) (hW i) (hc i.le_succ))
    (fun i _ => mul_nonneg (sub_nonneg.mpr (hc i.le_succ)) (integral_nonneg fun _ => sq_nonneg _))
    (fun i _ => (hlaw i).1) (fun i _ => (hlaw i).2)
  let g (j : Fin n) : PredictableL2 F := (R j).predictableIndicator
  let j (i : ℕ) : PredictableL2 F :=
    PredictableL2.ofSpatialWeight (hcT i).1 (hc i.le_succ) (hw i) (hW i)
  let U := PredictableL2.finsetLinear Finset.univ a g
  have hU : U.val = fun z => ∑ i ∈ Finset.range N, (1 : ℝ) * (j i).val z := by
    ext z
    change (∑ i, a i * (g i).val z) = _
    simp only [one_mul, g]
    have hp (i : Fin n) : a i * (R i).region.indicator (fun _ => (1 : ℝ)) z.2 =
        (R i).region.indicator (fun _ => a i) z.2 := by
      by_cases h : z.2 ∈ (R i).region <;> simp [Set.indicator, h]
    calc
      _ = ∑ i, (R i).region.indicator (fun _ => a i) z.2 := by
        apply Finset.sum_congr rfl
        intro i _
        have hg : ((R i).predictableIndicator : PredictableL2 F).val z =
            (R i).region.indicator (fun _ => 1) z.2 :=
          Rectangle.predictableIndicator_val (R i) z.1 z.2
        rw [hg, hp]
      _ = _ := rectangle_sum_eq_timeSlices R a hc hstarts hstops z.2
  have hl := W.shiftedWalshValue_finsetLinear k Finset.univ a g U (ae_of_all _ fun _ => rfl)
  have hr := W.shiftedWalshValue_finsetLinear k (Finset.range N) (fun _ => 1) j U
    (Filter.EventuallyEq.of_eq hU)
  have hL : ∀ᵐ ω ∂P, ∀ i : Fin n,
      W.shiftedRectangleValue k hT (R i) ω = W.shiftedWalshValue k (g i) ω :=
    ae_all_iff.mpr (fun i => W.shiftedRectangleValue_ae_eq k hT (he i))
  have hR : ∀ᵐ ω ∂P, ∀ i : ℕ, W.shiftedWalshValue k (j i) ω = Δ i ω :=
    ae_all_iff.mpr (fun i =>
      W.shiftedWalshValue_spatialWeight_ae_eq k (hcT i).1 (hc i.le_succ) (hcT _).2 (hw i) (hW i))
  have hX : X =ᵐ[Q] fun ω => ∑ i ∈ Finset.range N, Δ i ω := by
    apply Filter.EventuallyEq.filter_mono _ hQP.ae_le
    filter_upwards [hl, hr, hL, hR] with ω h₁ h₂ h₃ h₄
    change (∑ i, a i * W.shiftedRectangleValue k hT (R i) ω) = _
    simp_rw [h₃, ← h₁, h₂, one_mul, h₄]
  exact ⟨by rw [rectangleCovariance_quadratic_eq_timeSlices R a hc (hcT 0).1 hstarts hstops]; exact hsum.1.congr hX,
    indep_comap_congr_ae hsum.2 hX⟩

/-- A finite vector of shifted future rectangles is independent
of the past, jointly over all its coordinates. -/
theorem WhiteNoise.shiftedRectangle_independentFuture (W : WhiteNoise F) (k : PredictableL2 F)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    {T : ℝ} (hT : 0 ≤ T) (hG : W.HasShiftedSpatialLaw k Q hT)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {n : ℕ} (R : Fin n → Rectangle)
    (hs : ∀ j, t ≤ (R j).start) (he : ∀ j, (R j).stop ≤ T) :
    Indep (F.filtration t) (MeasurableSpace.comap
      (fun ω i => W.shiftedRectangleValue k hT (R i) ω) inferInstance) Q := by
  apply Indep.symm
  apply indep_finVector_of_linear (F.filtration.le t)
  · exact measurable_pi_lambda _ fun j =>
      (W.shiftedRectangleValue_measurable k hT (R j)).mono (F.filtration.le _) le_rfl
  · exact fun a => (W.shiftedRectangle_linear_law_indep k hQP hT hG ht htT R hs he a).2

end SBM

import SBM.SelectionLatticeCoordinate

namespace SBM.SelectionLatticeCoordinate

open MeasureTheory Set Filter
open SBM.SelectionLatticeDuhamel SBM.SelectionLatticeMild
open SBM.SelectionLatticeWalshCells

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 850000 in
/-- Continuous coordinate versions on a finite horizon, with one full-measure
set for the nearest-neighbor equation at every lattice site and time. The
Walsh inputs use the original predictable mild field and the same white noise. -/
theorem exists_continuous_coordinates (W : WhiteNoise F) {h η T : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hT : 0 < T) (f : ℤ → ℝ) (b u : Field Ω)
    (hu : IsLatticeMild W h (regularizedCoeff η) f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb)
    (hM : ∀ ω r y, |b ω r y| ≤ Mb) :
    ∃ (Y Z : ℤ → ℝ → Ω → ℝ) (k : ℤ → PredictableL2 F),
      (∀ i z, (k i).val z =
        localRow h T i z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)) ∧
      (∀ i, Measurable (Function.uncurry (Y i))) ∧
      (∀ i t, t ∈ Icc 0 T → Measurable[F.filtration t] (Y i t)) ∧
      (∀ i t, 0 ≤ t → Measurable[F.filtration t] (Z i t)) ∧
      (∀ i ω, Continuous (fun t => Z i t ω)) ∧
      (∀ i t, Z i t =ᵐ[P] W.walshProcess (k i) t) ∧
      (∀ i t, t ∈ Icc 0 T → Y i t =ᵐ[P] fun ω => u ω t (site h i)) ∧
      (∀ᵐ ω ∂P, ∀ i,
        Y i 0 ω = f i ∧ ContinuousOn (fun t => Y i t ω) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T,
          IntegrableOn (fun r => neighborDrift h (fun j => Y j r ω) i +
            cellSource h b ω r i) (Ioc 0 t) ∧
          Y i t ω = f i + (∫ r in Ioc 0 t, neighborDrift h (fun j => Y j r ω) i +
            cellSource h b ω r i) + Z i t ω)) := by
  choose k hk hpath heq using fun i =>
    mild_coordinate_ae W hh hη hT f b u hu hb hf hMb hM i
  choose Z hZm hZ hZc using fun i => W.exists_continuous_walshProcess (k i)
  let Y (i : ℤ) (t : ℝ) (ω : Ω) :=
    f i + (∫ r in Ioc 0 t, coordinateRate h u b ω r i) + Z i (max t 0) ω
  have hu' : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) := hu.1
  have huj (j : ℤ) : Measurable (fun z : ℝ × Ω => u z.2 z.1 (site h j)) :=
    (hu'.mono F.predictable_le le_rfl).comp
      (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
  have hmRate (i : ℤ) : Measurable (fun z : ℝ × Ω => coordinateRate h u b z.2 z.1 i) := by
    unfold coordinateRate
    simp only [neighborDrift_real]
    exact (((huj (i + 1)).add (huj (i - 1))).sub ((huj i).const_mul 2)).div_const _
      |>.add (measurable_cellSource h b hb i)
  have hYm (i : ℤ) : Measurable (Function.uncurry (Y i)) := by
    have hE : Measurable (fun p : (ℝ × Ω) × ℝ =>
        (Ioc 0 p.1.1).indicator (fun r => coordinateRate h u b p.1.2 r i) p.2) := by
      have hS : MeasurableSet {p : (ℝ × Ω) × ℝ | p.2 ∈ Ioc 0 p.1.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      exact ((hmRate i).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hS
    have hI := hE.stronglyMeasurable.integral_prod_right' (ν := volume)
    have hZm' : Measurable (Function.uncurry (fun t => Z i (max t 0))) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω => (hZc i ω).comp (continuous_id.max continuous_const))
        (fun t => (hZm i (max t 0) (le_max_right t 0)).mono (F.filtration.le _) le_rfl)
    convert ((measurable_const (a := f i)).add hI.measurable).add hZm' using 1
    ext p
    simp only [Function.uncurry, Y, integral_indicator measurableSet_Ioc]
  have hmod (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Y i t =ᵐ[P] fun ω => u ω t (site h i) := by
    filter_upwards [heq i t ht, hZ i t] with ω hω hZω
    simpa only [Y, max_eq_left ht.1, hZω] using hω.symm
  have hAdapt (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Measurable[F.filtration t] (Y i t) :=
    F.measurable_of_ae_eq ht.1 (hu'.comp (F.measurable_predictable_eval t (site h i) ht.1))
      (hmod i t ht).symm
  refine ⟨Y, Z, k, hk, hYm, hAdapt, hZm, hZc, hZ, hmod, ?_⟩
  have hrep (i : ℤ) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T),
      Y i r ω = u ω r (site h i) := by
    have hs : MeasurableSet {z : ℝ × Ω | Y i z.1 z.2 = u z.2 z.1 (site h i)} :=
      measurableSet_eq_fun (hYm i) (huj i)
    exact (Measure.ae_ae_comm hs).mp ((ae_restrict_mem measurableSet_Ioc).mono
      fun r hr => hmod i r (Ioc_subset_Icc_self hr))
  have hInitial (i : ℤ) : ∀ᵐ ω ∂P, Y i 0 ω = f i := by
    filter_upwards [hmod i 0 ⟨le_rfl, hT.le⟩] with ω hω
    rw [hω, hu.2.2.1, cellIndex_site hh]
  filter_upwards [ae_all_iff.mpr hInitial, ae_all_iff.mpr hpath, ae_all_iff.mpr hrep]
    with ω h0 hw hw'
  intro i
  refine ⟨h0 i, ?_, ?_⟩
  · have hInt : IntervalIntegrable (fun r => coordinateRate h u b ω r i) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hw i)
    have hC : ContinuousOn (fun t => ∫ r in 0..t, coordinateRate h u b ω r i) (Icc 0 T) := by
      simpa only [uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval' hInt
          (left_mem_uIcc (a := (0 : ℝ)) (b := T))
    have hConst : ContinuousOn (fun _ : ℝ => f i) (Icc 0 T) := continuousOn_const
    apply ((hConst.add hC).add (hZc i ω).continuousOn).congr
    intro t ht
    simp only [Y, intervalIntegral.integral_of_le ht.1, max_eq_left ht.1]
  · intro t ht
    have hAE (j : ℤ) : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Y j r ω = u ω r (site h j) :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) (hw' j)
    have hrate : (fun r => coordinateRate h u b ω r i) =ᵐ[volume.restrict (Ioc 0 t)]
        fun r => neighborDrift h (fun j => Y j r ω) i + cellSource h b ω r i := by
      filter_upwards [hAE (i + 1), hAE (i - 1), hAE i] with r h₁ h₂ h₃
      simp only [coordinateRate, neighborDrift_real, h₁, h₂, h₃]
    refine ⟨((hw i).mono_set (Ioc_subset_Ioc_right ht.2)).congr hrate, ?_⟩
    simp only [Y, max_eq_left ht.1, integral_congr_ae hrate]

/-- Replacing the predictable mild coefficient by a continuous coordinate
version preserves its local cell integrand in the white-noise L² class. -/
theorem local_coefficient_ae_eq (W : WhiteNoise F) {h η T : ℝ} (hh : 0 < h)
    (f : ℤ → ℝ) (b u : Field Ω) (hu : IsLatticeMild W h (regularizedCoeff η) f b u)
    (i : ℤ) (Y : ℝ → Ω → ℝ) (hYm : Measurable (Function.uncurry Y))
    (hY : ∀ t ∈ Icc 0 T, Y t =ᵐ[P] fun ω => u ω t (site h i)) :
    (fun z : Ω × SpaceTime => localRow h T i z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2))
      =ᵐ[noiseProductMeasure P]
    fun z => localRow h T i z.2 * regularizedCoeff η (Y z.2.1 z.1) := by
  let L (z : Ω × SpaceTime) := localRow h T i z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)
  let R (z : Ω × SpaceTime) := localRow h T i z.2 * regularizedCoeff η (Y z.2.1 z.1)
  have hk := (measurable_localRow hh T i).comp (measurable_snd :
    Measurable (Prod.snd : Ω × SpaceTime → SpaceTime))
  have hc : Measurable (regularizedCoeff η) := by
    unfold regularizedCoeff
    fun_prop
  have hL : Measurable L := hk.mul (hc.comp (hu.1.mono F.predictable_le le_rfl))
  have hR : Measurable R := hk.mul (hc.comp (hYm.comp
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))
  have hs : MeasurableSet {z | L z = R z} := measurableSet_eq_fun hL hR
  change ∀ᵐ z ∂P.prod intensity, L z = R z
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  apply (Measure.ae_ae_comm hs).mpr
  exact Eventually.of_forall fun ⟨t, x⟩ => by
    by_cases ht : 0 < t ∧ t < T
    · by_cases hx : cellIndex h x = i
      · filter_upwards [hY t ⟨ht.1.le, ht.2.le⟩] with ω hω
        have hu_eq := hu.2.1 ω t x (site h i) (hx.trans (cellIndex_site hh i).symm)
        simp only [L, R, hu_eq, hω]
      · exact Eventually.of_forall fun ω => by simp [L, R, localRow_eq_indicator, ht, hx]
    · exact Eventually.of_forall fun ω => by simp [L, R, localRow_eq_indicator, ht]

end SBM.SelectionLatticeCoordinate

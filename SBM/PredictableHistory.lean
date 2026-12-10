import SBM.WalshEnergy
import SBM.Coefficient

open MeasureTheory Set Function

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {F : StochasticBasis Ω P}

/-- A predictable field restricted to the history through a deterministic
time is jointly measurable using only the filtration at that time. -/
theorem StochasticBasis.measurable_history (F : StochasticBasis Ω P) {t : ℝ} (ht : 0 ≤ t)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)) :
    Measurable[(F.filtration t).prod inferInstance] (fun z : Ω × SpaceTime =>
      if z.2.1 ≤ t then u z.1 z.2.1 z.2.2 else 0) := by
  classical
  let M := F.predictable
  let ℱ := F.filtration
  let mt := ℱ t
  letI : MeasurableSpace Ω := mt
  letI : MeasurableSpace (Ω × SpaceTime) := mt.prod inferInstance
  let S : Set (Ω × SpaceTime) := {z | z.2.1 ≤ t}
  have hS : MeasurableSet S := measurableSet_le (measurable_fst.comp measurable_snd) measurable_const
  have hsub : Measurable[inferInstance, M] (Subtype.val : S → Ω × SpaceTime) := by
    refine measurable_generateFrom ?_
    intro A hA
    rcases hA with ⟨r, B, hB, rfl⟩ | ⟨B, C, hB, hC, rfl⟩
    · by_cases hr : r.start ≤ t
      · exact measurable_subtype_coe ((ℱ.mono hr B hB).prod r.measurableSet_region)
      · have he : (Subtype.val : S → Ω × SpaceTime) ⁻¹' (B ×ˢ r.region) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact hr (hz.2.1.1.le.trans z.property)
        rw [he]
        exact MeasurableSet.empty
    · exact measurable_subtype_coe ((ℱ.mono ht B hB).prod ((measurableSet_singleton _).prod hC))
  let u₀ := Function.extend (Subtype.val : S → Ω × SpaceTime)
    (fun z : S => u z.val.1 z.val.2.1 z.val.2.2) (fun _ => 0)
  have h₀ : Measurable u₀ := (MeasurableEmbedding.subtype_coe hS).measurable_extend
    (hu.comp hsub) measurable_const
  have heq : u₀ = fun z : Ω × SpaceTime => if z.2.1 ≤ t then u z.1 z.2.1 z.2.2 else 0 := by
    funext z
    by_cases hz : z.2.1 ≤ t
    · exact (Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩).trans (if_pos hz).symm
    · rw [if_neg hz]
      change Function.extend (Subtype.val : S → Ω × SpaceTime)
        (fun z : S => u z.val.1 z.val.2.1 z.val.2.2) (fun _ => 0) z = _
      rw [Function.extend_apply' _ _ _]
      rintro ⟨q, rfl⟩
      exact hz q.property
  rw [← heq]
  exact h₀

/-- The time-integrated spatial test of the regularized coefficient is
measurable at its terminal time when evaluated on a predictable field. -/
theorem StochasticBasis.measurable_accumulatedRate_randomWeight (F : StochasticBasis Ω P)
    {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ t)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (η : ℝ) {w : Ω → ℝ → ℝ}
    (hw : Measurable[(F.filtration s).prod inferInstance] (uncurry w)) :
    Measurable[F.filtration t] (fun ω => ∫ r in s..t, ∫ y, w ω y * regularizedCoeff η (u ω r y)) := by
  have hHist := F.measurable_history ht u hu
  have hwt := hw.mono (sup_le_sup (MeasurableSpace.comap_mono (F.filtration.mono hst)) le_rfl) le_rfl
  letI : MeasurableSpace Ω := F.filtration t
  let D : Ω → ℝ → ℝ → ℝ := fun ω r y => if r ≤ t then u ω r y else 0
  have hD : Measurable (fun z : (Ω × ℝ) × ℝ => D z.1.1 z.1.2 z.2) :=
    hHist.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hσ : Measurable (regularizedCoeff η) := by unfold regularizedCoeff; fun_prop
  have hprod : Measurable (fun z : (Ω × ℝ) × ℝ => w z.1.1 z.2 * regularizedCoeff η (D z.1.1 z.1.2 z.2)) :=
    (hwt.comp (measurable_fst.fst.prodMk measurable_snd)).mul (hσ.comp hD)
  have hG : Measurable (fun z : Ω × ℝ => ∫ y, w z.1 y * regularizedCoeff η (D z.1 z.2 y)) :=
    (hprod.stronglyMeasurable.integral_prod_right').measurable
  have hprim : Measurable (fun ω => ∫ r in Ioc s t, ∫ y, w ω y * regularizedCoeff η (D ω r y)) :=
    (hG.stronglyMeasurable.integral_prod_right').measurable
  convert hprim using 1
  funext ω
  rw [intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [D, if_pos hr.2]


/-- A deterministic spatial weight is a special case of the
start-measurable accumulated rate. -/
theorem StochasticBasis.measurable_accumulatedRate (F : StochasticBasis Ω P)
    {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ t)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (η : ℝ) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable[F.filtration t] (fun ω => ∫ r in s..t, ∫ y, w y * regularizedCoeff η (u ω r y)) :=
  F.measurable_accumulatedRate_randomWeight ht hst u hu η (w := fun _ => w) (hw.comp measurable_snd)

end SBM

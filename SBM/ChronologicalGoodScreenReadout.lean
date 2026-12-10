import SBM.ChronologicalFrozenReadout
import SBM.CanonicalSelectedPrefixLaw
import SBM.SelectionInitialLocalization

open Filter Function MeasureTheory Set
open SBM.SelectionInitialScreens SBM.SelectionInitialLocalization
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {d : BoundedPredictableField F}
variable {proposal : ∀ j, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m j) RX}
variable {U : Signs n → RegularizedReplayState W η d}

variable (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)

noncomputable def frozenCenter (i : Fin n) (p : Signs n × Ω) : ℝ :=
  (proposal i (H.state p.1 i)).center p.2

theorem frozenCenter_measurable (i : Fin n) : Measurable (H.frozenCenter i) :=
  measurable_from_prod_countable_right fun e =>
    (proposal i (H.state e i)).center_measurable.mono (F.filtration.le _) le_rfl

theorem frozenCenter_eq_of_prefix (i : Fin n) {e e' : Signs n}
    (he : ∀ j : Fin n, j.val < i.val → e j = e' j) (ω : Ω) :
    H.frozenCenter i (e,ω) = H.frozenCenter i (e',ω) := by
  simp only [frozenCenter, H.agrees_before e e' i he]

/-- The good event on the original sign-first product, without a
choice of a version on a completed sigma-field. -/
def frozenGoodScreen (i : Fin n) (N : ℕ) (α γ low high : ℝ) : Set (Signs n × Ω) :=
  let a := sourceGridClock m (i.val+1)
  {p | p.2 ∈ (proposal i (H.state p.1 i)).selected ∧
    H.frozenMass i p a ∈ Icc (low*m) (high*m) ∧
    (∫ x, (H.frozenField i true p.1 p.2 a x - H.frozenField i false p.1 p.2 a x) *
      gapWeight (γ/2) (4*m) (H.frozenCenter i p) x) / m ≤ high ∧
    prefixScreen N (fun j => fieldDyadicScreen α (H.frozenCenter i p) j
      (H.frozenField i false p.1 p.2 a)) ≤ high}

theorem frozenGoodScreen_measurable (i : Fin n) (N : ℕ) (α γ low high : ℝ) :
    MeasurableSet (H.frozenGoodScreen i N α γ low high) := by
  let a := sourceGridClock m (i.val+1)
  have hA : MeasurableSet {p : Signs n × Ω | p.2 ∈ (proposal i (H.state p.1 i)).selected} := by
    have hh : ∀ e : Signs n, MeasurableSet ((proposal i (H.state e i)).selected) :=
      fun e => F.filtration.le _ _ (proposal i (H.state e i)).selected_measurable
    have he : {p : Signs n × Ω | p.2 ∈ (proposal i (H.state p.1 i)).selected} =
        ⋃ e : Signs n, {e} ×ˢ (proposal i (H.state e i)).selected := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun h => ⟨p.1,rfl,h⟩, fun ⟨e,he,h⟩ => he.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun e => (measurableSet_singleton e).prod (hh e)
  have hArg : Measurable (fun p : (Signs n × Ω) × ℝ => (p.1,(a,p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hU := (H.frozenField_measurable i true).comp hArg
  have hV := (H.frozenField_measurable i false).comp hArg
  have hMass := (H.frozenMass_measurable i).comp (measurable_id.prodMk (measurable_const (a := a)))
  have hX := H.frozenCenter_measurable i
  have hWeight : Measurable (fun p : (Signs n × Ω) × ℝ => gapWeight (γ/2) (4*m) (H.frozenCenter i p.1) p.2) :=
    (((((measurable_snd.sub (hX.comp measurable_fst)).pow_const 2).const_mul (γ/2)).div_const (4*m)).exp)
  have hLoc := (((hU.sub hV).mul hWeight).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable).div_const m
  have hPre := measurable_fieldDyadicPrefix N α hX
    (U := fun p x => H.frozenField i false p.1 p.2 a x) hV
  exact hA.inter ((hMass measurableSet_Icc).inter
    ((measurableSet_le hLoc measurable_const).inter (measurableSet_le hPre measurable_const)))

theorem frozenGoodScreen_eq_of_prefix (i : Fin n) (N : ℕ) (α γ low high : ℝ)
    {e e' : Signs n} (he : ∀ j : Fin n, j.val < i.val → e j = e' j) (ω : Ω) :
    (e,ω) ∈ H.frozenGoodScreen i N α γ low high ↔ (e',ω) ∈ H.frozenGoodScreen i N α γ low high := by
  simp only [frozenGoodScreen, mem_setOf_eq, H.agrees_before e e' i he,
    H.frozenCenter_eq_of_prefix i he ω, H.frozenMass_eq_of_prefix i he ω,
    H.frozenField_eq_of_prefix i true he, H.frozenField_eq_of_prefix i false he]

theorem frozenGoodScreen_ae_readout
    (i : Fin n) (N : ℕ) (α γ low high : ℝ)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (VPlus VMinus : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d') {a : ℝ}
    (ha : a = sourceGridClock m (i.val+1))
    (hP : ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      VPlus.field z a x = H.frozenField i true z.2 z.1 a x)
    (hM : ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      VMinus.field z a x = H.frozenField i false z.2 z.1 a x) :
    ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      let X := H.frozenCenter i (z.2,z.1)
      ((z.2,z.1) ∈ H.frozenGoodScreen i N α γ low high) ↔
      z.1 ∈ (proposal i (H.state z.2 i)).selected ∧
      (∫ x, VPlus.field z a x - VMinus.field z a x) ∈ Icc (low*m) (high*m) ∧
      (∫ x, (VPlus.field z a x - VMinus.field z a x) * gapWeight (γ/2) (4*m) X x) / m ≤ high ∧
      prefixScreen N (fun j => fieldDyadicScreen α X j (VMinus.field z a)) ≤ high := by
  subst a
  filter_upwards [H.frozenField_ae_spatial_readout i true VPlus hP,
    H.frozenField_ae_spatial_readout i false VMinus hM,
    H.frozenMass_ae_readout i VPlus VMinus hP hM] with z hp hm hMass
  unfold frozenGoodScreen
  simp only [mem_setOf_eq,hMass]
  have hLoc : (∫ x, (VPlus.field z (sourceGridClock m (i.val+1)) x - VMinus.field z (sourceGridClock m (i.val+1)) x) *
      gapWeight (γ/2) (4*m) (H.frozenCenter i (z.2,z.1)) x) =
      ∫ x, (H.frozenField i true z.2 z.1 (sourceGridClock m (i.val+1)) x - H.frozenField i false z.2 z.1 (sourceGridClock m (i.val+1)) x) *
        gapWeight (γ/2) (4*m) (H.frozenCenter i (z.2,z.1)) x := by
    apply integral_congr_ae
    filter_upwards [hp,hm] with x hxp hxm
    rw [hxp,hxm]
  have hPre : (fun j => fieldDyadicScreen α (H.frozenCenter i (z.2,z.1)) j (VMinus.field z (sourceGridClock m (i.val+1)))) =
      fun j => fieldDyadicScreen α (H.frozenCenter i (z.2,z.1)) j (H.frozenField i false z.2 z.1 (sourceGridClock m (i.val+1))) := by
    funext j
    unfold fieldDyadicScreen
    apply integral_congr_ae
    filter_upwards [hm] with x hx
    rw [hx]
  rw [hLoc,hPre]

end SBM.RegularizedFiniteReplayHistory

import SBM.ChronologicalGoodScreenReadout
import SBM.SelectedSurvivalTransport
import SBM.FrozenSelectedStopEstimates
import SBM.SelectionCenterDiscretization

open Filter Set MeasureTheory
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionInteriorCutoff

namespace SBM

/-- Choose finitely many response centers inside the actual proposal
interval, preserving the closeness of the initial center cell. -/
theorem exists_center_quantization {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ → ℝ, Measurable Y ∧ (Y '' Icc (-1 : ℝ) 1).Finite ∧
      (∀ x, |Y x| ≤ 1) ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |x-Y x| ≤ ε := by
  let X (x : ℝ) := max (-1) (min 1 x)
  have hXm : Measurable X := measurable_const.max (measurable_const.min measurable_id)
  have hX (x : ℝ) : |X x| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨Z,hZ,hFin,hDist⟩ := bounded_center_finite_approximation hXm hε hX
  refine ⟨X ∘ Z,hXm.comp hZ,(hFin.image X).subset ?_,fun x => hX (Z x),?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨Z x,⟨x,rfl⟩,rfl⟩
  · intro x hx
    have his : X x = x := by simp [X,min_eq_right hx.2,max_eq_right hx.1]
    have h1 : |min (1 : ℝ) x-min 1 (Z x)| ≤ |x-Z x| := by
      simpa using
        abs_min_sub_min_le_max (1 : ℝ) x 1 (Z x)
    have h2 : |X x-X (Z x)| ≤ |min (1 : ℝ) x-min 1 (Z x)| := by
      simpa [X] using
        abs_max_sub_max_le_max (-1 : ℝ) (min 1 x) (-1) (min 1 (Z x))
    rw [his] at h2
    exact h2.trans (h1.trans (by simpa only [his] using hDist x))

end SBM

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {d : BoundedPredictableField F}
variable {proposal : ∀ j, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m j) RX}
variable {U : Signs n → RegularizedReplayState W η d}

variable (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)

/-- The survival gate on the raw base and sign sample, prior to
reading the current or any later fair sign. -/
def frozenResponseGate (i : Fin n) (N : ℕ) (α γ low high c κ : ℝ)
    (p : Signs n × Ω) (t : ℝ) : Prop :=
  p ∈ H.frozenGoodScreen i N α γ low high ∧
    frozenSurvivalReadout (H.frozenMass i) (sourceGridClock m (i.val+1)) m c κ p t

theorem frozenResponseGate_measurable (i : Fin n) (N : ℕ) (α γ low high c κ : ℝ) :
    MeasurableSet {p : (Signs n × Ω) × ℝ | H.frozenResponseGate i N α γ low high c κ p.1 p.2} :=
  (measurable_fst (H.frozenGoodScreen_measurable i N α γ low high)).inter
    (measurableSet_frozenSurvivalReadout (H.frozenMass_measurable i) _ _ _ _)

theorem frozenResponseGate_of_prefix (i : Fin n) (N : ℕ) (α γ low high c κ : ℝ)
    {e e' : Signs n} (he : ∀ j : Fin n, j.val < i.val → e j = e' j) (ω : Ω) (t : ℝ) :
    H.frozenResponseGate i N α γ low high c κ (e,ω) t ↔
      H.frozenResponseGate i N α γ low high c κ (e',ω) t := by
  simp only [frozenResponseGate, H.frozenGoodScreen_eq_of_prefix i N α γ low high he ω,
    frozenSurvivalReadout, H.frozenMass_eq_of_prefix i he ω]

/-- The positive-response test is in the fixed observation box and is
read entirely from the common base and earlier signs. -/
noncomputable def frozenResponseTest (i : Fin n) (N : ℕ) (α γ low high c κ θ : ℝ)
    (Y : ℝ → ℝ) (p : Signs n × Ω) (t x : ℝ) : ℝ := by
  classical
  exact if H.frozenResponseGate i N α γ low high c κ p t then
    movingCutoff interiorCutoffProfile m θ (t-sourceGridClock m (i.val+1))
      (x-Y (H.frozenCenter i p)) else 0

theorem frozenResponseTest_measurable (i : Fin n) (N : ℕ) (α γ low high c κ θ : ℝ)
    {Y : ℝ → ℝ} (hY : Measurable Y) :
    Measurable (fun p : (Signs n × Ω) × SpaceTime => H.frozenResponseTest i N α γ low high c κ θ
      Y p.1 p.2.1 p.2.2) := by
  classical
  have hProj : Measurable (fun p : (Signs n × Ω) × SpaceTime => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hGate : MeasurableSet {p : (Signs n × Ω) × SpaceTime |
      H.frozenResponseGate i N α γ low high c κ p.1 p.2.1} :=
    hProj (H.frozenResponseGate_measurable i N α γ low high c κ)
  have hCut : Measurable (fun p : (Signs n × Ω) × SpaceTime =>
      movingCutoff interiorCutoffProfile m θ (p.2.1-sourceGridClock m (i.val+1))
        (p.2.2-Y (H.frozenCenter i p.1))) := by
    let test : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    exact test.continuous.measurable.comp
      ((measurable_snd.snd.sub (hY.comp ((H.frozenCenter_measurable i).comp measurable_fst))).div
        ((measurable_snd.fst.sub_const (sourceGridClock m (i.val+1))).const_add m |>.pow_const θ))
  exact Measurable.ite hGate hCut measurable_const

theorem frozenResponseTest_eq_of_prefix (i : Fin n) (N : ℕ) (α γ low high c κ θ : ℝ)
    (Y : ℝ → ℝ) {e e' : Signs n}
    (he : ∀ j : Fin n, j.val < i.val → e j = e' j) (ω : Ω) (t x : ℝ) :
    H.frozenResponseTest i N α γ low high c κ θ Y (e,ω) t x =
      H.frozenResponseTest i N α γ low high c κ θ Y (e',ω) t x := by
  classical
  unfold frozenResponseTest
  exact if_congr (H.frozenResponseGate_of_prefix i N α γ low high c κ he ω t)
    (by rw [H.frozenCenter_eq_of_prefix i he ω]) rfl

theorem frozenResponseTest_bounds (i : Fin n) (N : ℕ) (α γ low high c κ θ : ℝ)
    (Y : ℝ → ℝ) (p : Signs n × Ω) (t x : ℝ) :
    0 ≤ H.frozenResponseTest i N α γ low high c κ θ Y p t x ∧
      H.frozenResponseTest i N α γ low high c κ θ Y p t x ≤ 1 := by
  unfold frozenResponseTest
  split
  · exact moving_interior_cutoff_bounds _ _ _ _
  · exact ⟨le_rfl,zero_le_one⟩

theorem frozenResponseTest_zero_off_box (i : Fin n) (N : ℕ) (α γ low high c κ θ : ℝ)
    {Y : ℝ → ℝ} (hY : ∀ x, |Y x| ≤ 1) (hθ : 0 ≤ θ) (p : Signs n × Ω) (t x : ℝ)
    (ht : t ≥ sourceGridClock m (i.val+1)) (hTime : m+(t-sourceGridClock m (i.val+1)) ≤ 1)
    (hx : 3 < |x|) : H.frozenResponseTest i N α γ low high c κ θ Y p t x = 0 := by
  unfold frozenResponseTest
  split
  · let test : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    let h := m+(t-sourceGridClock m (i.val+1))
    let z := Y (H.frozenCenter i p)
    have hh : 0 < h := add_pos_of_pos_of_nonneg hm (sub_nonneg.mpr ht)
    have hR : h^θ ≤ 1 := (Real.rpow_le_rpow hh.le hTime hθ).trans_eq (Real.one_rpow θ)
    have hDist : 2 < |x-z| := by
      have htri := abs_add_le (x-z) z
      rw [sub_add_cancel] at htri
      linarith [hY (H.frozenCenter i p)]
    change test ((x-z)/h^θ) = 0
    apply test.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (Real.rpow_pos_of_pos hh _)]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hh _)).2 (by dsimp [test]; linarith)
  · rfl

end SBM.RegularizedFiniteReplayHistory

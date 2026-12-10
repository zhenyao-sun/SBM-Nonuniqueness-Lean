import SBM.SelectionPairExpectation
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped BigOperators

namespace SBM.SelectionSourceBudget

open SBM.SelectionPacking

/-- Space-time Lebesgue measure, with time as the first coordinate. -/
noncomputable def sourceVolume : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

/-- Time of the start of a proposal interval measured from the end of
the interval at the distinguished center. -/
def centeredStart (m : ℝ) (i j : ℕ) : ℝ := gridTime m j - (gridTime m i + m)

/-- The time interval and spatial support of an individual source in
centered coordinates. -/
noncomputable def sourceSlot (m : ℝ) (x : ℕ → ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  Icc (centeredStart m i j) (centeredStart m i j + m) ×ˢ
    Icc (x j - x i - 2 * Real.sqrt m) (x j - x i + 2 * Real.sqrt m)

/-- Integration over positive time through `t` and a spatial set. -/
def sourceWindow (t : ℝ) (J : Set ℝ) : Set (ℝ × ℝ) := Ioc 0 t ×ˢ J

/-- The scale of the centered local window in the later response proof. -/
noncomputable def responseRadius (m t θ : ℝ) : ℝ := (m + t) ^ θ

theorem measurableSet_sourceSlot (m : ℝ) (x : ℕ → ℝ) (i j : ℕ) :
    MeasurableSet (sourceSlot m x i j) :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem gridTime_gap {m : ℝ} (hm : 0 ≤ m) {j k : ℕ} (hjk : j < k) :
    gridTime m j + 4 * m ≤ gridTime m k := by
  have h : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
  have hl := mul_le_mul_of_nonneg_right h (show 0 ≤ 4 * m by positivity)
  unfold gridTime
  nlinarith only [hl]

/-- The intervals of length `m` are separated by the `4m` grid, even
with both endpoints included in their supports. -/
theorem sourceSlot_disjoint {m : ℝ} (hm : 0 < m) (x : ℕ → ℝ) (i : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (sourceSlot m x i j) (sourceSlot m x i k) := by
  refine Set.disjoint_left.mpr fun z hzj hzk => ?_
  have hj := (show z.1 ∈ Icc (centeredStart m i j) (centeredStart m i j + m) from hzj.1)
  have hk := (show z.1 ∈ Icc (centeredStart m i k) (centeredStart m i k + m) from hzk.1)
  rcases lt_or_gt_of_ne hjk with hjk' | hkj'
  · have hgap := gridTime_gap hm.le hjk'
    unfold centeredStart at hj hk
    linarith [hj.2, hk.1]
  · have hgap := gridTime_gap hm.le hkj'
    unfold centeredStart at hj hk
    linarith [hj.1, hk.2]

/-- An interval at or before the distinguished one cannot contribute at
positive centered times. -/
theorem sourceSlot_time_nonpos_of_earlier {m : ℝ} (hm : 0 ≤ m) (x : ℕ → ℝ) {i j : ℕ}
    (hj : j ≤ i) {z : ℝ × ℝ} (hz : z ∈ sourceSlot m x i j) : z.1 ≤ 0 := by
  have htime : gridTime m j ≤ gridTime m i := by
    unfold gridTime
    gcongr
  have hb : z.1 ≤ centeredStart m i j + m := hz.1.2
  unfold centeredStart at hb
  linarith

private theorem abs_sub_triangle (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  calc
    _ = |(a - b) + (b - c)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _

private theorem sqrt_abs_sub_triangle (a b c : ℝ) :
    Real.sqrt |a - c| ≤ Real.sqrt |a - b| + Real.sqrt |b - c| := by
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  exact (abs_sub_triangle a b c).trans (by
    nlinarith [Real.sq_sqrt (abs_nonneg (a - b)), Real.sq_sqrt (abs_nonneg (b - c)),
      mul_nonneg (Real.sqrt_nonneg |a - b|) (Real.sqrt_nonneg |b - c|)])

theorem gridDistance_symm (m : ℝ) (x : ℕ → ℝ) (i j : ℕ) :
    gridDistance m x i j = gridDistance m x j i := by
  unfold gridDistance
  rw [abs_sub_comm (gridTime m i), abs_sub_comm (x i)]

theorem gridDistance_triangle (m : ℝ) (x : ℕ → ℝ) (i j k : ℕ) :
    gridDistance m x i k ≤ gridDistance m x i j + gridDistance m x j k := by
  unfold gridDistance
  exact max_le
    ((sqrt_abs_sub_triangle _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_sub_triangle _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem gridDistance_pos {m : ℝ} (hm : 0 < m) (x : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j) :
    0 < gridDistance m x i j := by
  have h : 0 < 2 * Real.sqrt m := mul_pos (by norm_num) (Real.sqrt_pos.mpr hm)
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rw [gridDistance_symm m x i j]
    exact h.trans_le (gridDistance_lower_bound hm.le x hij')
  · exact h.trans_le (gridDistance_lower_bound hm.le x hji')

/-- A source that meets the centered local cylinder is based at a proposal
within the enlarged parabolic radius in the archived budget calculation. -/
theorem sourceSlot_near_center {m t θ L : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (htop : m + t ≤ 1)
    (hθ : θ ≤ 1 / 2) (hL : 1 ≤ L) (x : ℕ → ℝ) {i j : ℕ} (hij : i < j) {z : ℝ × ℝ}
    (hz : z ∈ sourceSlot m x i j)
    (hw : z ∈ sourceWindow t (Icc (-(L * responseRadius m t θ)) (L * responseRadius m t θ))) :
    gridDistance m x j i ≤ (L + 2) * responseRadius m t θ := by
  let r := responseRadius m t θ
  have hh : 0 < m + t := lt_of_lt_of_le hm (le_add_of_nonneg_right ht)
  have hr : 0 < r := Real.rpow_pos_of_pos hh _
  have hrad : Real.sqrt (m + t) ≤ r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hh htop hθ
  have hms : Real.sqrt m ≤ r :=
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right ht)).trans hrad
  have hlag₀ : 0 ≤ gridTime m j - gridTime m i := by
    linarith [gridTime_gap hm.le hij]
  have hstart : centeredStart m i j ≤ z.1 := hz.1.1
  have hztime : z.1 ≤ t := hw.1.2
  have hlag : gridTime m j - gridTime m i ≤ m + t := by
    unfold centeredStart at hstart
    linarith
  have h1 : |(x j - x i) - z.2| ≤ 2 * Real.sqrt m := by
    exact abs_le.mpr ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
  have h2 : |z.2| ≤ L * r := abs_le.mpr hw.2
  have hspatial : |x j - x i| ≤ (L + 2) * r := by
    have h : |x j - x i| = |(x j - x i) - z.2 + z.2| := by rw [sub_add_cancel]
    rw [h]
    linarith [abs_add_le (x j - x i - z.2) z.2]
  unfold gridDistance
  rw [abs_of_nonneg hlag₀]
  have hL' : 0 ≤ L + 1 := by linarith
  have hR : r ≤ (L + 2) * r := by nlinarith [mul_nonneg hL' hr.le]
  exact max_le (((Real.sqrt_le_sqrt hlag).trans hrad).trans hR) hspatial

/-- Extract the exact power of `m+t` in the local bound. -/
theorem responseRadius_power {m t θ β L : ℝ} (hh : 0 < m + t) (hL : 1 ≤ L) :
    (2 * ((L + 2) * responseRadius m t θ)) ^ β =
      (2 * (L + 2)) ^ β * (m + t) ^ (θ * β) := by
  have hA : 0 ≤ 2 * (L + 2) := by linarith
  have hR : 0 ≤ responseRadius m t θ := Real.rpow_nonneg hh.le _
  rw [← mul_assoc, Real.mul_rpow hA hR, responseRadius, ← Real.rpow_mul hh.le]


/-- Fubini for a source integrated over a time-space rectangle. -/
theorem integral_sourceRectangle (F : ℝ × ℝ → ℝ) (hF : Integrable F sourceVolume)
    (I J : Set ℝ) :
    (∫ z in I ×ˢ J, F z ∂sourceVolume) = ∫ v in I, ∫ y in J, F (v, y) := by
  unfold sourceVolume at *
  have h := hF.integrableOn (s := I ×ˢ J)
  rw [IntegrableOn, ← Measure.prod_restrict] at h
  rw [← Measure.prod_restrict, integral_prod _ h]

theorem integral_sourceWindow (F : ℝ × ℝ → ℝ) (hF : Integrable F sourceVolume)
    {t : ℝ} (ht : 0 ≤ t) (J : Set ℝ) :
    (∫ z in sourceWindow t J, F z ∂sourceVolume) = ∫ v in 0..t, ∫ y in J, F (v, y) := by
  rw [sourceWindow, integral_sourceRectangle F hF, intervalIntegral.integral_of_le ht]

/-- A finite selection history with its centered signed source on each
selected interval. The variation hypothesis is the interval bound from
the construction, expressed as an iterated time-space integral. -/
structure History (m β K : ℝ) (n i : ℕ) where
  centers : ℕ → ℝ
  selected : Finset ℕ
  selected_le : selected ⊆ Finset.range n
  center_selected : i ∈ selected
  costs : ∀ a ∈ selected,
    (∑ b ∈ selected.filter (· < a), m * gridDistance m centers a b ^ (-β)) ≤ K
  piece : ℕ → ℝ × ℝ → ℝ
  integrable_piece : ∀ j ∈ selected, Integrable (piece j) sourceVolume
  support_piece : ∀ j ∈ selected, ∀ z ∉ sourceSlot m centers i j, piece j z = 0
  variation : ∀ j ∈ selected,
    (∫ v in centeredStart m i j..centeredStart m i j + m, ∫ y, |piece j (v, y)|) ≤ m

namespace History

variable {m β K : ℝ} {n i : ℕ} (H : History m β K n i)

/-- The source of the continuation after the distinguished interval. -/
noncomputable def futureSource (z : ℝ × ℝ) : ℝ :=
  ∑ j ∈ H.selected.filter (i < ·), H.piece j z

theorem futureSource_integrable : Integrable H.futureSource sourceVolume :=
  integrable_finset_sum _ fun j hj => H.integrable_piece j (Finset.mem_filter.mp hj).1

/-- At positive centered times the full sum and the continuation have
identical sources. -/
theorem futureSource_eq_all {z : ℝ × ℝ} (hm : 0 ≤ m) (hz : 0 < z.1) :
    H.futureSource z = ∑ j ∈ H.selected, H.piece j z := by
  classical
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j hj hnot
  apply H.support_piece j hj
  intro hs
  have hj' : j ≤ i := Nat.le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
  exact hz.not_ge (sourceSlot_time_nonpos_of_earlier hm H.centers hj' hs)

/-- Including zero extension in the integrand preserves the total variation. -/
theorem integral_abs_piece_le (hm : 0 ≤ m) {j : ℕ} (hj : j ∈ H.selected) :
    (∫ z, |H.piece j z| ∂sourceVolume) ≤ m := by
  let I := Icc (centeredStart m i j) (centeredStart m i j + m)
  have heq : ((I ×ˢ (univ : Set ℝ)).indicator fun z => |H.piece j z|) =
      fun z => |H.piece j z| := by
    classical
    funext z
    by_cases hz : z ∈ I ×ˢ (univ : Set ℝ)
    · exact indicator_of_mem hz _
    · have hz' : z ∉ sourceSlot m H.centers i j := fun h => hz ⟨h.1, mem_univ _⟩
      rw [indicator_of_notMem hz _, H.support_piece j hj z hz', abs_zero]
  have hF : Integrable (fun z => |H.piece j z|) sourceVolume := (H.integrable_piece j hj).abs
  calc
    _ = ∫ z in I ×ˢ (univ : Set ℝ), |H.piece j z| ∂sourceVolume := by
      rw [← integral_indicator (measurableSet_Icc.prod MeasurableSet.univ), heq]
    _ = ∫ v in centeredStart m i j..centeredStart m i j + m, ∫ y, |H.piece j (v, y)| := by
      rw [integral_sourceRectangle _ hF, intervalIntegral.integral_of_le (le_add_of_nonneg_right hm),
        integral_Icc_eq_integral_Ioc]
      simp
    _ ≤ m := H.variation j hj

end History

/-- The positive part of a signed density. The choices `e = 1` and
`e = -1` give its positive and negative variations. -/
def signedPositive (e a : ℝ) : ℝ := max (e * a) 0

theorem signedPositive_nonneg (e a : ℝ) : 0 ≤ signedPositive e a := le_max_right _ _

@[simp]
theorem signedPositive_zero (e : ℝ) : signedPositive e 0 = 0 := by simp [signedPositive]

private theorem signedPositive_le_abs {e : ℝ} (he : |e| ≤ 1) (a : ℝ) :
    signedPositive e a ≤ |a| := by
  refine max_le ((le_abs_self (e * a)).trans ?_) (abs_nonneg a)
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_right he (abs_nonneg a)

theorem signedPositive_integrable {F : ℝ × ℝ → ℝ} (hf : Integrable F sourceVolume)
    {e : ℝ} (he : |e| ≤ 1) : Integrable (fun z => signedPositive e (F z)) sourceVolume := by
  refine hf.abs.mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((aemeasurable_const.mul hf.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (signedPositive_nonneg _ _)]
    exact signedPositive_le_abs he _

namespace History

variable {m β K : ℝ} {n i : ℕ} (H : History m β K n i)

/-- Strictly separated support intervals allow taking either positive
part after summing the sources, with pointwise equality. -/
theorem signedPositive_futureSource (hm : 0 < m) (e : ℝ) (z : ℝ × ℝ) :
    signedPositive e (H.futureSource z) =
      ∑ j ∈ H.selected.filter (i < ·), signedPositive e (H.piece j z) := by
  classical
  let s := H.selected.filter (i < ·)
  by_cases h : ∃ j ∈ s, H.piece j z ≠ 0
  · obtain ⟨j, hj, hj₀⟩ := h
    have hzj : z ∈ sourceSlot m H.centers i j := by
      by_contra hz
      exact hj₀ (H.support_piece j (Finset.mem_filter.mp hj).1 z hz)
    have hz0 (k : ℕ) (hk : k ∈ s) (hne : k ≠ j) : H.piece k z = 0 :=
      H.support_piece k (Finset.mem_filter.mp hk).1 z fun hzk =>
        Set.disjoint_left.mp (sourceSlot_disjoint hm H.centers i hne) hzk hzj
    unfold futureSource
    change signedPositive e (∑ j ∈ s, H.piece j z) = _
    rw [Finset.sum_eq_single j hz0 (fun h => (h hj).elim)]
    exact (Finset.sum_eq_single (s := s) (f := fun k => signedPositive e (H.piece k z)) j
      (fun k hk hne => by
        change signedPositive e (H.piece k z) = 0
        rw [hz0 k hk hne, signedPositive_zero]) (fun h => (h hj).elim)).symm
  · have hh : ∀ j ∈ s, H.piece j z = 0 := by
      intro j hj
      by_contra h'
      exact h ⟨j, hj, h'⟩
    change signedPositive e (∑ j ∈ s, H.piece j z) = ∑ j ∈ s, signedPositive e (H.piece j z)
    rw [Finset.sum_eq_zero hh, signedPositive_zero]
    exact (Finset.sum_eq_zero (fun j hj => by rw [hh j hj, signedPositive_zero])).symm

private theorem integral_signedPositive_futureSource (hm : 0 < m) {e : ℝ}
    (he : |e| ≤ 1) (A : Set (ℝ × ℝ)) :
    (∫ z in A, signedPositive e (H.futureSource z) ∂sourceVolume) =
      ∑ j ∈ H.selected.filter (i < ·), ∫ z in A, signedPositive e (H.piece j z) ∂sourceVolume := by
  simp_rw [H.signedPositive_futureSource hm]
  exact integral_finset_sum _ fun j hj =>
    (signedPositive_integrable (H.integrable_piece j (Finset.mem_filter.mp hj).1) he).integrableOn

private theorem restricted_piece_le (hm : 0 ≤ m) {e : ℝ} (he : |e| ≤ 1) {j : ℕ}
    (hj : j ∈ H.selected) (A : Set (ℝ × ℝ)) :
    (∫ z in A, signedPositive e (H.piece j z) ∂sourceVolume) ≤ m := by
  have hF := H.integrable_piece j hj
  calc
    _ ≤ ∫ z in A, |H.piece j z| ∂sourceVolume :=
      integral_mono (signedPositive_integrable hF he).integrableOn hF.abs.integrableOn
        (fun _ => signedPositive_le_abs he _)
    _ ≤ ∫ z, |H.piece j z| ∂sourceVolume :=
      setIntegral_le_integral hF.abs (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ m := H.integral_abs_piece_le hm hj

/-- Global mass bound for either part of the actual signed continuation
source, valid even after restricting the space-time integration. -/
theorem global_source_budget (hm : 0 < m) {e : ℝ} (he : |e| ≤ 1) (A : Set (ℝ × ℝ)) :
    (∫ z in A, signedPositive e (H.futureSource z) ∂sourceVolume) ≤ (n : ℝ) * m := by
  rw [H.integral_signedPositive_futureSource hm he]
  calc
    _ ≤ ∑ _j ∈ H.selected.filter (i < ·), m := Finset.sum_le_sum fun j hj =>
      H.restricted_piece_le hm.le he (Finset.mem_filter.mp hj).1 A
    _ = (((H.selected.filter (i < ·)).card : ℕ) : ℝ) * m := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hm.le
      exact_mod_cast ((Finset.card_le_card ((Finset.filter_subset _ _).trans H.selected_le)).trans_eq
        (Finset.card_range n))

/-- The local integral over the actual source in centered coordinates.
The only intervals contributing are the later centers inside the radius
to which the selection packing bound applies. -/
theorem local_source_budget (hm : 0 < m) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    {e t θ L : ℝ} (he : |e| ≤ 1) (ht : 0 ≤ t) (htop : m + t ≤ 1)
    (hθ : θ ≤ 1 / 2) (hL : 1 ≤ L) :
    (∫ z in sourceWindow t (Icc (-(L * responseRadius m t θ)) (L * responseRadius m t θ)),
      signedPositive e (H.futureSource z) ∂sourceVolume) ≤
        K * (2 * (L + 2)) ^ β * (m + t) ^ (θ * β) := by
  classical
  let A := sourceWindow t (Icc (-(L * responseRadius m t θ)) (L * responseRadius m t θ))
  let R := (L + 2) * responseRadius m t θ
  let near := H.selected.filter fun j => i < j ∧ gridDistance m H.centers j i ≤ R
  let mass (j : ℕ) := ∫ z in A, signedPositive e (H.piece j z) ∂sourceVolume
  have hh : 0 < m + t := by linarith
  have hR : 0 < R := mul_pos (by linarith) (Real.rpow_pos_of_pos hh _)
  have hsub : near ⊆ H.selected.filter (i < ·) := fun j hj =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩
  have hzero (j : ℕ) (hj : j ∈ H.selected.filter (i < ·)) (hnot : j ∉ near) : mass j = 0 := by
    obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
    have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Icc
    calc
      _ = ∫ _z in A, (0 : ℝ) ∂sourceVolume := by
        refine integral_congr_ae ((ae_restrict_mem hA).mono fun z hz => ?_)
        change signedPositive e (H.piece j z) = 0
        rw [H.support_piece j hjs z ?_, signedPositive_zero]
        intro hslot
        exact hnot (Finset.mem_filter.mpr ⟨hjs, hij,
          sourceSlot_near_center hm ht htop hθ hL H.centers hij hslot hz⟩)
      _ = 0 := integral_zero _ _
  change (∫ z in A, signedPositive e (H.futureSource z) ∂sourceVolume) ≤ _
  rw [H.integral_signedPositive_futureSource hm he]
  change (∑ j ∈ H.selected.filter (i < ·), mass j) ≤ _
  rw [← Finset.sum_subset hsub hzero]
  have hp := (source_budget H.selected (gridDistance m H.centers) mass hm.le hβ hK hR
    H.center_selected (gridDistance_symm m H.centers) (gridDistance_triangle m H.centers)
    (fun _ _ _ _ hab => gridDistance_pos hm H.centers hab) H.costs
    (fun j hj => H.restricted_piece_le hm.le he hj A)).2
  change (∑ j ∈ near, mass j) ≤ _ at hp
  exact hp.trans_eq (by
    dsimp [R]
    rw [responseRadius_power hh hL, mul_assoc])

end History


/-- The continuation sources have a gap of at least `3m` after
time zero in centered coordinates. -/
theorem History.futureSource_eq_zero_of_lt_first {m β K : ℝ} {n i : ℕ}
    (H : History m β K n i) (hm : 0 ≤ m) {z : ℝ × ℝ} (hz : z.1 < 3 * m) :
    H.futureSource z = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
  apply H.support_piece j hjs
  intro hs
  have hstart : centeredStart m i j ≤ z.1 := hs.1.1
  unfold centeredStart at hstart
  linarith [gridTime_gap hm hij]

/-- The nonnegative source of the comparison field in the later-response
argument. -/
noncomputable def comparisonSource {m β KX KY : ℝ} {n i : ℕ}
    (X : History m β KX n i) (Y : History m β KY n i) (z : ℝ × ℝ) : ℝ :=
  signedPositive (-1) (X.futureSource z) + signedPositive 1 (Y.futureSource z)

theorem comparisonSource_nonneg {m β KX KY : ℝ} {n i : ℕ}
    (X : History m β KX n i) (Y : History m β KY n i) (z : ℝ × ℝ) :
    0 ≤ comparisonSource X Y z :=
  add_nonneg (signedPositive_nonneg _ _) (signedPositive_nonneg _ _)

theorem comparisonSource_integrable {m β KX KY : ℝ} {n i : ℕ}
    (X : History m β KX n i) (Y : History m β KY n i) :
    Integrable (comparisonSource X Y) sourceVolume :=
  (signedPositive_integrable X.futureSource_integrable (by norm_num : |(-1 : ℝ)| ≤ 1)).add
    (signedPositive_integrable Y.futureSource_integrable (by norm_num : |(1 : ℝ)| ≤ 1))

/-- The exact global and local iterated integrals used for the
nonnegative comparison source. The quarter-grid normalization gives
one half as the combined global mass bound. -/
theorem comparisonSource_budgets {m β KX KY : ℝ} {n i : ℕ}
    (X : History m β KX n i) (Y : History m β KY n i)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hβ : 0 ≤ β) (hKX : 0 ≤ KX) (hKY : 0 ≤ KY)
    (hnorm : (n : ℝ) * m ≤ 1 / 4) {t θ L : ℝ}
    (ht : 0 ≤ t) (htop : t ≤ 1 - m) (hθ : θ ≤ 1 / 2) (hL : 1 ≤ L) :
    (∫ v in 0..1-m, ∫ y, comparisonSource X Y (v, y)) ≤ 1 / 2 ∧
    (∫ v in 0..t, ∫ y in Icc (-(L * responseRadius m t θ)) (L * responseRadius m t θ),
      comparisonSource X Y (v, y)) ≤
      (KX + KY) * (2 * (L + 2)) ^ β * (m + t) ^ (θ * β) := by
  have heX : |(-1 : ℝ)| ≤ 1 := by norm_num
  have heY : |(1 : ℝ)| ≤ 1 := by norm_num
  have hiX := signedPositive_integrable X.futureSource_integrable heX
  have hiY := signedPositive_integrable Y.futureSource_integrable heY
  have hsource := comparisonSource_integrable X Y
  have hsplit (A : Set (ℝ × ℝ)) :
      (∫ z in A, comparisonSource X Y z ∂sourceVolume) =
        (∫ z in A, signedPositive (-1) (X.futureSource z) ∂sourceVolume) +
          ∫ z in A, signedPositive 1 (Y.futureSource z) ∂sourceVolume :=
    integral_add hiX.integrableOn hiY.integrableOn
  constructor
  · have hwin := integral_sourceWindow _ hsource (sub_nonneg.mpr hm₁) univ
    simp only [setIntegral_univ] at hwin
    rw [← hwin, hsplit]
    linarith [X.global_source_budget hm heX (sourceWindow (1 - m) univ),
      Y.global_source_budget hm heY (sourceWindow (1 - m) univ)]
  · rw [← integral_sourceWindow _ hsource ht, hsplit]
    have htop' : m + t ≤ 1 := by linarith
    have hx := X.local_source_budget hm hβ hKX heX ht htop' hθ hL
    have hy := Y.local_source_budget hm hβ hKY heY ht htop' hθ hL
    simpa only [add_mul] using add_le_add hx hy

end SBM.SelectionSourceBudget

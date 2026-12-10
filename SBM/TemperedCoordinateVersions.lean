import SBM.UnitRectangleContinuousModification
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SBM.TemperedMarginalFiniteObservations

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace SBM

open private affineTimeSpace affineTimeSpace_increment_bound spatialTileWeight
  spatialTileWeight_ge_one summable_spatialTileWeight_inv_sq exp_weight_mul_linear_le
  from SBM.TemperedMarginalMomentTightness

/-- Rectangle moments for an observed field on its source probability space.
The bounds are uniform in the spatial location on each finite time horizon. -/
def TemperedCoordinateRectangleMoments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : TemperedSurfaceDomain → Ω → ℝ) (p : ℝ) : Prop :=
  ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    (∀ z : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N →
      ∫⁻ ω, ENNReal.ofReal (|X z ω| ^ p) ∂P ≤ ENNReal.ofReal K) ∧
    (∀ z w : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N → (w.1 : ℝ) ≤ N →
      ∫⁻ ω, ENNReal.ofReal (|X z ω - X w ω| ^ p) ∂P ≤
        ENNReal.ofReal (K * (|z.2 - w.2| ^ (1 / 2 : ℝ) +
          |(z.1 : ℝ) - (w.1 : ℝ)| ^ (1 / 4 : ℝ)) ^ p))

private noncomputable def coordinateTile (t x a b : ℝ) (z : ℝ × ℝ) :
    TemperedSurfaceDomain :=
  (⟨max 0 (t + a * z.1), mem_Ici.mpr (le_max_left _ _)⟩, x + b * z.2)

private theorem continuous_coordinateTile (t x a b : ℝ) :
    Continuous (coordinateTile t x a b) :=
  ((continuous_const.max (continuous_const.add (continuous_const.mul continuous_fst))).subtype_mk
    _).prodMk (continuous_const.add (continuous_const.mul continuous_snd))

private theorem coordinateTile_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : TemperedSurfaceDomain → Ω → ℝ} {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    {N : ℕ}
    (hpoint : ∀ z : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N →
      ∫⁻ ω, ENNReal.ofReal (|X z ω| ^ p) ∂P ≤ ENNReal.ofReal K)
    (hinc : ∀ z w : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N → (w.1 : ℝ) ≤ N →
      ∫⁻ ω, ENNReal.ofReal (|X z ω - X w ω| ^ p) ∂P ≤
        ENNReal.ofReal (K * (|z.2 - w.2| ^ (1 / 2 : ℝ) +
          |(z.1 : ℝ) - (w.1 : ℝ)| ^ (1 / 4 : ℝ)) ^ p))
    {t x a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : t + a ≤ N) :
    let C := K * (1 + (b ^ (1 / 2 : ℝ) + a ^ (1 / 4 : ℝ)) ^ p)
    0 ≤ C ∧
    (∫⁻ ω, ENNReal.ofReal (|X (coordinateTile t x a b (0, 0)) ω| ^ p) ∂P ≤ ENNReal.ofReal C) ∧
    ∀ z ∈ unitTimeSpaceRectangle, ∀ w ∈ unitTimeSpaceRectangle,
      ∫⁻ ω, ENNReal.ofReal (|X (coordinateTile t x a b z) ω -
        X (coordinateTile t x a b w) ω| ^ p) ∂P ≤ ENNReal.ofReal (C * dist z w ^ (p / 4)) := by
  dsimp only
  let L := b ^ (1 / 2 : ℝ) + a ^ (1 / 4 : ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLp := Real.rpow_nonneg hL p
  have htime (z : ℝ × ℝ) (hz : z ∈ unitTimeSpaceRectangle) :
      (coordinateTile t x a b z).1.val ≤ N := by
    exact max_le (Nat.cast_nonneg _) ((add_le_add_left (mul_le_of_le_one_right ha hz.1.2) t).trans hN)
  refine ⟨by positivity, ?_, ?_⟩
  · exact (hpoint _ (htime (0, 0) (by norm_num [unitTimeSpaceRectangle]))).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith))
  · intro z hz w hw
    refine (hinc _ _ (htime z hz) (htime w hw)).trans (ENNReal.ofReal_le_ofReal ?_)
    have he := affineTimeSpace_increment_bound (t := t) (x := x) ha hb hz hw
    simp only [coordinateTile, max_eq_right (add_nonneg ht (mul_nonneg ha hz.1.1)),
      max_eq_right (add_nonneg ht (mul_nonneg ha hw.1.1))]
    calc
      _ ≤ K * (L * dist z w ^ (1 / 4 : ℝ)) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he hp.le) hK
      _ = (K * L ^ p) * dist z w ^ (p / 4) := by
        rw [Real.mul_rpow hL (by positivity), ← Real.rpow_mul dist_nonneg,
          show (1 / 4 : ℝ) * p = p / 4 by ring, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK)
        (Real.rpow_nonneg dist_nonneg _)

private noncomputable def unitClamp (u : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 u), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_unitClamp : Continuous unitClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private noncomputable def boxInverse (n : ℕ) (z : TemperedSurfaceDomain) : unitTimeSpaceRectangle :=
  let r : ℝ := (n : ℝ) + 1
  ⟨((unitClamp ((z.1 : ℝ) / r)).val, (unitClamp ((z.2 + r) / (2 * r))).val),
    (unitClamp _).property, (unitClamp _).property⟩

private theorem continuous_boxInverse (n : ℕ) : Continuous (boxInverse n) := by
  unfold boxInverse
  dsimp only
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (continuous_unitClamp.comp
    ((continuous_subtype_val.comp continuous_fst).div_const _))).prodMk
    (continuous_subtype_val.comp (continuous_unitClamp.comp
      ((continuous_snd.add continuous_const).div_const _)))

private theorem boxInverse_right (n : ℕ) (z : TemperedSurfaceDomain)
    (hz : z ∈ temperedSurfaceBox n) :
    let r : ℝ := (n : ℝ) + 1
    coordinateTile 0 (-r) r (2 * r) (boxInverse n z) = z := by
  dsimp only
  let r : ℝ := (n : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : (z.1 : ℝ) / r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg z.1.property hr.le, (div_le_one hr).mpr (hz.1.trans (le_add_of_nonneg_right zero_le_one))⟩
  have hx := abs_le.mp hz.2
  have hs : (z.2 + r) / (2 * r) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by dsimp [r]; linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by dsimp [r]; linarith)⟩
  have ht' : r * ((z.1 : ℝ) / r) = (z.1 : ℝ) := by field_simp
  have hs' : 2 * r * ((z.2 + r) / (2 * r)) = z.2 + r := by field_simp
  apply Prod.ext
  · apply Subtype.ext
    change max 0 (0 + r * max 0 (min 1 ((z.1 : ℝ) / r))) = (z.1 : ℝ)
    rw [min_eq_right ht.2, max_eq_right ht.1, zero_add, ht',
      max_eq_right (mem_Ici.mp z.1.property)]
  · change -r + 2 * r * max 0 (min 1 ((z.2 + r) / (2 * r))) = z.2
    rw [min_eq_right hs.2, max_eq_right hs.1, hs']
    ring

private theorem exists_continuous_box_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : TemperedSurfaceDomain → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {p : ℝ} (hp : 8 < p)
    (hm : TemperedCoordinateRectangleMoments P X p) (n : ℕ) :
    ∃ Y : TemperedSurfaceDomain → Ω → ℝ,
      (∀ z, Measurable (Y z)) ∧ (∀ ω, Continuous (fun z ↦ Y z ω)) ∧
      ∀ z ∈ temperedSurfaceBox n, Y z =ᵐ[P] X z := by
  obtain ⟨K, hK, h0, hi⟩ := hm (n + 1)
  let r : ℝ := (n : ℝ) + 1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨hC, _, hinc⟩ := coordinateTile_moments (x := -r) (b := 2 * r)
    (show 0 < p by linarith) hK h0 hi (t := 0) (a := r) le_rfl hr (by positivity)
    (by simp [r])
  let γ := (p / 4 - 2) / (2 * p)
  have hp₀ : 0 < p := by linarith
  have hγ : 0 < γ := div_pos (by linarith) (mul_pos (by norm_num) hp₀)
  have hγq : 2 < p / 4 - γ * p := by
    have he : γ * p = (p / 4 - 2) / 2 := by dsimp [γ]; field_simp
    linarith
  obtain ⟨Y, hYm, hYc, hYe⟩ := exists_continuousModification_unitRectangle
    (fun z ↦ X (coordinateTile 0 (-r) r (2 * r) z)) (fun z _ ↦ hX _)
    hp₀ hγ hγq hC hinc
  refine ⟨fun z ↦ Y (boxInverse n z), fun z ↦ hYm _ (boxInverse n z).property, fun ω ↦
    (continuousOn_iff_continuous_restrict.mp (hYc ω)).comp (continuous_boxInverse n),
    fun z hz ↦ ?_⟩
  have he := hYe (boxInverse n z) (boxInverse n z).property
  change Y (boxInverse n z) =ᵐ[P] X (coordinateTile 0 (-r) r (2 * r) (boxInverse n z)) at he
  rw [boxInverse_right n z hz] at he
  exact he

private theorem eventually_mem_temperedSurfaceBox (z : TemperedSurfaceDomain) :
    ∃ n, temperedSurfaceBox n ∈ 𝓝 z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (z.1 : ℝ) |z.2|)
  refine ⟨n, ?_⟩
  have ht := ((continuous_subtype_val.comp continuous_fst :
    Continuous (fun q : TemperedSurfaceDomain ↦ (q.1 : ℝ))).continuousAt.tendsto
    (gt_mem_nhds ((le_max_left _ _).trans_lt hn)))
  have hx := ((continuous_abs.comp continuous_snd :
    Continuous (fun q : TemperedSurfaceDomain ↦ |q.2|)).continuousAt.tendsto
    (gt_mem_nhds ((le_max_right _ _).trans_lt hn)))
  filter_upwards [ht, hx] with q hq hq'
  exact ⟨hq.le, hq'.le⟩

/-- The local continuous versions on the expanding boxes can be chosen to
agree outside a single measurable null set. -/
theorem exists_continuous_temperedCoordinate_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : TemperedSurfaceDomain → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {p : ℝ} (hp : 8 < p)
    (hm : TemperedCoordinateRectangleMoments P X p) :
    ∃ Y : TemperedSurfaceDomain → Ω → ℝ,
      (∀ z, Measurable (Y z)) ∧ (∀ ω, Continuous (fun z ↦ Y z ω)) ∧
      ∀ z, Y z =ᵐ[P] X z := by
  classical
  choose Y hYm hYc hYe using exists_continuous_box_version hX hp hm
  have hmono : Monotone temperedSurfaceBox := fun n m h z hz ↦
    ⟨hz.1.trans (by exact_mod_cast h), hz.2.trans (by exact_mod_cast h)⟩
  have hd (n : ℕ) : ∃ d : ℕ → temperedSurfaceBox n, DenseRange d := by
    letI : Nonempty (temperedSurfaceBox n) :=
      ⟨⟨(⟨0, mem_Ici.mpr le_rfl⟩, 0), by simp [temperedSurfaceBox]⟩⟩
    exact exists_dense_seq _
  choose d hd using hd
  let E : Set Ω := ⋂ n : ℕ, ⋂ m : ℕ, ⋂ j : ℕ,
    {ω | n ≤ m → Y n (d n j) ω = Y m (d n j) ω}
  have hE : MeasurableSet E := by
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases h : n ≤ m
    · simpa only [h, true_implies] using measurableSet_eq_fun (hYm n (d n j)) (hYm m (d n j))
    · simp [h]
  have he (n m j : ℕ) : n ≤ m → ∀ᵐ ω ∂P, Y n (d n j) ω = Y m (d n j) ω := by
    intro h
    filter_upwards [hYe n _ (d n j).property, hYe m _ (hmono h (d n j).property)]
      with ω h₁ h₂ using h₁.trans h₂.symm
  have hEae : ∀ᵐ ω ∂P, ω ∈ E := by
    simp only [E, mem_iInter, mem_setOf_eq, ae_all_iff]
    exact he
  have hagree (ω : Ω) (hω : ω ∈ E) {n m : ℕ} (hnm : n ≤ m)
      (z : TemperedSurfaceDomain) (hz : z ∈ temperedSurfaceBox n) : Y n z ω = Y m z ω := by
    have heq : (fun q : temperedSurfaceBox n ↦ Y n q ω) = (fun q : temperedSurfaceBox n ↦ Y m q ω) :=
      (hd n).equalizer ((hYc n ω).comp continuous_subtype_val)
        ((hYc m ω).comp continuous_subtype_val) (by
          funext j
          exact (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hω n) m) j) hnm)
    exact congrFun heq ⟨z, hz⟩
  choose n hn using eventually_mem_temperedSurfaceBox
  let Z (z : TemperedSurfaceDomain) : Ω → ℝ := E.indicator (Y (n z) z)
  have heval (ω : Ω) (hω : ω ∈ E) (m : ℕ) (z : TemperedSurfaceDomain)
      (hz : z ∈ temperedSurfaceBox m) : Z z ω = Y m z ω := by
    change E.indicator (Y (n z) z) ω = _
    rw [indicator_of_mem hω]
    have hz' : z ∈ temperedSurfaceBox (n z) := mem_of_mem_nhds (hn z)
    rcases le_total (n z) m with h | h
    · exact hagree ω hω h z hz'
    · exact (hagree ω hω h z hz).symm
  refine ⟨Z, fun z ↦ (hYm _ _).indicator hE, fun ω ↦ ?_, fun z ↦ ?_⟩
  · by_cases hω : ω ∈ E
    · rw [continuous_iff_continuousAt]
      intro z
      exact ((hYc (n z) ω).continuousAt).congr
        (mem_of_superset (hn z) (fun q hq ↦ (heval ω hω (n z) q hq).symm))
    · simpa [Z, indicator_of_notMem hω] using
        (continuous_const : Continuous (fun _ : TemperedSurfaceDomain ↦ (0 : ℝ)))
  · have hz := mem_of_mem_nhds (hn z)
    filter_upwards [hEae, hYe (n z) z hz] with ω hω hw
    exact (heval ω hω (n z) z hz).trans hw

private def tileValueEvent {Ω : Type*} (Y : TemperedSurfaceDomain → Ω → ℝ) (N : ℕ) (B : ℝ) :
    Set Ω :=
  {ω | ∀ (i : Fin (N + 1)) (j : ℤ), ∀ z ∈ unitTimeSpaceRectangle,
    |Y (coordinateTile i j 1 1 z) ω| ≤ B * spatialTileWeight j}

private theorem measurableSet_tileValueEvent {Ω : Type*} [MeasurableSpace Ω]
    {Y : TemperedSurfaceDomain → Ω → ℝ} (hYm : ∀ z, Measurable (Y z))
    (hYc : ∀ ω, Continuous (fun z ↦ Y z ω)) (N : ℕ) (B : ℝ) :
    MeasurableSet (tileValueEvent Y N B) := by
  letI : Nonempty unitTimeSpaceRectangle := ⟨⟨(0, 0), by norm_num [unitTimeSpaceRectangle]⟩⟩
  let d := denseSeq unitTimeSpaceRectangle
  have hd : DenseRange d := denseRange_denseSeq _
  have he : tileValueEvent Y N B = ⋂ i : Fin (N + 1), ⋂ j : ℤ, ⋂ k : ℕ,
      {ω | |Y (coordinateTile i j 1 1 (d k)) ω| ≤ B * spatialTileWeight j} := by
    ext ω
    simp only [tileValueEvent, mem_setOf_eq, mem_iInter]
    refine ⟨fun h i j k ↦ h i j _ (d k).property, fun h i j z hz ↦ ?_⟩
    let g (w : unitTimeSpaceRectangle) := |Y (coordinateTile i j 1 1 w) ω|
    have hgc : Continuous g := continuous_abs.comp ((hYc ω).comp
      ((continuous_coordinateTile _ _ _ _).comp continuous_subtype_val))
    exact (isClosed_le hgc continuous_const).closure_subset_iff.mpr
      (range_subset_iff.mpr (h i j)) (hd ⟨z, hz⟩)
  rw [he]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
    measurableSet_le (continuous_abs.measurable.comp (hYm _)) measurable_const

private theorem measure_tileValueEvent_compl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : TemperedSurfaceDomain → Ω → ℝ} (hYm : ∀ z, Measurable (Y z))
    (hYc : ∀ ω, Continuous (fun z ↦ Y z ω)) {p γ : ℝ}
    (hp : 8 < p) (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p)
    (hm : TemperedCoordinateRectangleMoments P Y p) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : ℝ, 0 < A →
      P (tileValueEvent Y N ((1 + rectangleChainingConstant γ) * A))ᶜ ≤
        ENNReal.ofReal (D / A ^ p) := by
  obtain ⟨K, hK, h0, hi⟩ := hm (N + 1)
  obtain ⟨D, hD, hprob⟩ := measure_rectangle_oscillation_or_sup_gt hp hγ hγp
  let C := D * (K * (1 + (2 : ℝ) ^ p))
  let S := ∑' j : ℤ, 1 / spatialTileWeight j ^ 2
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(N + 1 : ℝ) * C * S, by positivity, fun A hA ↦ ?_⟩
  let fail (i : Fin (N + 1)) (j : ℤ) :=
    {ω | ¬ ∀ z ∈ unitTimeSpaceRectangle, |Y (coordinateTile i j 1 1 z) ω| ≤
      (1 + rectangleChainingConstant γ) * A * spatialTileWeight j}
  have he : (tileValueEvent Y N ((1 + rectangleChainingConstant γ) * A))ᶜ =
      ⋃ i : Fin (N + 1), ⋃ j : ℤ, fail i j := by
    ext ω
    simp [tileValueEvent, fail]
  rw [he]
  have hsingle (i : Fin (N + 1)) (j : ℤ) :
      P (fail i j) ≤ ENNReal.ofReal (C / A ^ p * (1 / spatialTileWeight j ^ 2)) := by
    have hw := spatialTileWeight_ge_one j
    have hw₀ : 0 < spatialTileWeight j := zero_lt_one.trans_le hw
    have hiN : (i.val : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    obtain ⟨hK', hbase, hinc⟩ := coordinateTile_moments (x := (j : ℝ)) (b := 1)
      (show 0 < p by linarith) hK h0 hi (t := (i.val : ℝ)) (a := 1)
      (Nat.cast_nonneg _) zero_le_one zero_le_one hiN
    have hb := hprob P (fun z ↦ Y (coordinateTile i j 1 1 z))
      (fun z _ ↦ hYm _) (fun ω ↦ ((hYc ω).comp (continuous_coordinateTile _ _ _ _)).continuousOn)
      _ hK' hbase hinc (A * spatialTileWeight j) (mul_pos hA hw₀)
    refine (measure_mono (t := _) ?_).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω hgood
      exact hω (fun z hz ↦ by simpa only [mul_assoc] using hgood.1 z hz)
    · simp only [Real.one_rpow, one_add_one_eq_two]
      rw [Real.mul_rpow hA.le hw₀.le, div_mul_eq_div_div, mul_one_div]
      change C / A ^ p / spatialTileWeight j ^ p ≤ _
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [← Real.rpow_two (spatialTileWeight j)]
      exact Real.rpow_le_rpow_of_exponent_le hw (by linarith)
  have hsum (i : Fin (N + 1)) :
      P (⋃ j : ℤ, fail i j) ≤ ENNReal.ofReal (C / A ^ p * S) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (hsingle i)).trans_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_spatialTileWeight_inv_sq.mul_left (C / A ^ p)),
      summable_spatialTileWeight_inv_sq.tsum_mul_left]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hsum).trans_eq ?_)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (N + 1 : ℝ) * C * S / A ^ p = (N + 1 : ℝ) * (C / A ^ p * S) by ring,
    ENNReal.ofReal_mul (p := (N + 1 : ℝ)) (q := C / A ^ p * S) (by positivity)]
  norm_cast

private theorem growth_of_tileValueEvent {Ω : Type*}
    {Y : TemperedSurfaceDomain → Ω → ℝ} {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {ω : Ω} (hω : ω ∈ tileValueEvent Y N B) (z : TemperedSurfaceDomain)
    (hzN : (z.1 : ℝ) ≤ N) : |Y z ω| ≤ B * (|z.2| + 2) := by
  let t : ℝ := z.1
  let x : ℝ := z.2
  have ht : 0 ≤ t := z.1.property
  let i : Fin (N + 1) := ⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hzN)⟩
  let j : ℤ := ⌊x⌋
  let w : ℝ × ℝ := (t - i, x - j)
  have hil : (i : ℝ) ≤ t := Nat.floor_le ht
  have hiu : t < (i : ℝ) + 1 := Nat.lt_floor_add_one t
  have hjl : (j : ℝ) ≤ x := Int.floor_le x
  have hju : x < (j : ℝ) + 1 := Int.lt_floor_add_one x
  have hw : w ∈ unitTimeSpaceRectangle :=
    ⟨⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩,
      ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩⟩
  have hw' : coordinateTile i j 1 1 w = z := by
    apply Prod.ext
    · apply Subtype.ext
      simp [coordinateTile, w, t]
    · simp [coordinateTile, w, x]
  have hy := hω i j w hw
  rw [hw'] at hy
  refine hy.trans (mul_le_mul_of_nonneg_left ?_ hB)
  have hj : |(j : ℝ) - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |(j : ℝ)| ≤ |(j : ℝ) - x| + |x| := by
    simpa using abs_sub_le (j : ℝ) x 0
  change 1 + |(j : ℝ)| ≤ |x| + 2
  linarith

/-- Coordinatewise measurable observations satisfying the archived rectangle
moments admit a measurable version in the full weighted tempered topology.
They agree almost surely at each fixed coordinate, hence simultaneously on
any specified countable family of coordinates. -/
theorem exists_measurable_temperedPath_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : TemperedSurfaceDomain → Ω → ℝ}
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    (hX : ∀ z, Measurable (X z)) {p : ℝ} (hp : 8 < p)
    (hm : TemperedCoordinateRectangleMoments P X p) :
    ∃ Z : Ω → TemperedPathSpace, Measurable Z ∧
      ∀ z, (fun ω ↦ (Z ω).eval z) =ᵐ[P] X z := by
  classical
  obtain ⟨Y, hYm, hYc, hYe⟩ := exists_continuous_temperedCoordinate_version hX hp hm
  have hMY : TemperedCoordinateRectangleMoments P Y p := by
    intro N
    obtain ⟨K, hK, h0, hi⟩ := hm N
    refine ⟨K, hK, fun z hz ↦ ?_, fun z w hz hw ↦ ?_⟩
    · convert h0 z hz using 1
      exact lintegral_congr_ae ((hYe z).mono (fun ω he ↦ by dsimp only; rw [he]))
    · convert hi z w hz hw using 1
      apply lintegral_congr_ae
      filter_upwards [hYe z, hYe w] with ω e₁ e₂
      rw [e₁, e₂]
  let γ := (1 / 4 - 2 / p) / 2
  have hpos : 0 < 1 / 4 - 2 / p := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < p)).mpr (by linarith))
  have hγ : 0 < γ := half_pos hpos
  have hγp : γ < 1 / 4 - 2 / p := half_lt_self hpos
  let B (n : ℕ) : ℝ := (1 + rectangleChainingConstant γ) * (n + 1)
  have hB (n : ℕ) : 0 ≤ B n := by
    dsimp [B]
    have := rectangleChainingConstant_nonneg hγ
    positivity
  let G (N : ℕ) : Set Ω := ⋃ n : ℕ, tileValueEvent Y N (B n)
  let E : Set Ω := ⋂ N : ℕ, G N
  have hE : MeasurableSet E := MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion
    fun n ↦ measurableSet_tileValueEvent hYm hYc N (B n)
  have hG (N : ℕ) : ∀ᵐ ω ∂P, ω ∈ G N := by
    obtain ⟨D, _, hbound⟩ := measure_tileValueEvent_compl hYm hYc hp hγ hγp hMY N
    apply ae_iff.mpr
    apply le_antisymm _ bot_le
    have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (D / (n + 1 : ℝ) ^ p)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : 0 < p)).comp hn))
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    intro n
    exact (measure_mono (compl_subset_compl.mpr (subset_iUnion _ n))).trans
      (hbound (n + 1) (by positivity))
  have hEae : ∀ᵐ ω ∂P, ω ∈ E := by simpa only [E, mem_iInter, ae_all_iff] using hG
  let f (ω : Ω) : TemperedSurface :=
    ⟨fun z ↦ E.indicator (Y z) ω, by
      by_cases hω : ω ∈ E
      · simpa [indicator_of_mem hω] using hYc ω
      · simpa [indicator_of_notMem hω] using
          (continuous_const : Continuous (fun _ : TemperedSurfaceDomain ↦ (0 : ℝ)))⟩
  have hg (ω : Ω) : TemperedSurfaceUniformGrowth ({f ω} : Set TemperedSurface) := by
    intro N k
    let μ := 1 / (k + 1 : ℝ)
    have hμ : 0 < μ := by dsimp [μ]; positivity
    by_cases hω : ω ∈ E
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hω N)
      refine ⟨B n * (1 / μ + 2), by have := hB n; positivity, fun v hv z hz ↦ ?_⟩
      obtain rfl : v = f ω := mem_singleton_iff.mp hv
      have hb := growth_of_tileValueEvent (hB n) hn z hz
      calc
        _ = Real.exp (-μ * |z.2|) * |Y z ω| := by simp [f, μ, indicator_of_mem hω]
        _ ≤ Real.exp (-μ * |z.2|) * (B n * (|z.2| + 2)) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
        _ ≤ _ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (exp_weight_mul_linear_le hμ (abs_nonneg _)) (hB n)
    · refine ⟨0, le_rfl, fun v hv z _ ↦ ?_⟩
      obtain rfl : v = f ω := mem_singleton_iff.mp hv
      simp [f, indicator_of_notMem hω]
  let Z (ω : Ω) := (hg ω).toPathSpace ⟨f ω, mem_singleton _⟩
  have hZ (ω : Ω) (z : TemperedSurfaceDomain) : (Z ω).eval z = E.indicator (Y z) ω :=
    (hg ω).eval_toPathSpace _ z
  refine ⟨Z, ?_, fun z ↦ ?_⟩
  · apply measurableEmbedding_temperedCountableObservations.measurable_comp_iff.mp
    apply measurable_pi_lambda
    intro n
    simpa only [Function.comp_apply, temperedCountableObservations, hZ] using
      (hYm (temperedObservationPoint n)).indicator hE
  · filter_upwards [hEae, hYe z] with ω hω he
    simpa only [hZ, indicator_of_mem hω] using he

end SBM

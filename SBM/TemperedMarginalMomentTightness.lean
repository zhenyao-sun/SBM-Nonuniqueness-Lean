import SBM.UnitRectangleMomentChaining
import SBM.TemperedTestFunctionals
import SBM.TemperedJointLawTightness
import Mathlib.Analysis.PSeries

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace SBM

/-- The archived pointwise and anisotropic increment moment estimates,
uniform in the law and in the spatial translation on each finite horizon. -/
def ArchivedMarginalRectangleMoments {ι : Type*} [MeasurableSpace TemperedPathSpace]
    (P : ι → Measure TemperedPathSpace) (p : ℝ) : Prop :=
  ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) N, ∀ x,
      ∫⁻ u, ENNReal.ofReal (|u.testedValue t x| ^ p) ∂P i ≤ ENNReal.ofReal K) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) N, ∀ s ∈ Icc (0 : ℝ) N, ∀ x y,
      ∫⁻ u, ENNReal.ofReal (|u.testedValue t x - u.testedValue s y| ^ p) ∂P i ≤
        ENNReal.ofReal (K * (|x - y| ^ (1 / 2 : ℝ) + |t - s| ^ (1 / 4 : ℝ)) ^ p))

private def affineTimeSpace (t x a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (t + a * z.1, x + b * z.2)

private noncomputable def affineRectangleObservation (t x a b : ℝ) (z : ℝ × ℝ)
    (u : TemperedPathSpace) : ℝ :=
  u.testedValue (affineTimeSpace t x a b z).1 (affineTimeSpace t x a b z).2

private theorem affineTimeSpace_time_mem {N : ℕ} {t x a b : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hN : t + a ≤ (N : ℝ)) {z : ℝ × ℝ}
    (hz : z ∈ unitTimeSpaceRectangle) : (affineTimeSpace t x a b z).1 ∈ Icc 0 (N : ℝ) := by
  exact ⟨add_nonneg ht (mul_nonneg ha hz.1.1),
    (add_le_add_left (mul_le_of_le_one_right ha hz.1.2) t).trans hN⟩

private theorem continuous_affineRectangleObservation_path (t x a b : ℝ) (z : ℝ × ℝ) :
    Continuous (affineRectangleObservation t x a b z) := by
  have harg : Continuous (fun u : TemperedPathSpace ↦ (u, affineTimeSpace t x a b z)) :=
    continuous_id.prodMk continuous_const
  have hc := TemperedPathSpace.continuous_testedValue.comp harg
  exact hc

private theorem continuous_affineRectangleObservation_point (t x a b : ℝ) (u : TemperedPathSpace) :
    Continuous (fun z ↦ affineRectangleObservation t x a b z u) := by
  have harg : Continuous (fun z : ℝ × ℝ ↦ (u, affineTimeSpace t x a b z)) :=
    continuous_const.prodMk
      ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
        (continuous_const.add (continuous_const.mul continuous_snd)))
  have hc := TemperedPathSpace.continuous_testedValue.comp harg
  exact hc

private theorem affineTimeSpace_increment_bound {t x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z w : ℝ × ℝ} (hz : z ∈ unitTimeSpaceRectangle) (hw : w ∈ unitTimeSpaceRectangle) :
    |(affineTimeSpace t x a b z).2 - (affineTimeSpace t x a b w).2| ^ (1 / 2 : ℝ) +
      |(affineTimeSpace t x a b z).1 - (affineTimeSpace t x a b w).1| ^ (1 / 4 : ℝ) ≤
      (b ^ (1 / 2 : ℝ) + a ^ (1 / 4 : ℝ)) * dist z w ^ (1 / 4 : ℝ) := by
  have hdist : dist z w ≤ 1 := by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_le.mpr ⟨by linarith [hz.1.1, hw.1.2], by linarith [hz.1.2, hw.1.1]⟩,
      abs_le.mpr ⟨by linarith [hz.2.1, hw.2.2], by linarith [hz.2.2, hw.2.1]⟩⟩
  have hD₁ : |z.1 - w.1| ≤ dist z w := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hD₂ : |z.2 - w.2| ≤ dist z w := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have hx : |z.2 - w.2| ^ (1 / 2 : ℝ) ≤ dist z w ^ (1 / 4 : ℝ) :=
    (Real.rpow_le_rpow (abs_nonneg _) hD₂ (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hdist (by norm_num) (by norm_num))
  have ht : |z.1 - w.1| ^ (1 / 4 : ℝ) ≤ dist z w ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) hD₁ (by norm_num)
  change |x + b * z.2 - (x + b * w.2)| ^ (1 / 2 : ℝ) +
    |t + a * z.1 - (t + a * w.1)| ^ (1 / 4 : ℝ) ≤ _
  rw [show x + b * z.2 - (x + b * w.2) = b * (z.2 - w.2) by ring,
    show t + a * z.1 - (t + a * w.1) = a * (z.1 - w.1) by ring,
    abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
    Real.mul_rpow hb (abs_nonneg _), Real.mul_rpow ha (abs_nonneg _), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hb _))
    (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg ha _))

private def rectangleEnvelopeEvent (X : (ℝ × ℝ) → TemperedPathSpace → ℝ)
    (γ A : ℝ) : Set TemperedPathSpace :=
  {u | (∀ z ∈ unitTimeSpaceRectangle, |X z u| ≤ (1 + rectangleChainingConstant γ) * A) ∧
    ∀ z ∈ unitTimeSpaceRectangle, ∀ w ∈ unitTimeSpaceRectangle,
      |X z u - X w u| ≤ rectangleChainingConstant γ * A * dist z w ^ γ}

private theorem uniform_affineRectangleEnvelope {ι : Type*} [MeasurableSpace TemperedPathSpace]
    [OpensMeasurableSpace TemperedPathSpace] {P : ι → Measure TemperedPathSpace} {p γ : ℝ}
    (hp : 8 < p) (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p)
    (hm : ArchivedMarginalRectangleMoments P p) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : ι) (t x a b A : ℝ), 0 ≤ t → 0 ≤ a → 0 ≤ b → t + a ≤ (N : ℝ) → 0 < A →
      P i (rectangleEnvelopeEvent (affineRectangleObservation t x a b) γ A)ᶜ ≤
        ENNReal.ofReal (D * (1 + (b ^ (1 / 2 : ℝ) + a ^ (1 / 4 : ℝ)) ^ p) / A ^ p) := by
  obtain ⟨K, hK, hpoint, hinc⟩ := hm N
  obtain ⟨D, hD, hrect⟩ := measure_rectangle_oscillation_or_sup_gt hp hγ hγp
  refine ⟨D * K, by positivity, fun i t x a b A ht ha hb hN hA ↦ ?_⟩
  let L := b ^ (1 / 2 : ℝ) + a ^ (1 / 4 : ℝ)
  have hL : 0 ≤ L := add_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg ha _)
  have hLp : 0 ≤ L ^ p := Real.rpow_nonneg hL _
  let C := K * (1 + L ^ p)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hpow : K ≤ C := by
    dsimp [C]
    linarith [mul_nonneg hK hLp]
  have horigin : (0, 0) ∈ unitTimeSpaceRectangle := by norm_num [unitTimeSpaceRectangle]
  have hbase := hpoint i _ (affineTimeSpace_time_mem (x := x) (b := b) ht ha hN horigin)
    (affineTimeSpace t x a b (0, 0)).2
  have hedges : ∀ z ∈ unitTimeSpaceRectangle, ∀ w ∈ unitTimeSpaceRectangle,
      ∫⁻ u, ENNReal.ofReal (|affineRectangleObservation t x a b z u -
        affineRectangleObservation t x a b w u| ^ p) ∂P i ≤ ENNReal.ofReal (C * dist z w ^ (p / 4)) := by
    intro z hz w hw
    have hzT := affineTimeSpace_time_mem (x := x) (b := b) ht ha hN hz
    have hwT := affineTimeSpace_time_mem (x := x) (b := b) ht ha hN hw
    have h := hinc i _ hzT _ hwT (affineTimeSpace t x a b z).2 (affineTimeSpace t x a b w).2
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hle := affineTimeSpace_increment_bound (t := t) (x := x) ha hb hz hw
    change _ ≤ L * dist z w ^ (1 / 4 : ℝ) at hle
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by linarith)) hK).trans ?_
    rw [Real.mul_rpow hL (Real.rpow_nonneg dist_nonneg _), ← Real.rpow_mul dist_nonneg,
      show (1 / 4 : ℝ) * p = p / 4 by ring, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
    dsimp [C]
    linarith
  have h := hrect (P i) (affineRectangleObservation t x a b)
    (fun z _ ↦ (continuous_affineRectangleObservation_path t x a b z).measurable)
    (fun u ↦ (continuous_affineRectangleObservation_point t x a b u).continuousOn) C hc
    (hbase.trans (ENNReal.ofReal_le_ofReal hpow)) hedges A hA
  exact h.trans_eq (by dsimp [C, L]; congr 1; ring)

private def spatialTileWeight (j : ℤ) : ℝ := 1 + |(j : ℝ)|

private theorem spatialTileWeight_ge_one (j : ℤ) : 1 ≤ spatialTileWeight j := by
  unfold spatialTileWeight
  linarith [abs_nonneg (j : ℝ)]

private theorem summable_spatialTileWeight_inv_sq :
    Summable (fun j : ℤ ↦ 1 / spatialTileWeight j ^ 2) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa [spatialTileWeight, add_comm] using h
  · simpa [spatialTileWeight, add_comm] using h

private def tilesEnvelope (N : ℕ) (γ A : ℝ) : Set TemperedPathSpace :=
  {u | ∀ i : Fin (N + 1), ∀ j : ℤ,
    u ∈ rectangleEnvelopeEvent (affineRectangleObservation i j 1 1) γ (A * spatialTileWeight j)}

private def centeredEnvelope (N : ℕ) (γ A : ℝ) : Set TemperedPathSpace :=
  rectangleEnvelopeEvent
    (affineRectangleObservation 0 (-(N + 1 : ℝ)) (N + 1) (2 * (N + 1 : ℝ))) γ A

private def horizonEnvelope (N : ℕ) (γ A : ℝ) : Set TemperedPathSpace :=
  tilesEnvelope N γ A ∩ centeredEnvelope N γ A

private theorem uniform_horizonEnvelope_bound {ι : Type*} [MeasurableSpace TemperedPathSpace]
    [OpensMeasurableSpace TemperedPathSpace] {P : ι → Measure TemperedPathSpace} {p γ : ℝ}
    (hp : 8 < p) (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p)
    (hm : ArchivedMarginalRectangleMoments P p) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i A, 0 < A →
      P i (horizonEnvelope N γ A)ᶜ ≤ ENNReal.ofReal (D / A ^ p) := by
  obtain ⟨D, hD, hbound⟩ := uniform_affineRectangleEnvelope hp hγ hγp hm (N + 1)
  let S := ∑' j : ℤ, 1 / spatialTileWeight j ^ 2
  let T := D * (1 + (2 : ℝ) ^ p)
  let r : ℝ := (N : ℝ) + 1
  let L := (2 * r) ^ (1 / 2 : ℝ) + r ^ (1 / 4 : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hL : 0 ≤ L := add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr _)
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hD' : 0 ≤ (N + 1 : ℝ) * T * S + D * (1 + L ^ p) := by positivity
  refine ⟨_, hD', fun i A hA ↦ ?_⟩
  have hcen := hbound i 0 (-r) r (2 * r) A le_rfl hr (by positivity)
    (by dsimp [r]; push_cast; linarith) hA
  have hsingle (k : Fin (N + 1)) (j : ℤ) :
      P i (rectangleEnvelopeEvent (affineRectangleObservation k j 1 1)
        γ (A * spatialTileWeight j))ᶜ ≤
        ENNReal.ofReal (T / A ^ p * (1 / spatialTileWeight j ^ 2)) := by
    have hw := spatialTileWeight_ge_one j
    have hw₀ : 0 < spatialTileWeight j := zero_lt_one.trans_le hw
    have hk : (k.val : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hh := hbound i k j 1 1 (A * spatialTileWeight j) (by positivity) zero_le_one zero_le_one
      hk (mul_pos hA hw₀)
    simp only [Real.one_rpow, one_add_one_eq_two] at hh
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow hA.le hw₀.le, div_mul_eq_div_div, mul_one_div]
    change T / A ^ p / spatialTileWeight j ^ p ≤ _
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [← Real.rpow_two (spatialTileWeight j)]
    exact Real.rpow_le_rpow_of_exponent_le hw (by linarith)
  have htiles : P i (tilesEnvelope N γ A)ᶜ ≤
      ENNReal.ofReal ((N + 1 : ℝ) * (T / A ^ p * S)) := by
    have he : (tilesEnvelope N γ A)ᶜ = ⋃ k : Fin (N + 1), ⋃ j : ℤ,
        (rectangleEnvelopeEvent (affineRectangleObservation k j 1 1)
          γ (A * spatialTileWeight j))ᶜ := by
      ext
      simp [tilesEnvelope]
    rw [he]
    refine (measure_iUnion_le _).trans ?_
    have hsum (k : Fin (N + 1)) :
        P i (⋃ j : ℤ, (rectangleEnvelopeEvent (affineRectangleObservation k j 1 1)
            γ (A * spatialTileWeight j))ᶜ) ≤ ENNReal.ofReal (T / A ^ p * S) := by
      refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (hsingle k)).trans_eq ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_spatialTileWeight_inv_sq.mul_left (T / A ^ p)),
        summable_spatialTileWeight_inv_sq.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum hsum).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (p := (N + 1 : ℝ)) (q := T / A ^ p * S) (by positivity)]
    norm_cast
  rw [horizonEnvelope, compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add htiles hcen).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem tilesEnvelope_growth {N : ℕ} {γ A : ℝ} {u : TemperedPathSpace}
    (hA : 0 ≤ A) (hγ : 0 < γ) (hu : u ∈ tilesEnvelope N γ A)
    {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ)) (x : ℝ) :
    |u.testedValue t x| ≤ (1 + rectangleChainingConstant γ) * A * (|x| + 2) := by
  let i : Fin (N + 1) := ⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le ht.2)⟩
  let j : ℤ := ⌊x⌋
  let z : ℝ × ℝ := (t - i, x - j)
  have hil : (i : ℝ) ≤ t := Nat.floor_le ht.1
  have hiu : t < (i : ℝ) + 1 := Nat.lt_floor_add_one t
  have hjl : (j : ℝ) ≤ x := Int.floor_le x
  have hju : x < (j : ℝ) + 1 := Int.lt_floor_add_one x
  have hz : z ∈ unitTimeSpaceRectangle :=
    ⟨⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩,
      ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩⟩
  have hz' : affineTimeSpace i j 1 1 z = (t, x) := by
    ext <;> simp [affineTimeSpace, z]
  have huv := (hu i j).1 z hz
  change |affineRectangleObservation i j 1 1 z u| ≤ _ at huv
  rw [affineRectangleObservation, hz'] at huv
  have hw : spatialTileWeight j ≤ |x| + 2 := by
    have hj : |(j : ℝ) - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |(j : ℝ)| ≤ |(j : ℝ) - x| + |x| := by
      simpa using abs_sub_le (j : ℝ) x 0
    have ht' := htri.trans (add_le_add_right hj _)
    unfold spatialTileWeight
    linarith
  have hDγ := rectangleChainingConstant_nonneg hγ
  exact huv.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hw (by positivity))

private theorem centeredEnvelope_holder {N : ℕ} {γ A : ℝ} {u : TemperedPathSpace}
    (hA : 0 ≤ A) (hγ : 0 < γ) (hu : u ∈ centeredEnvelope N γ A)
    {p q : TemperedSurfaceDomain} (hp : p ∈ temperedSurfaceBox N) (hq : q ∈ temperedSurfaceBox N) :
    |u.toSurface p - u.toSurface q| ≤ rectangleChainingConstant γ * A * dist p q ^ γ := by
  let r : ℝ := N + 1
  have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hr' : (0 : ℝ) < r := by linarith
  let z (w : TemperedSurfaceDomain) : ℝ × ℝ := (((w.1 : ℝ) / r), (w.2 + r) / (2 * r))
  have hz (w : TemperedSurfaceDomain) (hw : w ∈ temperedSurfaceBox N) :
      z w ∈ unitTimeSpaceRectangle := by
    have h := abs_le.mp hw.2
    change (((w.1 : ℝ) / r), (w.2 + r) / (2 * r)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    refine ⟨⟨div_nonneg w.1.property hr'.le, (div_le_one hr').mpr (hw.1.trans ?_)⟩,
      ⟨div_nonneg (by dsimp [r]; linarith [h.1]) (by positivity),
        (div_le_one (by positivity)).mpr ?_⟩⟩
    · dsimp [r]; linarith
    · dsimp [r]; linarith [h.2]
  have hw (w : TemperedSurfaceDomain) : affineTimeSpace 0 (-r) r (2 * r) (z w) = ((w.1 : ℝ), w.2) := by
    apply Prod.ext
    · change 0 + r * ((w.1 : ℝ) / r) = (w.1 : ℝ)
      field_simp
      exact zero_add _
    · change -r + (2 * r) * ((w.2 + r) / (2 * r)) = w.2
      field_simp
      ring
  have hv (w : TemperedSurfaceDomain) : affineRectangleObservation 0 (-r) r (2 * r) (z w) u =
      u.toSurface w := by
    rw [affineRectangleObservation, hw]
    exact u.toSurface.asPath_of_nonneg w.1.property w.2
  have hdist : dist (z p) (z q) ≤ dist p q := by
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, Real.dist_eq]
    refine ⟨?_, ?_⟩
    · change |(p.1 : ℝ) / r - (q.1 : ℝ) / r| ≤ _
      rw [← sub_div, abs_div, abs_of_nonneg hr'.le]
      exact (div_le_self (abs_nonneg _) hr).trans (le_max_left _ _)
    · change |(p.2 + r) / (2 * r) - (q.2 + r) / (2 * r)| ≤ _
      rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (le_max_right _ _)
  have hlocal := hu.2 (z p) (hz p hp) (z q) (hz q hq)
  change |affineRectangleObservation 0 (-r) r (2 * r) (z p) u -
     affineRectangleObservation 0 (-r) r (2 * r) (z q) u| ≤ _ at hlocal
  rw [hv p, hv q] at hlocal
  have hDγ := rectangleChainingConstant_nonneg hγ
  exact hlocal.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hγ.le)
    (mul_nonneg hDγ hA))

private theorem exp_weight_mul_linear_le {μ : ℝ} (hμ : 0 < μ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-μ * x) * (x + 2) ≤ 1 / μ + 2 := by
  have hmul : Real.exp (-μ * x) * (μ * x) ≤ 1 := calc
    _ ≤ Real.exp (-μ * x) * Real.exp (μ * x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (μ * x)]) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp
  have hxw : Real.exp (-μ * x) * x ≤ 1 / μ := by
    apply (le_div_iff₀ hμ).mpr
    linarith [hmul]
  have hweight : Real.exp (-μ * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hx)
  rw [mul_add]
  linarith

/-- For each target probability, simultaneous Hölder bounds and all
positive exponential weighted bounds hold on one common family of paths. -/
theorem exists_highProbability_temperedCompactness_conditions {ι : Type*}
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {P : ι → Measure TemperedPathSpace} {p γ : ℝ}
    (hp : 8 < p) (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p)
    (hm : ArchivedMarginalRectangleMoments P p) {ε : ℝ≥0∞} (hε : 0 < ε) (hεfin : ε ≠ ∞) :
    ∃ (A : Set TemperedSurface) (hA : TemperedSurfaceUniformGrowth A),
      (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ A,
        ∀ z ∈ temperedSurfaceBox n, ∀ w ∈ temperedSurfaceBox n,
          |f z - f w| ≤ C * dist z w ^ γ) ∧
      ∀ i, P i (range hA.toPathSpace)ᶜ ≤ ε := by
  classical
  obtain ⟨δ, hδ, total, htotal, htotalε⟩ :=
    posSumOfEncodable (ENNReal.toReal_pos hε.ne' hεfin) ℕ
  choose D hD hprob using fun N ↦ uniform_horizonEnvelope_bound hp hγ hγp hm N
  have hchoose (N : ℕ) : ∃ B > 0, D N / B ^ p ≤ δ N := by
    have hlim := (tendsto_const_nhds (x := D N)).div_atTop
      (tendsto_rpow_atTop (show 0 < p by linarith))
    obtain ⟨B, hB, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually
      (gt_mem_nhds (hδ N)))).exists
    exact ⟨B, hB, hb.le⟩
  choose B hB hBprob using hchoose
  let good := ⋂ N : ℕ, horizonEnvelope N γ (B N)
  let A : Set TemperedSurface := TemperedPathSpace.toSurface '' good
  have hDγ := rectangleChainingConstant_nonneg hγ
  have hA : TemperedSurfaceUniformGrowth A := by
    intro N k
    let μ : ℝ := 1 / (k + 1 : ℝ)
    have hμ : 0 < μ := by dsimp [μ]; positivity
    let C := (1 + rectangleChainingConstant γ) * B N
    have hC : 0 ≤ C := mul_nonneg (add_nonneg zero_le_one hDγ) (hB N).le
    refine ⟨C * (1 / μ + 2), by positivity, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨t, x⟩ ht
    have h := tilesEnvelope_growth (hB N).le hγ
      ((mem_iInter.mp hu N).1) ⟨t.property, ht⟩ x
    have he : u.testedValue t x = u.toSurface (t, x) :=
      u.toSurface.asPath_of_nonneg t.property x
    change Real.exp (-μ * |x|) * |u.toSurface (t, x)| ≤ _
    rw [← he]
    exact (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans (by
      change Real.exp (-μ * |x|) * (C * (|x| + 2)) ≤ _
      rw [show Real.exp (-μ * |x|) * (C * (|x| + 2)) =
        C * (Real.exp (-μ * |x|) * (|x| + 2)) by ring]
      exact mul_le_mul_of_nonneg_left (exp_weight_mul_linear_le hμ (abs_nonneg x)) hC)
  refine ⟨A, hA, ?_, ?_⟩
  · intro N
    refine ⟨rectangleChainingConstant γ * B N, mul_nonneg hDγ (hB N).le, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ p hp q hq
    exact centeredEnvelope_holder (hB N).le hγ ((mem_iInter.mp hu N).2) hp hq
  · intro i
    have hsub : good ⊆ range hA.toPathSpace := by
      intro u hu
      refine ⟨⟨u.toSurface, mem_image_of_mem _ hu⟩, TemperedPathSpace.eval_injective ?_⟩
      funext p
      simp only [TemperedSurfaceUniformGrowth.eval_toPathSpace, TemperedPathSpace.toSurface,
        ContinuousMap.coe_mk]
    apply (measure_mono (compl_subset_compl.mpr hsub)).trans
    have he : goodᶜ = ⋃ N, (horizonEnvelope N γ (B N))ᶜ := by ext u; simp [good]
    rw [he]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun N ↦
      (hprob N i (B N) (hB N)).trans (ENNReal.ofReal_le_ofReal (hBprob N))).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ (hδ N).le) htotal.summable, htotal.tsum_eq,
      ← ENNReal.ofReal_toReal hεfin]
    exact ENNReal.ofReal_le_ofReal htotalε

/-- The archived marginal moment estimates imply tightness in the full
weighted tempered-path topology, at every positive exponential weight. -/
theorem isTightMeasureSet_of_archivedMarginalRectangleMoments {ι : Type*}
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {P : ι → Measure TemperedPathSpace} {p γ : ℝ}
    (hp : 8 < p) (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p)
    (hm : ArchivedMarginalRectangleMoments P p) : IsTightMeasureSet (range P) := by
  apply isTightMeasureSet_temperedPath_of_highProbability
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδfin : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨A, hA, hholder, hprob⟩ := exists_highProbability_temperedCompactness_conditions
    hp hγ hγp hm hδ hδfin
  refine ⟨A, hA, ?_, ?_⟩
  · intro n
    obtain ⟨C, _, hC⟩ := hholder n
    exact equicontinuousOn_temperedSurfaceBox_of_holder hγ hC
  · rintro _ ⟨i, rfl⟩
    exact (hprob i).trans (min_le_left _ _)

/-- Add a fixed deterministic path on every weighted restriction. -/
def TemperedPathSpace.translate (v u : TemperedPathSpace) : TemperedPathSpace :=
  ⟨fun n ↦ v.val n + u.val n, by
    intro m n hmn z
    simp only [ZeroAtInftyContinuousMap.add_apply, v.property m n hmn z,
      u.property m n hmn z, mul_add]⟩

theorem TemperedPathSpace.continuous_translate (v : TemperedPathSpace) :
    Continuous v.translate := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n ↦ continuous_const.add ((continuous_apply n).comp continuous_subtype_val)

theorem TemperedPathSpace.eval_translate (v u : TemperedPathSpace) (z : TemperedSurfaceDomain) :
    (v.translate u).eval z = v.eval z + u.eval z := by
  let n : ℕ := ⌈(z.1 : ℝ)⌉₊
  let q : TemperedSlab n := (⟨z.1, z.1.property, Nat.le_ceil _⟩, z.2)
  have h : (v.translate u).val n q = v.val n q + u.val n q :=
    ZeroAtInftyContinuousMap.add_apply _ _ _
  rw [← (v.translate u).weighted_eval_eq_coordinate, ← v.weighted_eval_eq_coordinate,
    ← u.weighted_eval_eq_coordinate, ← mul_add] at h
  exact mul_left_cancel₀ (Real.exp_ne_zero _) h

/-- Tightness persists when the same deterministic heat evolution is added to
every stochastic-convolution law. -/
theorem isTightMeasureSet_translate_of_archivedMarginalRectangleMoments {ι : Type*}
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {P : ι → Measure TemperedPathSpace} {p γ : ℝ}
    (hp : 8 < p) (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p)
    (hm : ArchivedMarginalRectangleMoments P p) (v : TemperedPathSpace) :
    IsTightMeasureSet (range fun i ↦ (P i).map v.translate) := by
  apply ((isTightMeasureSet_of_archivedMarginalRectangleMoments hp hγ hγp hm).map
    v.continuous_translate).subset
  rintro _ ⟨i, rfl⟩
  exact ⟨P i, mem_range_self i, rfl⟩

end SBM

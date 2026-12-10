import SBM.ContinuousFieldExhaustion
import SBM.UnitRectangleContinuousModification

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

namespace SBM

private def halfPlane : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ univ

private def heatBoxRadius (n : ℕ) : ℝ := n + 1

private theorem heatBoxRadius_pos (n : ℕ) : 0 < heatBoxRadius n := by unfold heatBoxRadius; positivity

private def heatBox (n : ℕ) : Set (ℝ × ℝ) :=
  Icc 0 (heatBoxRadius n) ×ˢ Icc (-heatBoxRadius n) (heatBoxRadius n)

private def toHeatBox (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (heatBoxRadius n * z.1, 2 * heatBoxRadius n * z.2 - heatBoxRadius n)

private noncomputable def fromHeatBox (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / heatBoxRadius n, (z.2 + heatBoxRadius n) / (2 * heatBoxRadius n))

private theorem toHeatBox_mem (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ unitTimeSpaceRectangle) :
    toHeatBox n z ∈ heatBox n := by
  have h := (heatBoxRadius_pos n).le
  refine ⟨⟨mul_nonneg h hz.1.1, mul_le_of_le_one_right h hz.1.2⟩, ?_, ?_⟩
  · change -heatBoxRadius n ≤ 2 * heatBoxRadius n * z.2 - heatBoxRadius n
    nlinarith [mul_nonneg h hz.2.1]
  · change 2 * heatBoxRadius n * z.2 - heatBoxRadius n ≤ heatBoxRadius n
    nlinarith [mul_le_of_le_one_right h hz.2.2]

private theorem fromHeatBox_mem (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ heatBox n) :
    fromHeatBox n z ∈ unitTimeSpaceRectangle := by
  have h := heatBoxRadius_pos n
  have h2 : 0 < 2 * heatBoxRadius n := by positivity
  exact ⟨⟨div_nonneg hz.1.1 h.le, (div_le_one h).2 hz.1.2⟩,
    ⟨div_nonneg (by linarith [hz.2.1]) h2.le, (div_le_one h2).2 (by linarith [hz.2.2])⟩⟩

private theorem toHeatBox_fromHeatBox (n : ℕ) (z : ℝ × ℝ) : toHeatBox n (fromHeatBox n z) = z := by
  have h := (heatBoxRadius_pos n).ne'
  apply Prod.ext
  · change heatBoxRadius n * (z.1 / heatBoxRadius n) = z.1
    field_simp
  · change 2 * heatBoxRadius n * ((z.2 + heatBoxRadius n) / (2 * heatBoxRadius n)) - heatBoxRadius n = z.2
    field_simp
    ring

private theorem continuous_fromHeatBox (n : ℕ) : Continuous (fromHeatBox n) := by
  unfold fromHeatBox
  fun_prop

private theorem heatBox_horizon (z : ℝ × ℝ) (_hz : z ∈ halfPlane) : ∃ n, heatBox n ∈ 𝓝[halfPlane] z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max z.1 |z.2|)
  have hR : max z.1 |z.2| < heatBoxRadius n := hn.trans (lt_add_one _)
  have hOpen : IsOpen ((Iio (heatBoxRadius n)) ×ˢ Ioo (-heatBoxRadius n) (heatBoxRadius n)) :=
    isOpen_Iio.prod isOpen_Ioo
  have hmem : z ∈ (Iio (heatBoxRadius n)) ×ˢ Ioo (-heatBoxRadius n) (heatBoxRadius n) := by
    exact ⟨(le_max_left _ _).trans_lt hR, abs_lt.mp ((le_max_right _ _).trans_lt hR)⟩
  refine ⟨n, mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds hmem))
    self_mem_nhdsWithin) ?_⟩
  intro w hw
  exact ⟨⟨hw.2.1, hw.1.1.le⟩, hw.1.2.1.le, hw.1.2.2.le⟩

/-- The archived anisotropic twelfth-moment bound gives a continuous
modification on the full nonnegative time-space half-plane. -/
theorem exists_continuousModification_heatField {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : (ℝ × ℝ) → Ω → ℝ)
    (hX : ∀ z : ℝ × ℝ, 0 ≤ z.1 → Measurable (X z))
    (hMom : ∀ T > 0, ∃ K ≥ (0 : ℝ), ∀ z w : ℝ × ℝ, z.1 ∈ Icc 0 T → w.1 ∈ Icc 0 T →
      ∫⁻ ω, ENNReal.ofReal (|X z ω - X w ω| ^ (12 : ℕ)) ∂P ≤
        ENNReal.ofReal (K * (|z.2 - w.2| ^ (1 / 2 : ℝ) + |z.1 - w.1| ^ (1 / 4 : ℝ)) ^ (12 : ℕ))) :
    ∃ Y : (ℝ × ℝ) → Ω → ℝ,
      (∀ z : ℝ × ℝ, 0 ≤ z.1 → Measurable (Y z)) ∧
      (∀ ω, ContinuousOn (fun z => Y z ω) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      ∀ z : ℝ × ℝ, 0 ≤ z.1 → Y z =ᵐ[P] X z := by
  have hLocal (n : ℕ) : ∃ Y : (ℝ × ℝ) → Ω → ℝ,
      (∀ z ∈ heatBox n, Measurable (Y z)) ∧
      (∀ ω, ContinuousOn (fun z => Y z ω) (heatBox n)) ∧
      ∀ z ∈ heatBox n, Y z =ᵐ[P] X z := by
    let A := heatBoxRadius n
    have hA : 0 < A := heatBoxRadius_pos n
    obtain ⟨K, hK, hN⟩ := hMom A hA
    let C := (2 * A) ^ (1 / 2 : ℝ) + A ^ (1 / 4 : ℝ)
    have hC : 0 ≤ C := by unfold C; positivity
    have hBound (z w : ℝ × ℝ) (hz : z ∈ unitTimeSpaceRectangle) (hw : w ∈ unitTimeSpaceRectangle) :
        |(toHeatBox n z).2 - (toHeatBox n w).2| ^ (1 / 2 : ℝ) +
          |(toHeatBox n z).1 - (toHeatBox n w).1| ^ (1 / 4 : ℝ) ≤ C * dist z w ^ (1 / 4 : ℝ) := by
      have hd₁ : |z.1 - w.1| ≤ dist z w := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      have hd₂ : |z.2 - w.2| ≤ dist z w := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
      have hd : dist z w ≤ 1 := by
        rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨abs_le.mpr ⟨by linarith [hz.1.1, hw.1.2], by linarith [hz.1.2, hw.1.1]⟩,
          abs_le.mpr ⟨by linarith [hz.2.1, hw.2.2], by linarith [hz.2.2, hw.2.1]⟩⟩
      have hdx : |(toHeatBox n z).2 - (toHeatBox n w).2| = (2 * A) * |z.2 - w.2| := by
        change |(2 * A * z.2 - A) - (2 * A * w.2 - A)| = _
        rw [show (2 * A * z.2 - A) - (2 * A * w.2 - A) = 2 * A * (z.2 - w.2) by ring,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * A)]
      have hdt : |(toHeatBox n z).1 - (toHeatBox n w).1| = A * |z.1 - w.1| := by
        change |A * z.1 - A * w.1| = _
        rw [← mul_sub, abs_mul, abs_of_nonneg hA.le]
      rw [hdx, hdt, Real.mul_rpow (by positivity) (abs_nonneg _), Real.mul_rpow hA.le (abs_nonneg _),
        show C * dist z w ^ (1 / 4 : ℝ) = (2 * A) ^ (1 / 2 : ℝ) * dist z w ^ (1 / 4 : ℝ) +
          A ^ (1 / 4 : ℝ) * dist z w ^ (1 / 4 : ℝ) by unfold C; ring]
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg _) hd₂ (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd (by norm_num) (by norm_num))) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd₁ (by norm_num)) (by positivity))
    have hUnit (z w : ℝ × ℝ) (hz : z ∈ unitTimeSpaceRectangle) (hw : w ∈ unitTimeSpaceRectangle) :
        ∫⁻ ω, ENNReal.ofReal (|X (toHeatBox n z) ω - X (toHeatBox n w) ω| ^ (12 : ℝ)) ∂P ≤
          ENNReal.ofReal ((K * C ^ 12) * dist z w ^ (3 : ℝ)) := by
      simp only [Real.rpow_ofNat]
      refine (hN _ _ (toHeatBox_mem n hz).1 (toHeatBox_mem n hw).1).trans (ENNReal.ofReal_le_ofReal ?_)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hBound z w hz hw) 12) hK).trans_eq ?_
      have hp : (dist z w ^ (1 / 4 : ℝ)) ^ (12 : ℕ) = dist z w ^ (3 : ℝ) := by
        rw [← Real.rpow_ofNat, ← Real.rpow_mul dist_nonneg]
        norm_num
      rw [mul_pow, ← mul_assoc, hp]
      simp only [Real.rpow_ofNat]
    obtain ⟨Y, hYm, hYc, hYe⟩ := exists_continuousModification_unitRectangle (P := P)
      (X ∘ toHeatBox n) (fun z hz => hX _ (toHeatBox_mem n hz).1.1)
      (p := 12) (q := 3) (γ := 1 / 24) (by norm_num) (by norm_num) (by norm_num)
      (mul_nonneg hK (pow_nonneg hC _)) (fun z hz w hw => hUnit z w hz hw)
    refine ⟨Y ∘ fromHeatBox n, fun z hz => hYm _ (fromHeatBox_mem n hz), ?_, ?_⟩
    · intro ω
      exact (hYc ω).comp (continuous_fromHeatBox n).continuousOn (fun _ hz => fromHeatBox_mem n hz)
    · intro z hz
      simpa only [Function.comp_apply, toHeatBox_fromHeatBox] using hYe _ (fromHeatBox_mem n hz)
  choose Y hYm hYc hYe using hLocal
  have hMono : Monotone heatBox := by
    intro n m hnm
    have hR : heatBoxRadius n ≤ heatBoxRadius m := by unfold heatBoxRadius; gcongr
    exact prod_mono (Icc_subset_Icc le_rfl hR) (Icc_subset_Icc (neg_le_neg hR) hR)
  letI (n : ℕ) : Nonempty (heatBox n) := ⟨⟨(0, 0), ⟨⟨le_rfl, (heatBoxRadius_pos n).le⟩,
    neg_nonpos.mpr (heatBoxRadius_pos n).le, (heatBoxRadius_pos n).le⟩⟩⟩
  obtain ⟨Z, hZm, hZc, hZe⟩ := continuousModification_of_exhaustion halfPlane heatBox hMono
    (fun _ _ hz => ⟨hz.1.1, mem_univ _⟩) heatBox_horizon (fun n => denseSeq (heatBox n))
    (fun _ => denseRange_denseSeq _) X Y hYm hYc hYe
  exact ⟨Z, fun z hz => hZm z ⟨hz, mem_univ _⟩, hZc, fun z hz => hZe z ⟨hz, mem_univ _⟩⟩

end SBM

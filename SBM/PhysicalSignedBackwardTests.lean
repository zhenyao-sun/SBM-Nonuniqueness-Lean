import SBM.SignedBackwardHeatTest
import SBM.SelectionSignedBackwardSpatialBound
import SBM.SelectionSignedScreenClassical

open MeasureTheory Set Filter Topology
open SBM.SelectionSignedBackwardSpatialBound SBM.SelectionSignedScreenClassical
open SBM.SelectionSignedScreenKernelRestart SBM.SelectionScreenFreeRestart
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionFiniteKernelComparison

namespace SBM

private theorem abs_gaussian_envelope {β : ℝ} (hβ : 0 < β) (c x : ℝ) :
    Real.exp (-β * (x - c) ^ 2) ≤ Real.exp (1 / (4 * β) + |c|) * Real.exp (-|x|) := by
  have ht := abs_add_le (x - c) c
  rw [sub_add_cancel] at ht
  have hsq : |x - c| ≤ β * (x - c) ^ 2 + 1 / (4 * β) := by
    have he : |x - c| * (4 * β) ≤ (β * (x - c) ^ 2) * (4 * β) + 1 := by
      nlinarith [sq_nonneg (2 * β * |x - c| - 1),
        congrArg (fun w => 4 * β ^ 2 * w) (sq_abs (x - c))]
    calc
      _ ≤ ((β * (x - c) ^ 2) * (4 * β) + 1) / (4 * β) :=
        (le_div_iff₀ (by positivity)).mpr he
      _ = _ := by field_simp
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hsq, ht])

private theorem reverse_mild_to_backward_test {u d : ℝ × ℝ → ℝ} {ε T C D : ℝ}
    (hu : ContinuousOn u (Icc ε T ×ˢ (univ : Set ℝ)))
    (hd : ContinuousOn d (Icc ε T ×ˢ (univ : Set ℝ)))
    (huB : ∀ s ∈ Icc ε T, ∀ x, |u (s, x)| ≤ C * Real.exp (-|x|))
    (hdB : ∀ s ∈ Icc ε T, ∀ x, |d (s, x)| ≤ D * Real.exp (-|x|))
    (hm : ∀ a ∈ Icc ε T, ∀ b ∈ Icc ε T, a < b → ∀ x,
      u (b, x) = heatFlow (fun y => u (a, y)) (b - a) x + heatDuhamel (-d) a b x) :
    SignedBackwardHeatTest (fun p => u (T - p.1, p.2)) (fun p => d (T - p.1, p.2))
      (T - ε) C D := by
  let r (s : ℝ) := T - s
  have hr (s : ℝ) (hs : s ∈ Icc 0 (T - ε)) : r s ∈ Icc ε T :=
    ⟨by dsimp [r]; linarith only [hs.2], sub_le_self _ hs.1⟩
  have hrc : Continuous r := continuous_const.sub continuous_id
  refine ⟨hu.comp ((hrc.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hr p.1 hp.1, hp.2⟩),
    hd.comp ((hrc.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hr p.1 hp.1, hp.2⟩),
    fun s hs => huB _ (hr s hs), fun s hs => hdB _ (hr s hs), ?_⟩
  intro a ha b hb hab x
  rcases hab.eq_or_lt with rfl | hab
  · simp [heatFlow]
  · obtain he := hm (r b) (hr b hb) (r a) (hr a ha) (sub_lt_sub_left hab T) x
    rw [heatDuhamel_eq_intervalIntegral _ (sub_le_sub_left hab.le T)] at he
    let k (v : ℝ) := heatFlow (fun y => d (v, y)) (T - a - v) x
    have hc :
        (∫ s in a..b, heatFlow (fun y => d (T - s, y)) (s - a) x) =
          ∫ v in (T - b)..(T - a), k v := by
      rw [← intervalIntegral.integral_comp_sub_left k T]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [k]
      rw [show T - a - (T - s) = s - a by ring]
    have hneg :
        (∫ v in r b..r a, heatFlow (fun y => (-d) (v, y)) (r a - v) x) =
          -(∫ v in (T - b)..(T - a), k v) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro v _
      simpa only [r, k, Pi.neg_apply, neg_one_mul] using
        (heatFlow_const_mul (fun y => d (v, y)) (-1 : ℝ) (T - a - v) x).trans
          (neg_one_mul _)
    rw [hneg, show r a - r b = b - a by dsimp [r]; ring] at he
    rw [hc]
    change heatFlow (fun y => u (r b, y)) (b - a) x - u (r a, x) = _
    linarith only [he]

/-- The actual signed potential and its strength kernel give the two
backward tests with quadratic and mixed drift on every positive-lag slab. -/
theorem physical_signed_backward_tests {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b B ε T : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    (hε : 0 < ε) (hεT : ε ≤ T)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y) (hGb : ∀ y, G y ≤ B * Real.exp (-b * (y - c)^2)) :
    let v (p : ℝ × ℝ) := (V - H) (T - p.1, p.2)
    let d (p : ℝ × ℝ) := kernelOn (V - H) 0 (T - p.1) c p.2
    ∃ C ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ),
      SignedBackwardHeatTest v (fun p => v p ^ 2 / 2) (T - ε) C K ∧
      SignedBackwardHeatTest d (v * d) (T - ε) C K ∧
      ∀ s ∈ Icc 0 (T - ε), ∀ x, 0 ≤ d (s, x) := by
  let U := V - H
  let Z (p : ℝ × ℝ) := kernelOn U 0 p.1 c p.2
  obtain ⟨L, β, hL, hβ, hEnv⟩ := signed_positive_lag_spatial_majorant W hq ha hζ htilt hA hb hB
    hε hεT hV hH hG hG₀ hGb
  let C := L * Real.exp (1 / (4 * β) + |c|)
  have hC : 0 ≤ C := mul_nonneg hL (Real.exp_nonneg _)
  have hZ (s : ℝ) (hs : s ∈ Icc ε T) (x : ℝ) :
      Z (s, x) = finitePointSourceKilledHeatKernel U 0 s c x :=
    kernelOn_eq le_rfl (hε.trans_le hs.1) c x
  have hU (s : ℝ) (hs : s ∈ Icc ε T) (x : ℝ) : |U (s, x)| ≤ C * Real.exp (-|x|) :=
    (hEnv s hs x).1.trans ((mul_le_mul_of_nonneg_left (abs_gaussian_envelope hβ c x) hL).trans_eq
      (by dsimp [C]; ring))
  have hZ₀ (s : ℝ) (hs : s ∈ Icc ε T) (x : ℝ) : 0 ≤ Z (s, x) := by
    rw [hZ s hs]
    exact (hEnv s hs x).2.1
  have hZb (s : ℝ) (hs : s ∈ Icc ε T) (x : ℝ) : |Z (s, x)| ≤ C * Real.exp (-|x|) := by
    rw [abs_of_nonneg (hZ₀ s hs x), hZ s hs]
    exact (hEnv s hs x).2.2.trans
      ((mul_le_mul_of_nonneg_left (abs_gaussian_envelope hβ c x) hL).trans_eq (by dsimp [C]; ring))
  have hProd (u z : ℝ) (x : ℝ) (hu : |u| ≤ C * Real.exp (-|x|))
      (hz : |z| ≤ C * Real.exp (-|x|)) : |u * z| ≤ C ^ 2 * Real.exp (-|x|) := by
    rw [abs_mul, pow_two, mul_assoc]
    exact mul_le_mul (hu.trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))))) hz (abs_nonneg _) hC
  have hUc : ContinuousOn U (Icc ε T ×ˢ (univ : Set ℝ)) :=
    (signed_screen_spatialC2 W hq ha hζ htilt hA hV hH hG hε hεT).value_continuous
  have hZc : ContinuousOn Z (Icc ε T ×ˢ (univ : Set ℝ)) :=
    (signed_screen_derivative_spatialC2 W hq ha hζ htilt hA hV hH hG hε hεT).value_continuous
  have hBackU := reverse_mild_to_backward_test hUc ((hUc.pow 2).div_const 2) hU
    (D := C ^ 2) (fun s hs x => by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), pow_two]
      exact (div_le_self (abs_nonneg _) (by norm_num)).trans (hProd _ _ x (hU s hs x) (hU s hs x)))
    (fun r hr s _ hrs x => by
      have he := physical_signed_screen_absorption_restart W hq ha hζ htilt hA hV hH hG
        (hε.trans_le hr.1) hrs x
      change U (s, x) = quadraticAbsorptionMap (fun y => U (r, y)) U r s x at he
      rw [quadraticAbsorptionMap] at he
      have hSource : (-(fun p => U p ^ 2 / 2) : ℝ × ℝ → ℝ) = fun p => (-1 / 2 : ℝ) * U p ^ 2 := by
        funext p
        simp only [Pi.neg_apply]
        ring
      rw [hSource, heatDuhamel_const_mul]
      linarith only [he])
  have hBackZ := reverse_mild_to_backward_test hZc (hUc.mul hZc) hZb
    (D := C ^ 2) (fun s hs x => hProd _ _ x (hU s hs x) (hZb s hs x))
    (fun r hr s _ hrs x => (physical_signed_screen_kernel_restart W hq ha hζ htilt.le hA hV hH
      (hε.trans_le hr.1) hrs x).1)
  exact ⟨C, hC, C ^ 2, sq_nonneg _, hBackU, hBackZ,
    fun s hs x => hZ₀ _ ⟨by linarith only [hs.2], sub_le_self _ hs.1⟩ x⟩

end SBM

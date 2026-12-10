import SBM.SelectionLatticeScalarBoundedIto
import SBM.SelectionLatticeScalarUnstop
import SBM.SelectionBackwardFirstHit

namespace SBM.SelectionLatticeScalarGrid

open MeasureTheory Filter Set
open scoped Topology
open SBM.SelectionLatticeNegativePart SBM.SelectionBackwardFirstHit
open SBM.SelectionContinuousOptionalSampling SBM.SelectionBackwardStoppedCompensation

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ}

set_option maxHeartbeats 1000000 in
/-- Localize a scalar smooth test at adapted first hits and then remove the
stopping. A continuous adapted envelope may bound merely measurable drift
and bracket densities. -/
theorem expected_test_ito {T K₀ k L : ℝ} (hT : 0 ≤ T)
    (φ slope curvature : ℝ → ℝ) (hφ : Measurable φ)
    (hpc : Continuous slope) (hcc : Continuous curvature)
    (hLip : ∀ x y, |φ x - φ y| ≤ |x - y|)
    (hpb : ∀ x, |slope x| ≤ 1) (hcb : ∀ x, |curvature x| ≤ L)
    (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hTaylor : ∀ x m b δ : ℝ, |m + b| ≤ δ → |m| ≤ δ →
      |φ (x + (m + b)) - φ x - (slope x * b) - curvature x * m ^ 2 / 2 - slope x * m| ≤
        k * δ * (m + b) ^ 2 + L * δ * |b|)
    (hK₀ : 0 ≤ K₀) (X M A E b a : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hE : Adapted F E) (hM : Martingale M F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hAc : ∀ ω, Continuous (fun t => A t ω))
    (hEc : ∀ ω, Continuous (fun t => E t ω))
    (h₀ : ∀ ω, M 0 ω = 0 ∧ |X 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀)
    (hb : Measurable (Function.uncurry b)) (ha : Measurable (Function.uncurry a))
    (hbI : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (haI : Integrable (fun z : Ω × ℝ => a z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hcap : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E r ω ∧ a r ω ∈ Icc 0 (E r ω))
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω + (∫ r in Ioc 0 t, b r ω) ∧ A t ω = ∫ r in Ioc 0 t, a r ω) :
    (∫ ω, φ (X T ω) ∂P) = (∫ ω, φ (X 0 ω) ∂P) +
      ∫ s in Ioc 0 T, ∫ ω, slope (X s ω) * b s ω +
        curvature (X s ω) * a s ω / 2 ∂P := by
  let K (n : ℕ) := K₀ + n
  have hK (n : ℕ) : 0 ≤ K n := by dsimp only [K]; positivity
  let τ (n : ℕ) := firstHit T (K n) X M E
  have hτ (n : ℕ) : IsStoppingTime F (τ n) :=
    firstHit_isStoppingTime hT hX hM.adapted hE hXc hMc hEc
  have hτb (n : ℕ) (ω : Ω) : τ n ω ∈ Icc 0 T := firstHit_mem_Icc hT X M E ω
  have hτm (n : ℕ) : Measurable (τ n) := (hτ n).measurable.mono (hτ n).measurableSpace_le le_rfl
  have hKlim : Tendsto K atTop atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop n] with j hj
    exact hn.le.trans ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_left hK₀))
  have he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T :=
    Eventually.of_forall fun ω =>
      firstHit_eventually_eq_end hT hKlim ω (hXc ω).continuousOn (hMc ω).continuousOn (hEc ω).continuousOn
  have hXjoint : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc (fun t => (hX t).measurable.mono (F.le _) le_rfl)
  let R (z : ℝ × Ω) := slope (X z.1 z.2) * b z.1 z.2 +
    curvature (X z.1 z.2) * a z.1 z.2 / 2
  have hRm : Measurable R :=
    ((hpc.measurable.comp hXjoint).mul hb).add (((hcc.measurable.comp hXjoint).mul ha).div_const 2)
  have hRI : Integrable R ((volume.restrict (Ioc 0 T)).prod P) := by
    have hM : Integrable (fun z : ℝ × Ω => |b z.1 z.2| + (L / 2) * |a z.1 z.2|)
        ((volume.restrict (Ioc 0 T)).prod P) :=
      hbI.swap.abs.add (haI.swap.abs.const_mul _)
    refine hM.mono' hRm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ?_
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hpb _) (abs_nonneg _)).trans_eq (one_mul _)
    · rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcb _) (abs_nonneg _)) (by norm_num)
  have hXi : Integrable (X 0) P :=
    (integrable_const K₀).mono' (((hX 0).measurable.mono (F.le _) le_rfl).aestronglyMeasurable)
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (h₀ ω).2.1)
  refine expected_test_of_stopped hT φ slope curvature hφ hLip hXi X M b a hM hMc hbI hb
    (hI.mono fun _ H t ht => (H t ht).1) hRI hRm τ hτ hτb he ?_
  intro n
  let U := stoppedProcess X (τ n)
  let N := stoppedProcess M (τ n)
  let C := stoppedProcess A (τ n)
  let b₀ (r : ℝ) (ω : Ω) := if r ≤ τ n ω then b r ω else 0
  let a₀ (r : ℝ) (ω : Ω) := if r ≤ τ n ω then a r ω else 0
  have huC (ω : Ω) : Continuous (fun r => U r ω) :=
    (hXc ω).comp (continuous_id.min continuous_const)
  have hnC (ω : Ω) : Continuous (fun r => N r ω) :=
    (hMc ω).comp (continuous_id.min continuous_const)
  have hu := hX.stoppedProcess hXc (hτ n)
  have hn := stoppedProcess_martingale hM hMc (hτ n)
  have hC := stoppedProcess_martingale hA (fun ω => ((hMc ω).pow 2).sub (hAc ω)) (hτ n)
  have hUm : Measurable (Function.uncurry U) :=
    measurable_uncurry_of_continuous_of_measurable huC (fun t => (hu t).measurable.mono (F.le _) le_rfl)
  have hS : MeasurableSet {z : ℝ × Ω | z.1 ≤ τ n z.2} :=
    measurableSet_le measurable_fst ((hτm n).comp measurable_snd)
  have hb₀ : Measurable (Function.uncurry b₀) := hb.indicator hS
  have ha₀ : Measurable (Function.uncurry a₀) := ha.indicator hS
  have hInit (ω : Ω) :
      |X 0 ω| ≤ K n ∧ |M 0 ω| ≤ K n ∧ E 0 ω ≤ K n := by
    have hk : K₀ ≤ K n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    exact ⟨(h₀ ω).2.1.trans hk,
      by rw [(h₀ ω).1, abs_zero]; exact hK n, (h₀ ω).2.2.trans hk⟩
  have huB : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, |U r ω| ≤ K n ∧ |N r ω| ≤ K n :=
    Eventually.of_forall fun ω r hr =>
      (firstHit_stopped_bounds hT (hXc ω).continuousOn (hMc ω).continuousOn
        (hEc ω).continuousOn (hInit ω).1 (hInit ω).2.1 (hInit ω).2.2 hr.1).imp_right And.left
  have hbB : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T),
      |b₀ r ω| ≤ K n ∧ a₀ r ω ∈ Icc 0 (K n) := by
    filter_upwards [hcap] with ω hω
    filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with r hr ht
    by_cases H : r ≤ τ n ω
    · have he := (firstHit_bounds hT (hXc ω).continuousOn (hMc ω).continuousOn
        (hEc ω).continuousOn (hInit ω).1 (hInit ω).2.1 (hInit ω).2.2
        ⟨ht.1.le, H⟩).2.2
      exact ⟨by simpa only [b₀, if_pos H] using hr.1.trans he,
        by simpa only [a₀, if_pos H] using ⟨hr.2.1, hr.2.2.trans he⟩⟩
    · simp only [b₀, a₀, if_neg H, abs_zero]
      exact ⟨hK n, le_rfl, hK n⟩
  have hI₀ : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      U t ω = U 0 ω + N t ω - N 0 ω + (∫ r in Ioc 0 t, b₀ r ω) ∧
      C t ω = ∫ r in Ioc 0 t, a₀ r ω := by
    filter_upwards [hI, hbI.prod_right_ae, haI.prod_right_ae] with ω H hbi hai
    intro t ht
    have hτ₀ := (hτb n ω).1
    have ht' : min t (τ n ω) ∈ Icc 0 T := ⟨le_min ht.1 hτ₀, (min_le_left _ _).trans ht.2⟩
    have integralCut {q : ℝ → ℝ} (hq : IntegrableOn q (Ioc 0 T)) :
        (∫ r in Ioc 0 (min t (τ n ω)), q r) =
          ∫ r in Ioc 0 t, if r ≤ τ n ω then q r else 0 := by
      have H' := stopped_primitive_sub_eq_integral_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hq) (s := 0)
        le_rfl ht.1 ht.2 hτ₀
      simpa only [min_eq_left hτ₀, intervalIntegral.integral_same, sub_zero,
        intervalIntegral.integral_of_le ht'.1, indicator, mem_Iic] using H'
    dsimp only [U, N, C, stoppedProcess]
    rw [min_eq_left hτ₀, (h₀ ω).1, sub_zero, (H _ ht').1, (H _ ht').2,
      integralCut hbi, integralCut hai]
    exact ⟨rfl, rfl⟩
  have hφB (x : ℝ) (hx : |x| ≤ K n) : |φ x| ≤ K n + |φ 0| := by
    calc
      _ = |φ x - φ 0 + φ 0| := by rw [sub_add_cancel]
      _ ≤ |φ x - φ 0| + |φ 0| := abs_add_le _ _
      _ ≤ _ := add_le_add_right ((hLip x 0).trans (by simpa only [sub_zero] using hx)) _
  have hTest := expected_test_bounded hT φ slope curvature hφ hpc hcc hφB hpb hcb hk hL hTaylor
    (hK n) (hK n) U N C b₀ a₀
    hu hn hC hUm hb₀ ha₀
    (Eventually.of_forall fun ω => ⟨(huC ω).continuousOn, (hnC ω).continuousOn⟩) huB hbB hI₀
  have hterm (ω : Ω) : U T ω = X (τ n ω) ω := by simp [U, stoppedProcess, min_eq_right (hτb n ω).2]
  have hstart (ω : Ω) : U 0 ω = X 0 ω := by simp [U, stoppedProcess, min_eq_left (hτb n ω).1]
  simp only [hterm, hstart] at hTest
  rw [hTest]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  apply integral_congr_ae
  filter_upwards with ω
  by_cases H : r ≤ τ n ω
  · simp [U, stoppedProcess, b₀, a₀, H]
  · simp [b₀, a₀, H]

set_option maxHeartbeats 1000000 in
/-- Localize a scalar smooth test at adapted first hits and then remove the
stopping. A continuous adapted envelope may bound merely measurable drift
and bracket densities. -/
theorem expected_smoothNeg_ito {T ε v K₀ : ℝ} (hT : 0 ≤ T) (hε : 0 < ε)
    (hK₀ : 0 ≤ K₀) (X M A E b a : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hE : Adapted F E) (hM : Martingale M F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hAc : ∀ ω, Continuous (fun t => A t ω))
    (hEc : ∀ ω, Continuous (fun t => E t ω))
    (h₀ : ∀ ω, X 0 ω = v ∧ M 0 ω = 0 ∧ |v| ≤ K₀ ∧ E 0 ω ≤ K₀)
    (hb : Measurable (Function.uncurry b)) (ha : Measurable (Function.uncurry a))
    (hbI : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (haI : Integrable (fun z : Ω × ℝ => a z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hcap : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E r ω ∧ a r ω ∈ Icc 0 (E r ω))
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = v + M t ω + (∫ r in Ioc 0 t, b r ω) ∧ A t ω = ∫ r in Ioc 0 t, a r ω) :
    (∫ ω, smoothNeg ε (X T ω) ∂P) = smoothNeg ε v +
      ∫ s in Ioc 0 T, ∫ ω, smoothSlope ε (X s ω) * b s ω +
        smoothCurvature ε (X s ω) * a s ω / 2 ∂P := by
  have hφ : Measurable (smoothNeg ε) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothNeg hε x).continuousAt).measurable
  have hpc : Continuous (smoothSlope ε) := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_smoothSlope hε x).continuousAt
  have hcc : Continuous (smoothCurvature ε) := by
    unfold smoothCurvature smoothRadius
    have hr : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 + ε ^ 2)) := by fun_prop
    exact continuous_const.div (continuous_const.mul (hr.pow 3))
      (fun x => mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'))
  have hpb (x : ℝ) : |smoothSlope ε x| ≤ 1 := by
    have H := smoothSlope_bounds hε x
    rw [abs_of_nonpos H.2]
    linarith only [H.1]
  have hLip (x y : ℝ) : |smoothNeg ε x - smoothNeg ε y| ≤ |x - y| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (univ : Set ℝ))
      (fun r _ => (hasDerivAt_smoothNeg hε r).hasDerivWithinAt)
      (fun r _ => by simpa only [Real.norm_eq_abs] using hpb r)
      convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs, one_mul] using H
  have hcb (x : ℝ) : |smoothCurvature ε x| ≤ (2 * ε)⁻¹ := by
    rw [abs_of_nonneg (smoothCurvature_nonneg _ _)]
    exact smoothCurvature_le_inv hε x
  have hTaylor (x m b q : ℝ) (hmb : |m + b| ≤ q) (hm : |m| ≤ q) :
      |smoothNeg ε (x + (m + b)) - smoothNeg ε x - (smoothSlope ε x * b) -
        smoothCurvature ε x * m ^ 2 / 2 - smoothSlope ε x * m| ≤
        (3 / (2 * ε ^ 2)) * q * (m + b) ^ 2 + (2 * ε)⁻¹ * q * |b| := by
    have h₀ := abs_smoothNeg_compensated_step_le hε (x := x) (A := 0) hmb hm
    have hq₀ : 0 ≤ q := (abs_nonneg m).trans hm
    have hUpper : smoothCurvature ε x * q * |b| ≤ (2 * ε)⁻¹ * q * |b| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (smoothCurvature_le_inv hε x) hq₀) (abs_nonneg _)
    refine (le_of_eq ?_).trans (h₀.trans (add_le_add_left hUpper _))
    congr 1
    ring
  have hRandom (ω : Ω) : M 0 ω = 0 ∧ |X 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀ := by
    rw [(h₀ ω).1]
    exact (h₀ ω).2
  have hPath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω + (∫ r in Ioc 0 t, b r ω) ∧ A t ω = ∫ r in Ioc 0 t, a r ω := by
    filter_upwards [hI] with ω hω
    simpa only [(h₀ ω).1] using hω
  have h := expected_test_ito hT (smoothNeg ε) (smoothSlope ε) (smoothCurvature ε)
    hφ hpc hcc hLip hpb hcb (by positivity) (by positivity) hTaylor hK₀
    X M A E b a hX hE hM hA hXc hMc hAc hEc hRandom hb ha hbI haI hcap hPath
  simpa only [show ∀ ω, X 0 ω = v from fun ω => (h₀ ω).1, integral_const, measureReal_univ_eq_one, one_smul] using h

end SBM.SelectionLatticeScalarGrid

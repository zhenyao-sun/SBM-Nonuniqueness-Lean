import SBM.FiniteSelectionCells
import SBM.SelectionCenterDiscretization
import SBM.SelectedMomentLimits

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1700000 in
/-- Uniform conditional estimates for fixed points on every earlier
cell imply the same bounds at the actual bounded random center.
The sampling locations are moved slightly inward before taking limits
so that they stay in the appropriate occupation rectangle. -/
theorem selected_random_point_moments {s : ℝ} {E : Set Ω}
    (hE : MeasurableSet[F.filtration s] E) (hEP : P E ≠ 0)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) {R : ℝ}
    (hXb : ∀ ω, |X ω| ≤ R) {a y : ℝ} (ha : 0 < a) (hy : |y| ≤ 2)
    (V : Ω → ℝ → ℝ) (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ ω ∂P, Continuous (V ω)) (hV₀ : ∀ ω x, 0 ≤ V ω x)
    {c C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (late : Prop)
    (hCell : ∀ (E' : Set Ω), MeasurableSet[F.filtration s] E' → E' ⊆ E → P E' ≠ 0 →
      ∀ x : ℝ, (∀ᵐ ω ∂P[|E'], |x - X ω| ≤ 2 * a) →
        Integrable (fun ω => V ω x) P[|E'] ∧
        (∫ ω, V ω x ∂P[|E']) ≤ C ∧
        (late → (∀ᵐ ω ∂P[|E'], |x-X ω| ≤ a) → c ≤ ∫ ω, V ω x ∂P[|E']) ∧
        (late → Integrable (fun ω => V ω x ^ 2) P[|E'] ∧
          (∫ ω, V ω x ^ 2 ∂P[|E']) ≤ K)) :
    let Q := P[|E]
    let g (ω : Ω) := V ω (X ω + a*y)
    Integrable g Q ∧ (∫ ω, g ω ∂Q) ≤ C ∧
    (late → Integrable (fun ω => g ω ^ 2) Q ∧ (∫ ω, g ω ^ 2 ∂Q) ≤ K) ∧
    (late → |y| ≤ 1 → c ≤ ∫ ω, g ω ∂Q) := by
  intro Q g
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  let ε (n : ℕ) := ((n : ℝ) + 2)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using tendsto_inv_atTop_zero.comp ht
  have hp (n : ℕ) := @bounded_center_finite_approximation Ω (F.filtration s) X hX R (a * ε n)
    (mul_pos ha (hε n)) hXb
  choose Z hZ hZfinite hD using hp
  let loc (n : ℕ) (z : ℝ) := z + a * ((1 - ε n) * y)
  let f (n : ℕ) (ω : Ω) := V ω (loc n (Z n ω))
  have hZm (n : ℕ) : Measurable (Z n) := (hZ n).mono (F.filtration.le s) le_rfl
  have hFm (n : ℕ) : Measurable (f n) :=
    hVm.comp (measurable_id.prodMk ((hZm n).add measurable_const))
  have hGm : Measurable g := hVm.comp
    (measurable_id.prodMk ((hX.mono (F.filtration.le s) le_rfl).add measurable_const))
  have hZlim (ω : Ω) : Tendsto (fun n => Z n ω) atTop (𝓝 (X ω)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hL : Tendsto (fun n => a * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hεlim.const_mul a
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
      simpa only [Real.dist_eq, abs_sub_comm] using hD n ω) hL
  have hxlim (ω : Ω) : Tendsto (fun n => loc n (Z n ω)) atTop (𝓝 (X ω + a*y)) := by
    have ht := (hZlim ω).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hεlim).mul_const y |>.const_mul a)
    simpa only [sub_zero, one_mul] using ht
  have hContin : ∀ᵐ ω ∂Q, Continuous (V ω) := cond_absolutelyContinuous.ae_le hV
  have hlim : ∀ᵐ ω ∂Q, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) :=
    hContin.mono fun ω hw => (hw.continuousAt (x := X ω + a*y)).tendsto.comp (hxlim ω)
  have hCell' (n : ℕ) (z : ℝ) (hz : P (E ∩ Z n ⁻¹' {z}) ≠ 0) :
      let Q' := P[|E ∩ Z n ⁻¹' {z}]
      Integrable (f n) Q' ∧ (∫ ω, f n ω ∂Q') ≤ C ∧
      (late → |y| ≤ 1 → c ≤ ∫ ω, f n ω ∂Q') ∧
      (late → Integrable (fun ω => f n ω ^ 2) Q' ∧ (∫ ω, f n ω ^ 2 ∂Q') ≤ K) := by
    intro Q'
    let E' := E ∩ Z n ⁻¹' {z}
    have hE' : MeasurableSet[F.filtration s] E' := hE.inter (hZ n (measurableSet_singleton _))
    have hEZ : ∀ᵐ ω ∂Q', Z n ω = z :=
      Measure.smul_absolutelyContinuous.ae_le
        ((ae_restrict_mem (F.filtration.le s _ hE')).mono fun _ hw => hw.2)
    have hx {B : ℝ} (hB : 1 ≤ B) (hyB : |y| ≤ B) :
        ∀ᵐ ω ∂Q', |loc n z - X ω| ≤ B * a := by
      filter_upwards [hEZ] with ω hω
      have hDist : |z - X ω| ≤ a * ε n := by rw [abs_sub_comm, ← hω]; exact hD n ω
      have hv : 0 ≤ 1 - ε n := sub_nonneg.mpr (hεle n)
      calc
        |loc n z - X ω| = |(z-X ω)+a*((1-ε n)*y)| := by congr 1; dsimp [loc]; ring
        _ ≤ |z-X ω| + |a*((1-ε n)*y)| := abs_add_le _ _
        _ ≤ a * ε n + a * ((1-ε n) * B) := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hv]
          exact add_le_add hDist (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hyB hv) ha.le)
        _ ≤ B * a := by
          nlinarith only [mul_nonneg (mul_nonneg ha.le (hε n).le) (sub_nonneg.mpr hB)]
    obtain ⟨hI, hUp, hLow, hSq⟩ := hCell E' hE' inter_subset_left hz (loc n z) (hx (by norm_num) hy)
    have hEq : f n =ᵐ[Q'] fun ω => V ω (loc n z) :=
      hEZ.mono fun ω hω => by simp only [f, hω]
    have hEq₂ : (fun ω => f n ω ^ 2) =ᵐ[Q'] fun ω => V ω (loc n z) ^ 2 :=
      hEq.fun_comp (fun t : ℝ => t ^ 2)
    refine ⟨hI.congr hEq.symm, (integral_congr_ae hEq).trans_le hUp, ?_, ?_⟩
    · intro hL hy₁
      exact (hLow hL (by simpa only [one_mul] using hx le_rfl hy₁)).trans_eq (integral_congr_ae hEq.symm)
    · intro hL
      exact ⟨(hSq hL).1.congr hEq₂.symm, (integral_congr_ae hEq₂).trans_le (hSq hL).2⟩
  have hFirst (n : ℕ) := integrable_cond_finite_cells (F.filtration.le s _ hE) hEP (hZm n)
    (hZfinite n) (fun z _ hz => ⟨(hCell' n z hz).1, (hCell' n z hz).2.1⟩)
  have hSecond (hL : late) (n : ℕ) := integrable_cond_finite_cells (F.filtration.le s _ hE) hEP (hZm n)
    (hZfinite n) (fun z _ hz => (hCell' n z hz).2.2.2 hL)
  have hFirstLimit := nonneg_integral_le_of_ae_limit (fun n => (hFirst n).1)
    (fun n => ae_of_all _ fun _ => hV₀ _ _) hGm.aestronglyMeasurable
    (ae_of_all _ fun _ => hV₀ _ _) hlim hC (fun n => (hFirst n).2)
  refine ⟨hFirstLimit.1, hFirstLimit.2, ?_, ?_⟩
  · intro hL
    exact nonneg_integral_le_of_ae_limit (fun n => (hSecond hL n).1)
      (fun n => ae_of_all _ fun _ => sq_nonneg _) (hGm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (hlim.mono fun _ h => h.pow 2) hK (fun n => (hSecond hL n).2)
  · intro hL hy₁
    have hLow (n : ℕ) : c ≤ ∫ ω, f n ω ∂Q := by
      have hh := integrable_cond_finite_cells (F.filtration.le s _ hE) hEP (hZm n) (hZfinite n)
        (Z := fun ω => -f n ω) (C := -c) (fun z _ hz => by
          refine ⟨(hCell' n z hz).1.neg, ?_⟩
          rw [integral_neg]
          exact neg_le_neg ((hCell' n z hz).2.2.1 hL hy₁))
      simpa only [integral_neg, neg_le_neg_iff] using hh.2
    exact le_integral_of_ae_limit_of_secondMoment (fun n => (hFirst n).1)
      (fun n => ae_of_all _ fun _ => hV₀ _ _) hFirstLimit.1
      (ae_of_all _ fun _ => hV₀ _ _) hlim (fun n => (hSecond hL n).1) (fun n => (hSecond hL n).2) hLow

end SBM

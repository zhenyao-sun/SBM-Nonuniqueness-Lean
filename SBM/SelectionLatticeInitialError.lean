import SBM.SelectionLatticeHeatJoint
import SBM.SelectionLatticeCenteredRows
import SBM.SelectionLatticePoissonMoments

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace SBM.SelectionLatticeMild

open SBM.SelectionLatticeMildKernel SBM.SelectionLatticeHeatConvergence
open SBM.SelectionLatticeHeatSemigroup SBM.SelectionLatticeWalshCells
open SBM.SelectionLatticeHeatEnergy

set_option maxHeartbeats 550000 in
private theorem abs_initialFlow_sub_site_le {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {f : ℝ → ℝ} {C : ℝ≥0} (hLip : LipschitzWith C f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (i : ℤ) {R : ℝ} (hR : 0 < R) :
    |initialFlow h (fun j => f (h * (j : ℝ))) t i - f (h * (i : ℝ))| ≤
      (C : ℝ) * (R + t / R) := by
  let δ (j : ℤ) := f (h * (j : ℝ)) - f (h * (i : ℝ))
  let p (j : ℤ) := poissonRow h t (j - i)
  let d (j : ℤ) := h * (j - i : ℤ)
  have hp₀ (j : ℤ) : 0 ≤ p j := poissonRow_nonneg h t (j - i)
  have hp : HasSum p 1 := (Equiv.subRight i).hasSum_iff.mpr (poissonRow_hasSum h t)
  have hM : HasSum (fun j => d j ^ 2 * p j) t :=
    (Equiv.subRight i).hasSum_iff.mpr (poissonRow_physical_secondMoment hh ht)
  have hδ (j : ℤ) : |δ j| ≤ (C : ℝ) * |d j| := by
    have H := hLip.dist_le_mul (h * (j : ℝ)) (h * (i : ℝ))
    simp only [Real.dist_eq] at H
    have heq : h * (j : ℝ) - h * (i : ℝ) = d j := by unfold d; push_cast; ring
    rwa [heq] at H
  have hP (j : ℤ) : |d j| ≤ R + d j ^ 2 / R := by
    have hSq : |d j| ^ 2 = d j ^ 2 := sq_abs _
    have hBound : |d j| ≤ (R ^ 2 + d j ^ 2) / R := by
      apply (le_div_iff₀ hR).mpr
      nlinarith [sq_nonneg (|d j| - R)]
    exact hBound.trans_eq (by rw [add_div, pow_two, mul_div_cancel_right₀ _ hR.ne'])
  have hTerm (j : ℤ) : ‖p j * δ j‖ ≤
      (C : ℝ) * (R * p j + (d j ^ 2 * p j) / R) := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp₀ j), Real.norm_eq_abs]
    calc
      _ ≤ p j * ((C : ℝ) * |d j|) := mul_le_mul_of_nonneg_left (hδ j) (hp₀ j)
      _ ≤ p j * ((C : ℝ) * (R + d j ^ 2 / R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP j) C.coe_nonneg) (hp₀ j)
      _ = _ := by ring
  have hSum : HasSum (fun j => (C : ℝ) * (R * p j + (d j ^ 2 * p j) / R))
      ((C : ℝ) * (R + t / R)) := by
    simpa only [mul_one] using ((hp.mul_left R).add (hM.div_const R)).mul_left (C : ℝ)
  have hSabs : Summable (fun j => ‖p j * δ j‖) :=
    hSum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm
  have hRef : HasSum (fun j => p j * f (h * (i : ℝ))) (f (h * (i : ℝ))) := by
    simpa only [one_mul] using hp.mul_right (f (h * (i : ℝ)))
  have hF : Summable (fun j => p j * f (h * (j : ℝ))) := by
    apply Summable.of_norm
    refine (hp.summable.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp₀ j), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _) (hp₀ j)
  rw [initialFlow_eq_sum hh (fun j => f (h * (j : ℝ))) (fun j => hB _) t i, ← hRef.tsum_eq,
    ← hF.tsum_sub hRef.summable]
  simp_rw [← mul_sub]
  change |∑' j, p j * δ j| ≤ _
  exact ((norm_tsum_le_tsum_norm hSabs).trans (hSabs.tsum_le_tsum hTerm hSum.summable)).trans_eq
    hSum.tsum_eq

private theorem abs_heatFlow_sub_initial_le {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} {C : ℝ≥0} (hLip : LipschitzWith C f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    |heatFlow f t x - f x| ≤ (C : ℝ) * (R + t / R) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp only [heatFlow, lt_irrefl, if_false, sub_self, abs_zero, zero_div, add_zero]
    positivity
  let v : ℝ≥0 := ⟨t, ht⟩
  let μ := gaussianReal x v
  have hv : v ≠ 0 := fun e => h.ne' (congrArg NNReal.toReal e)
  have he : (∫ y, f y ∂μ) = heatFlow f t x := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [heatFlow, if_pos h, smul_eq_mul, heatKernel_sub_eq_gaussianPDFReal h, v]
  have hfi : Integrable f μ := (integrable_const B).mono' hLip.continuous.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hB y)
  have hVar : (∫ y, (y - x) ^ 2 ∂μ) = t := by
    have h := variance_id_gaussianReal (μ := x) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simp only [id_eq, integral_id_gaussianReal] at h
    exact h
  have hi : Integrable (fun y => (y - x) ^ 2) μ := by
    have hm : MemLp (fun y : ℝ => y - x) 2 μ :=
      (memLp_id_gaussianReal 2).sub (memLp_const x)
    exact (memLp_two_iff_integrable_sq hm.1).mp hm
  have hBnd (y : ℝ) : |f y - f x| ≤ (C : ℝ) * (R + (y - x) ^ 2 / R) := by
    have hL := hLip.dist_le_mul y x
    simp only [Real.dist_eq] at hL
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    have hAbs : |y - x| ≤ (R ^ 2 + (y - x) ^ 2) / R := by
      apply (le_div_iff₀ hR).mpr
      nlinarith [sq_abs (y - x), sq_nonneg (|y - x| - R)]
    exact hAbs.trans_eq (by rw [add_div, pow_two, mul_div_cancel_right₀ _ hR.ne'])
  rw [← he, ← show (∫ _ : ℝ, f x ∂μ) = f x by simp [integral_const, measureReal_univ_eq_one],
    ← integral_sub hfi (integrable_const _)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (hfi.sub (integrable_const _)).abs
    (((integrable_const R).add (hi.div_const R)).const_mul (C : ℝ)) hBnd).trans_eq ?_
  have hi' : Integrable (fun y => (y - x) ^ 2 / R) μ := hi.div_const R
  change (∫ y, (C : ℝ) * (R + (y - x) ^ 2 / R) ∂μ) = _
  rw [integral_const_mul, integral_add (integrable_const R) hi', integral_div, hVar]
  simp [integral_const, measureReal_univ_eq_one]

set_option maxHeartbeats 550000 in
private theorem abs_initialFlow_sub_heat_at_site_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    {f : ℝ → ℝ} {C : ℝ≥0} (hLip : LipschitzWith C f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (i : ℤ) :
    |initialFlow h (fun j => f (h * (j : ℝ))) t i - heatFlow f t (h * (i : ℝ))| ≤
      (C : ℝ) * (h / 2) + B * spatialVariation h t 0 := by
  let x := h * (i : ℝ)
  let P := heatKernel t ∘ (x - ·)
  let Q := spatialRow h t i
  let A (y : ℝ) := f (cellCenter h y)
  have hA : Measurable A :=
    (measurable_of_countable (fun j : ℤ => f (h * (j : ℝ)))).comp (measurable_index h hh)
  have hB₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  have hQm : Measurable Q := by
    have ha : Measurable (fun y : ℝ => (t, y)) := measurable_const.prodMk measurable_id
    simpa only [Q, Function.comp_def] using (measurable_spatialRow hh i).comp ha
  have hQ := spatialRow_mass hh t i
  have hP : Integrable P := integrable_heatKernel_sub ht x
  have hPm : Measurable P := ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).measurable
  have hQ₀ (y : ℝ) : 0 ≤ Q y := spatialRow_nonneg hh t i y
  have hQA : Integrable (fun y => Q y * A y) :=
    (hQ.1.norm.mul_const B).mono' (hQm.mul hA).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_eq_abs (A y)]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  have hQf : Integrable (fun y => Q y * f y) :=
    (hQ.1.norm.mul_const B).mono' (hQm.mul hLip.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_eq_abs (f y)]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  have hPf : Integrable (fun y => P y * f y) :=
    (hP.norm.mul_const B).mono' (hPm.mul hLip.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_eq_abs (f y)]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  have h1 : |(∫ y, Q y * A y) - ∫ y, Q y * f y| ≤ (C : ℝ) * (h / 2) := by
    rw [← integral_sub hQA hQf]
    simp_rw [← mul_sub]
    refine abs_integral_le_integral_abs.trans ?_
    have hi : Integrable (fun y => Q y * ((C : ℝ) * (h / 2))) := hQ.1.mul_const _
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi
      (ae_of_all _ fun y => ?_)).trans_eq ?_
    · change |Q y * (A y - f y)| ≤ Q y * ((C : ℝ) * (h / 2))
      rw [abs_mul, abs_of_nonneg (hQ₀ y)]
      have h := hLip.dist_le_mul (cellCenter h y) y
      simp only [Real.dist_eq] at h
      exact mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_left (abs_cellCenter_sub_le hh y) C.coe_nonneg)) (hQ₀ y)
    · rw [integral_mul_const, hQ.2, one_mul]
  have h2 : |(∫ y, Q y * f y) - ∫ y, P y * f y| ≤ B * spatialVariation h t 0 := by
    rw [← integral_sub hQf hPf]
    simp_rw [← sub_mul]
    refine abs_integral_le_integral_abs.trans ?_
    have hi : Integrable (fun y => B * |Q y - P y|) := ((hQ.1.sub hP).abs).const_mul B
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi
      (ae_of_all _ fun y => ?_)).trans_eq ?_
    · change |(Q y - P y) * f y| ≤ B * |Q y - P y|
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
    · have he (y : ℝ) : Q y = realCellRow h t x y := by
        have heq := dampedRow_zero_eq_latticeConvolutionKernel hh (t + 1) i (1, y)
        have hp : (0 : ℝ) < 1 ∧ 1 < t + 1 := ⟨by norm_num, by linarith⟩
        simpa only [Q, x, dampedRow, latticeConvolutionKernel, Prod.fst, Prod.snd, if_pos hp,
          neg_zero, zero_mul, Real.exp_zero, one_mul, add_sub_cancel_right] using heq
      simp_rw [he]
      rw [integral_const_mul, ← spatialVariation_eq_center_zero h t x]
      rfl
  unfold initialFlow
  rw [heatFlow, if_pos ht]
  exact (abs_sub_le (∫ y, Q y * A y) (∫ y, Q y * f y) (∫ y, P y * f y)).trans
    (add_le_add h1 h2)

private theorem abs_heatFlow_sub_space_le {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (a b : ℝ) :
    |heatFlow f t a - heatFlow f t b| ≤ B * (|a - b| * (Real.sqrt 2 / Real.sqrt t)) := by
  have hB₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  have hI (x : ℝ) : Integrable (fun y => heatKernel t (x - y) * f y) := by
    have hm : Measurable (fun y => heatKernel t (x - y)) :=
      ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).measurable
    refine ((integrable_heatKernel_sub ht x).norm.mul_const B).mono'
      (hm.mul hf).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs (f y)]
    exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg (heatKernel t (x - y)))
  simp only [heatFlow, if_pos ht]
  rw [← integral_sub (hI a) (hI b)]
  simp_rw [← sub_mul]
  refine abs_integral_le_integral_abs.trans ?_
  have hV : Integrable (fun y => B * |heatKernel t (a - y) - heatKernel t (b - y)|) :=
    (((integrable_heatKernel_sub ht a).sub (integrable_heatKernel_sub ht b)).abs).const_mul B
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hV
    (ae_of_all _ fun y => ?_)).trans ?_
  · change |(heatKernel t (a - y) - heatKernel t (b - y)) * f y| ≤
      B * |heatKernel t (a - y) - heatKernel t (b - y)|
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_sub_heatKernel_shift_le ht a b) hB₀

/-- The deterministic initial-flow error tends to zero uniformly in
time and space for bounded Lipschitz initial data sampled at the cell
centers. Small lags use the exact random-walk second moment. -/
theorem eventually_initialFlow_error_lt_uniform {f : ℝ → ℝ} {C : ℝ≥0}
    (hLip : LipschitzWith C f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {T ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 T, ∀ x,
      |initialFlow h (fun j => f (h * (j : ℝ))) t (cellIndex h x) - heatFlow f t x| < ε := by
  let R := ε / (16 * ((C : ℝ) + 1))
  let δ := R ^ 2
  have hR : 0 < R := by unfold R; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hB₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  have hE : 16 * ((C : ℝ) + 1) * R = ε := by
    unfold R
    field_simp
  let A := (C : ℝ) + B * (Real.sqrt 2 / Real.sqrt δ)
  have hA₀ : 0 ≤ A := by unfold A; positivity
  have hsmall : 0 < ε / (4 * (B + 1)) := by positivity
  have hVar := eventually_spatialVariation_lt_uniform (T := T) hδ hsmall
  have hMesh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hH : ∀ᶠ h : ℝ in 𝓝[>] 0, h < ε / (4 * (A + 1)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hMesh, hH, hVar] with h hh hh' hvar
  intro t ht x
  let i := cellIndex h x
  let y := cellCenter h x
  let q := initialFlow h (fun j => f (h * (j : ℝ))) t i
  have hDist := abs_cellCenter_sub_le hh x
  have hC₀ : (0 : ℝ) ≤ C := C.coe_nonneg
  have hA : (C : ℝ) ≤ A := le_add_of_nonneg_right (by positivity)
  have hMeshTerm : A * (h / 2) < ε / 4 := by
    have hm := (mul_lt_mul_of_pos_right hh' (show 0 < 4 * (A + 1) by positivity))
    rw [div_mul_cancel₀ _ (by positivity : 4 * (A + 1) ≠ 0)] at hm
    nlinarith [mul_nonneg hA₀ hh.le]
  change |q - heatFlow f t x| < ε
  by_cases htδ : t < δ
  · have hL := hLip.dist_le_mul y x
    simp only [Real.dist_eq] at hL
    have hL' := hL.trans (mul_le_mul_of_nonneg_left hDist hC₀)
    have hL'' := hL'.trans (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ h / 2))
    have hq : |q - f y| ≤ (C : ℝ) * (R + t / R) :=
      abs_initialFlow_sub_site_le hh ht.1 hLip hB i hR
    have hP := abs_heatFlow_sub_initial_le ht.1 hLip hB x hR
    have htR : t / R ≤ R := (div_le_iff₀ hR).mpr (by unfold δ at htδ; nlinarith)
    have hSmall : (C : ℝ) * (R + t / R) ≤ (C : ℝ) * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀
    have hε' : (C : ℝ) * (4 * R) < ε / 2 := by nlinarith [mul_nonneg hC₀ hR.le]
    calc
      _ ≤ |q - f y| + |f y - f x| + |heatFlow f t x - f x| := by
        rw [abs_sub_comm (heatFlow f t x)]
        exact (abs_sub_le q (f y) (heatFlow f t x)).trans (by
          linarith [abs_sub_le (f y) (f x) (heatFlow f t x)])
      _ ≤ (C : ℝ) * (2 * R) + A * (h / 2) + (C : ℝ) * (2 * R) :=
        add_le_add (add_le_add (hq.trans hSmall) hL'') (hP.trans hSmall)
      _ < _ := by linarith
  · have hd : δ ≤ t := not_lt.mp htδ
    have htp := hδ.trans_le hd
    have h1 : |q - heatFlow f t y| ≤ (C : ℝ) * (h / 2) + B * spatialVariation h t 0 :=
      abs_initialFlow_sub_heat_at_site_le hh htp hLip hB i
    have h2 := abs_heatFlow_sub_space_le htp hLip.continuous.measurable hB y x
    have hWeight : Real.sqrt 2 / Real.sqrt t ≤ Real.sqrt 2 / Real.sqrt δ :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hδ)
        (Real.sqrt_le_sqrt hd)
    have hl : B * (|y - x| * (Real.sqrt 2 / Real.sqrt t)) ≤
        (B * (Real.sqrt 2 / Real.sqrt δ)) * (h / 2) := by
      have hb := mul_le_mul hDist hWeight (by positivity : 0 ≤ Real.sqrt 2 / Real.sqrt t)
        (by positivity : 0 ≤ h / 2)
      exact (mul_le_mul_of_nonneg_left hb hB₀).trans_eq (by ring)
    have hr : B * spatialVariation h t 0 ≤ ε / 4 := by
      have hV := (hvar t ⟨hd, ht.2⟩).le
      have hD : B * (ε / (4 * (B + 1))) ≤ ε / 4 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0 < 4 * (B + 1))).mpr
        nlinarith
      exact (mul_le_mul_of_nonneg_left hV hB₀).trans hD
    calc
      _ ≤ |q - heatFlow f t y| + |heatFlow f t y - heatFlow f t x| := abs_sub_le _ _ _
      _ ≤ (C : ℝ) * (h / 2) + ε / 4 + (B * (Real.sqrt 2 / Real.sqrt δ)) * (h / 2) :=
        add_le_add (h1.trans (add_le_add_left hr _)) (h2.trans hl)
      _ < _ := by dsimp only [A] at hMeshTerm; nlinarith

end SBM.SelectionLatticeMild

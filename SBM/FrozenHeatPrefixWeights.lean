import SBM.HeatFlowMass
import SBM.WalshCrossRate

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

/-- The weighted backward heat tests of a finite frozen prefix. -/
noncomputable def frozenHeatPrefixWeight (a : ℝ) (t h : ℕ → ℝ)
    (φ : ℕ → ℝ → ℝ) (n : ℕ) (z : SpaceTime) : ℝ :=
  ∑ j ∈ Finset.range n, (h j)⁻¹ * (if a ≤ z.1 ∧ z.1 < t j then heatFlow (φ j) (t j - z.1) z.2 else 0)

/-- A finite prefix of bounded backward heat tests is an admissible
deterministic multiplier, with a uniform squared spatial energy
bound on every time cell. -/
theorem frozenHeatPrefixWeight_bounds {a T : ℝ} (ha : 0 ≤ a)
    (t h : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (n : ℕ)
    (ht : ∀ j < n, t j ≤ T) (hh : ∀ j < n, 0 < h j)
    (hφm : ∀ j < n, Measurable (φ j)) (hφI : ∀ j < n, Integrable (φ j))
    (hφ₀ : ∀ j < n, ∀ x, 0 ≤ φ j x) (hφ₁ : ∀ j < n, ∀ x, φ j x ≤ 1) :
    let w := frozenHeatPrefixWeight a t h φ n
    let C := ∑ j ∈ Finset.range n, (h j)⁻¹
    let B := C * ∑ j ∈ Finset.range n, (h j)⁻¹ * ∫ x, φ j x
    0 ≤ C ∧ (∀ z, 0 ≤ w z ∧ w z ≤ C) ∧
    (∀ z, z.1 < a → w z = 0) ∧ Measurable w ∧
    Integrable (fun z => w z ^ 2) intensity ∧
    (∀ r ∈ Icc a T, ∀ s ∈ Icc r T,
      (∫ z in Ioc r s ×ˢ (univ : Set ℝ), w z ^ 2 ∂intensity) ≤ B * (s - r)) := by
  intro w C B
  let ψ (j : ℕ) (z : SpaceTime) :=
    if a ≤ z.1 ∧ z.1 < t j then heatFlow (φ j) (t j - z.1) z.2 else 0
  have hψm (j : ℕ) (hj : j < n) : Measurable (ψ j) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))
      ((measurable_heatFlow_pair (hφm j hj)).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd)) measurable_const
  have hψ (j : ℕ) (hj : j < n) (z : SpaceTime) : 0 ≤ ψ j z ∧ ψ j z ≤ 1 := by
    unfold ψ
    split
    · refine ⟨heatFlow_nonneg_of_nonneg (hφ₀ j hj) _ _, (le_abs_self _).trans ?_⟩
      apply abs_heatFlow_le (hφm j hj)
      exact fun x => (abs_of_nonneg (hφ₀ j hj x)).trans_le (hφ₁ j hj x)
    · norm_num
  have hW (z : SpaceTime) : w z = ∑ j ∈ Finset.range n, (h j)⁻¹ * ψ j z := rfl
  have hC : 0 ≤ C := Finset.sum_nonneg fun j hj => inv_nonneg.mpr (hh j (Finset.mem_range.mp hj)).le
  have hb (z : SpaceTime) : 0 ≤ w z ∧ w z ≤ C := by
    rw [hW]
    refine ⟨Finset.sum_nonneg fun j hj => ?_, Finset.sum_le_sum fun j hj => ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr (hh j (Finset.mem_range.mp hj)).le) (hψ j (Finset.mem_range.mp hj) z).1
    · exact mul_le_of_le_one_right (inv_nonneg.mpr (hh j (Finset.mem_range.mp hj)).le)
        (hψ j (Finset.mem_range.mp hj) z).2
  have hw₀ (z : SpaceTime) (hz : z.1 < a) : w z = 0 := by
    simp only [hW, ψ, if_neg (fun hp : a ≤ z.1 ∧ z.1 < t _ => hz.not_ge hp.1), mul_zero, Finset.sum_const_zero]
  have hOut (z : SpaceTime) (hz : T < z.1) : w z = 0 := by
    rw [hW]
    refine Finset.sum_eq_zero fun j hj => ?_
    have he : ¬ (a ≤ z.1 ∧ z.1 < t j) := fun hp => (hz.trans_le hp.2.le).not_ge (ht j (Finset.mem_range.mp hj))
    simp [ψ, he]
  have hm : Measurable w := Finset.measurable_sum _ fun j hj =>
    (hψm j (Finset.mem_range.mp hj)).const_mul _
  have hψI (j : ℕ) (hj : j < n) (r : ℝ) :
      Integrable (fun x => ψ j (r, x)) ∧ (∫ x, ψ j (r, x)) ≤ ∫ x, φ j x := by
    by_cases hr : a ≤ r ∧ r < t j
    · simp only [ψ, if_pos hr]
      exact ⟨integrable_heatFlow_L1 (hφI j hj) _, (integral_heatFlow_eq (hφI j hj) _).le⟩
    · simpa only [ψ, if_neg hr, integral_zero, integrable_zero, true_and] using integral_nonneg (hφ₀ j hj)
  have hWI (r : ℝ) : Integrable (fun x => w (r, x)) :=
    integrable_finset_sum _ fun j hj => ((hψI j (Finset.mem_range.mp hj) r).1).const_mul _
  have hWs (r : ℝ) : Integrable (fun x => w (r, x) ^ 2) ∧
      (∫ x, w (r, x) ^ 2) ≤ B := by
    have hp (x : ℝ) : w (r, x) ^ 2 ≤ C * w (r, x) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hb _).2 (hb _).1
    have hIw := (hWI r).const_mul C
    have hs : Integrable (fun x => w (r, x) ^ 2) := hIw.mono'
      ((hm.comp (measurable_const.prodMk measurable_id)).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp x)
    refine ⟨hs, (integral_mono hs hIw hp).trans ?_⟩
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hC
    simp_rw [hW]
    rw [integral_finset_sum _ fun j hj => ((hψI j (Finset.mem_range.mp hj) r).1).const_mul _]
    exact Finset.sum_le_sum fun j hj => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hψI j (Finset.mem_range.mp hj) r).2
        (inv_nonneg.mpr (hh j (Finset.mem_range.mp hj)).le)
  have hWsI : Integrable (fun z => w z ^ 2) ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun r => (hWs r).1, ?_⟩
    have hBase : Integrable ((Icc a T).indicator (fun _ => B)) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a T)) := ⟨by simp [Real.volume_Icc]⟩
      exact integrable_const _
    refine hBase.mono' (hm.pow_const 2).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    change ‖∫ x, ‖w (r, x) ^ 2‖‖ ≤ (Icc a T).indicator (fun _ => B) r
    simp only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    by_cases hr : r ∈ Icc a T
    · rw [indicator_of_mem hr]
      exact (hWs r).2
    · rw [indicator_of_notMem hr]
      rcases not_and_or.mp (show ¬ (a ≤ r ∧ r ≤ T) from hr) with h | h
      · simp [fun x => hw₀ (r, x) (lt_of_not_ge h)]
      · simp [fun x => hOut (r, x) (lt_of_not_ge h)]
  have hi : Integrable (fun z => w z ^ 2) intensity := by
    rw [intensity_eq_prod]
    apply hWsI.mono_measure (Measure.le_iff.mpr fun S hS => ?_)
    rw [Measure.prod_apply hS, Measure.prod_apply hS]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  refine ⟨hC, hb, hw₀, hm, hi, fun r hr s hs => ?_⟩
  have hEq : intensity.restrict (Ioc r s ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Ioc r s)).prod volume := by
    rw [intensity_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ioc]
    have hSub : Ioc r s ⊆ Ioi (0 : ℝ) := fun _ hz => (ha.trans hr.1).trans_lt hz.1
    rw [inter_eq_left.mpr hSub]
  have hII := hi.integrableOn (s := Ioc r s ×ˢ (univ : Set ℝ))
  change Integrable _ (intensity.restrict _) at hII
  rw [hEq] at hII ⊢
  rw [integral_prod _ hII]
  refine (integral_mono hII.integral_prod_left (integrable_const B) (fun q => (hWs q).2)).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]
  simp [measureReal_def, Real.volume_Ioc, sub_nonneg.mpr hs.1]

/-- At each observation time, only the still-active heat tests
contribute to the envelope for the tilted drift. -/
theorem frozenHeatPrefixWeight_time_envelope {a T : ℝ} (haT : a ≤ T)
    (t h : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (n : ℕ)
    (ht : ∀ j < n, a ≤ t j ∧ t j ≤ T ∧ t j - a ≤ h j)
    (hh : ∀ j < n, 0 < h j) (hφm : ∀ j < n, Measurable (φ j))
    (hφ₀ : ∀ j < n, ∀ x, 0 ≤ φ j x) (hφ₁ : ∀ j < n, ∀ x, φ j x ≤ 1) :
    let w := frozenHeatPrefixWeight a t h φ n
    let C := ∑ j ∈ Finset.range n, (h j)⁻¹
    ∃ c : ℝ → ℝ, Measurable c ∧ (∀ r, 0 ≤ c r ∧ c r ≤ C) ∧
      (∀ z, |w z| ≤ c z.1) ∧ (∫ r in a..T, c r / 2) ≤ (n : ℝ) / 2 := by
  intro w C
  let f (j : ℕ) := (Ico a (t j)).indicator (fun _ : ℝ => (h j)⁻¹)
  let c (r : ℝ) := ∑ j ∈ Finset.range n, f j r
  have hf (j : ℕ) : Measurable (f j) := measurable_const.indicator measurableSet_Ico
  have hC (r : ℝ) : 0 ≤ c r ∧ c r ≤ C := by
    refine ⟨Finset.sum_nonneg fun j hj => ?_, Finset.sum_le_sum fun j hj => ?_⟩
    · exact indicator_nonneg (fun _ _ => inv_nonneg.mpr (hh j (Finset.mem_range.mp hj)).le) _
    · exact indicator_le_self' (s := Ico a (t j)) (fun _ _ => inv_nonneg.mpr (hh j (Finset.mem_range.mp hj)).le) r
  have hcV (z : SpaceTime) :
      |w z| ≤ c z.1 := by
    unfold w frozenHeatPrefixWeight c
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hi := inv_nonneg.mpr (hh j hj').le
    by_cases hz : z.1 ∈ Ico a (t j)
    · change |(h j)⁻¹ * (if a ≤ z.1 ∧ z.1 < t j then heatFlow (φ j) (t j - z.1) z.2 else 0)| ≤ (Ico a (t j)).indicator (fun _ => (h j)⁻¹) z.1
      rw [if_pos (show a ≤ z.1 ∧ z.1 < t j from hz), indicator_of_mem hz, abs_mul, abs_of_nonneg hi]
      apply mul_le_of_le_one_right hi
      exact abs_heatFlow_le (hφm j hj') (fun x => (abs_of_nonneg (hφ₀ j hj' x)).trans_le (hφ₁ j hj' x)) _ _
    · simp [f, hz, show ¬ (a ≤ z.1 ∧ z.1 < t j) from hz]
  refine ⟨c, Finset.measurable_sum _ fun j _ => hf j, hC, hcV, ?_⟩
  let ν : Measure ℝ := volume.restrict (Ioc a T)
  have hi (j : ℕ) : Integrable (f j) ν := by
    change Integrable ((Ico a (t j)).indicator (fun _ => (h j)⁻¹)) ν
    rw [integrable_indicator_iff measurableSet_Ico]
    letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
    exact (integrable_const _ (μ := ν)).integrableOn
  rw [intervalIntegral.integral_of_le haT, integral_div]
  change (∫ r, c r ∂ν) / 2 ≤ _
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [show (∫ r, c r ∂ν) = ∑ j ∈ Finset.range n, ∫ r, f j r ∂ν from
    integral_finset_sum _ fun j _ => hi j]
  calc
    _ ≤ ∑ j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j hj => by
      have hj' := Finset.mem_range.mp hj
      have he : Ico a (t j) ∩ Ioc a T = Ioo a (t j) := by
        ext r
        constructor
        · exact fun hz => ⟨hz.2.1, hz.1.2⟩
        · exact fun hz => ⟨⟨hz.1.le, hz.2⟩, ⟨hz.1, hz.2.le.trans (ht j hj').2.1⟩⟩
      change (∫ r in Ioc a T, (Ico a (t j)).indicator (fun _ => (h j)⁻¹) r) ≤ 1
      rw [setIntegral_indicator measurableSet_Ico, inter_comm (Ioc a T) _, he, setIntegral_const, smul_eq_mul]
      rw [show volume.real (Ioo a (t j)) = t j - a by
        simp [measureReal_def, Real.volume_Ioo, sub_nonneg.mpr (ht j hj').1]]
      exact (mul_inv_le_iff₀ (hh j hj')).mpr (by simpa using (ht j hj').2.2)
    _ = n := by simp

end SBM

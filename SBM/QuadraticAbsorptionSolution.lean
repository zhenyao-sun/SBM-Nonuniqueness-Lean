import SBM.QuadraticAbsorption

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- Uniformly contracting Picard iteration preserves measurability and a
closed pointwise constraint. This formulation keeps pointwise representatives. -/
theorem exists_measurable_picard_fixedPoint {X : Type*} [MeasurableSpace X]
    (F : (X → ℝ) → X → ℝ) {C : Set ℝ} (hC : IsClosed C) (h0 : 0 ∈ C)
    {k B : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1)
    (hfirst : ∀ x, |F (fun _ => 0) x| ≤ B)
    (hF : ∀ u, Measurable u → (∀ x, u x ∈ C) →
      Measurable (F u) ∧ ∀ x, F u x ∈ C)
    (hlip : ∀ u v, Measurable u → Measurable v → (∀ x, u x ∈ C) → (∀ x, v x ∈ C) →
      ∀ D, (∀ x, |u x - v x| ≤ D) → ∀ x, |F u x - F v x| ≤ k * D) :
    ∃ u, Measurable u ∧ (∀ x, u x ∈ C) ∧ F u = u := by
  let w : ℕ → X → ℝ := Nat.rec (fun _ => 0) fun _ u => F u
  have hw (n : ℕ) : Measurable (w n) ∧ ∀ x, w n x ∈ C := by
    induction n with
    | zero => exact ⟨measurable_const, fun _ => h0⟩
    | succ n ih => exact hF (w n) ih.1 ih.2
  have hstep (n : ℕ) (x : X) : dist (w n x) (w (n + 1) x) ≤ B * k ^ n := by
    induction n generalizing x with
    | zero => simpa [Real.dist_eq, w] using hfirst x
    | succ n ih =>
      have h := hlip (w (n + 1)) (w n) (hw (n + 1)).1 (hw n).1 (hw (n + 1)).2 (hw n).2
        (B * k ^ n) (fun y => by simpa only [Real.dist_eq, abs_sub_comm] using ih y) x
      rw [dist_comm, Real.dist_eq]
      exact h.trans_eq (by rw [pow_succ]; ring)
  have hlim (x : X) : ∃ u : ℝ, Tendsto (fun n => w n x) atTop (𝓝 u) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric k B hk (fun n => hstep n x))
  choose u hu using hlim
  have hm : Measurable u := measurable_of_tendsto_metrizable (fun n => (hw n).1)
    (tendsto_pi_nhds.mpr hu)
  have hmem (x : X) : u x ∈ C :=
    hC.mem_of_tendsto (hu x) (Eventually.of_forall fun n => (hw n).2 x)
  have herror (n : ℕ) (x : X) : |w n x - u x| ≤ B * k ^ n / (1 - k) := by
    simpa only [Real.dist_eq] using
      dist_le_of_le_geometric_of_tendsto k B hk (fun i => hstep i x) (hu x) n
  refine ⟨u, hm, hmem, funext fun x => ?_⟩
  have hlim' : Tendsto (fun n => w (n + 1) x) atTop (𝓝 (u x)) :=
    (hu x).comp (tendsto_add_atTop_nat 1)
  have hleft : Tendsto (fun n => |w (n + 1) x - F u x|) atTop (𝓝 |u x - F u x|) :=
    (hlim'.sub_const _).abs
  have hright : Tendsto (fun n : ℕ => k * (B * k ^ n / (1 - k))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hk₀ hk)).div_const (1 - k))
  have hz : |u x - F u x| ≤ 0 := le_of_tendsto_of_tendsto' hleft hright fun n =>
    hlip (w n) u (hw n).1 hm (hw n).2 hmem _ (herror n) x
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))).symm

/-- A bounded measurable mild solution exists on a short slab for signed or
nonnegative initial data. The slab length and radius are explicit. -/
theorem exists_quadraticAbsorption_short {f : ℝ → ℝ} (hf : Measurable f) {a T M R : ℝ}
    (haT : a ≤ T) (hR : 0 ≤ R) (hshort : R * (T - a) < 1)
    (hball : M + R ^ 2 * (T - a) / 2 ≤ R) (hM : ∀ x, |f x| ≤ M) :
    ∃ u : ℝ × ℝ → ℝ, Measurable u ∧ (∀ p, |u p| ≤ R) ∧
      ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u a p.1 p.2 := by
  let S := Icc a T ×ˢ (univ : Set ℝ)
  let F : ((ℝ × ℝ) → ℝ) → ℝ × ℝ → ℝ := fun u =>
    S.indicator (fun p => quadraticAbsorptionMap f u a p.1 p.2)
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hmap {u : ℝ × ℝ → ℝ} (hu : Measurable u) (huR : ∀ p, |u p| ≤ R) (p : ℝ × ℝ) :
      |F u p| ≤ R := by
    by_cases hp : p ∈ S
    · simp only [F, indicator_of_mem hp]
      refine (abs_quadraticAbsorptionMap_le hf hu hp.1.1 hM (fun t ht y => huR (t, y)) p.2).trans ?_
      exact (add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hp.1.2 a) (sq_nonneg R)) (by norm_num)) M).trans hball
    · simpa [F, hp] using hR
  obtain ⟨u, hu, huR, hfix⟩ := exists_measurable_picard_fixedPoint F
    (C := Icc (-R) R) isClosed_Icc (by simp [hR])
    (k := R * (T - a)) (mul_nonneg hR (sub_nonneg.mpr haT)) hshort
    (hmap measurable_const (fun _ => by simpa using hR))
    (fun u hu huR => ⟨(measurable_quadraticAbsorptionMap hf hu a).indicator hS,
      fun p => abs_le.mp (hmap hu (fun q => abs_le.mpr (huR q)) p)⟩) (by
      intro u v hu hv huR hvR D hD p
      by_cases hp : p ∈ S
      · simp only [F, indicator_of_mem hp]
        have hD₀ := (abs_nonneg _).trans (hD p)
        exact (abs_quadraticAbsorptionMap_sub_le f hu hv hp.1.1
          (fun t ht y => abs_le.mpr (huR (t, y))) (fun t ht y => abs_le.mpr (hvR (t, y)))
          (fun t ht y => hD (t, y)) p.2).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sub_le_sub_right hp.1.2 a) hR) hD₀)
      · simpa [F, hp] using mul_nonneg (mul_nonneg hR (sub_nonneg.mpr haT))
          ((abs_nonneg _).trans (hD p)))
  refine ⟨u, hu, fun p => abs_le.mpr (huR p), ?_⟩
  intro p hp
  have hp' : p ∈ S := hp
  simpa only [F, indicator_of_mem hp'] using (congrFun hfix p).symm

end SBM

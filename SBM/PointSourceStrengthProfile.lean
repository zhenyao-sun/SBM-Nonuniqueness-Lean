import SBM.PointSourceBarrierMild
import SBM.KilledHeatBounds

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- Gaussian regularizations preserve the ordering of point-source
strengths. The ordered difference is a linear killed heat evolution. -/
theorem IsRegularizedPointSource.le_of_strength_le {q Q ε y : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε y u) (hv : IsRegularizedPointSource Q ε y v)
    (hq : 0 ≤ q) (hqQ : q ≤ Q) (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    u (s, x) ≤ v (s, x) := by
  have hQ := hq.trans hqQ
  let f : ℝ → ℝ := fun z => (Q - q) * heatKernel ε (z - y)
  let w : ℝ × ℝ → ℝ := fun p => v p - u p
  let c : ℝ × ℝ → ℝ := fun p => (v p + u p) / 2
  let U := q * heatKernel ε 0
  let V := Q * heatKernel ε 0
  let K := 1 + (U + V) / 2
  have hU₀ : 0 ≤ U := mul_nonneg hq (heatKernel_nonneg _ _)
  have hV₀ : 0 ≤ V := mul_nonneg hQ (heatKernel_nonneg _ _)
  have hK : 0 < K := by dsimp [K]; positivity
  have hk : Measurable (fun z : ℝ => heatKernel ε (z - y)) :=
    ((continuous_heatKernel hε).comp (show Continuous (fun z : ℝ => z - y) by fun_prop)).measurable
  have hf : Measurable f := hk.const_mul _
  have hw : Measurable w := hv.1.sub hu.1
  have hc : Measurable c := (hv.1.add hu.1).div_const _
  have hf₀ (z : ℝ) : 0 ≤ f z := mul_nonneg (sub_nonneg.mpr hqQ) (heatKernel_nonneg _ _)
  have hfB (z : ℝ) : |f z| ≤ (Q - q) * heatKernel ε 0 := by
    rw [abs_of_nonneg (hf₀ z)]
    exact mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hε _) (sub_nonneg.mpr hqQ)
  have hB (t : ℝ) (ht : t ∈ Icc 0 s) (z : ℝ) : |w (t, z)| ≤ U + V := by
    have h₁ := hu.uniform_bound hq hε ht.1 z
    have h₂ := hv.uniform_bound hQ hε ht.1 z
    rw [abs_le]
    constructor <;> dsimp only [w] <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hC (t : ℝ) (ht : t ∈ Ioo 0 s) (z : ℝ) : c (t, z) ∈ Icc 0 K := by
    have h₁ := hu.uniform_bound hq hε ht.1.le z
    have h₂ := hv.uniform_bound hQ hε ht.1.le z
    constructor <;> dsimp only [c, K] <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hEq (t : ℝ) (ht : t ∈ Icc 0 s) (z : ℝ) :
      w (t, z) = heatFlow f t z + heatDuhamel (fun p => -(c p * w p)) 0 t z := by
    have hsqU (r : ℝ) (hr : r ∈ Ioo 0 t) (x : ℝ) : |u (r, x) ^ 2| ≤ U ^ 2 := by
      have h := hu.uniform_bound hq hε hr.1.le x
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h.1 h.2 _
    have hsqV (r : ℝ) (hr : r ∈ Ioo 0 t) (x : ℝ) : |v (r, x) ^ 2| ≤ V ^ 2 := by
      have h := hv.uniform_bound hQ hε hr.1.le x
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h.1 h.2 _
    have hProd : (fun p => -(c p * w p)) = fun p => -(1 / 2 : ℝ) * (v p ^ 2 - u p ^ 2) := by
      funext p
      dsimp [c, w]
      ring
    dsimp only [w, f]
    rw [(hv.2 t ht.1 z).2.2, (hu.2 t ht.1 z).2.2, hProd, heatDuhamel_const_mul,
      heatDuhamel_sub_bounded (hv.1.pow_const 2) (hu.1.pow_const 2) hsqV hsqU]
    simp only [quadraticAbsorptionMap, sub_zero, heatFlow_const_mul]
    ring
  have h := mildHeat_killing_sandwich hf hf₀ hw hc hs hK hfB hB hC
    (fun t ht z => by simpa only [sub_zero] using hEq t ht z) s ⟨hs, le_rfl⟩ x
  exact sub_nonneg.mp ((mul_nonneg (Real.exp_pos _).le (heatFlow_nonneg_of_nonneg hf₀ _ _)).trans h.1)

/-- Ordering in the source strength passes to the point-source limit. -/
theorem IsPointSourceLimit.le_of_strength_le {q Q y : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hv : IsPointSourceLimit Q y v)
    (hq : 0 ≤ q) (hqQ : q ≤ Q) {s : ℝ} (hs : 0 < s) (x : ℝ) : u (s, x) ≤ v (s, x) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU using fun n : ℕ => exists_isRegularizedPointSource hq (hr n) y
  choose V hV using fun n : ℕ => exists_isRegularizedPointSource (hq.trans hqQ) (hr n) y
  exact le_of_tendsto_of_tendsto' (hu.tendsto_of_sequence hr hr₀ hU hs x)
    (hv.tendsto_of_sequence hr hr₀ hV hs x)
    (fun n => (hU n).le_of_strength_le (hV n) hq hqQ (hr n) hs.le x)

/-- A measurable time-one profile obtained by increasing the point-source
strength along the integers, with the uniform Gaussian envelope. -/
theorem exists_monotone_pointSourceProfile {d : ℝ} (hd : 0 < d) (hd₁ : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ V : ℕ → ℝ × ℝ → ℝ, ∃ F : ℝ → ℝ,
      (∀ n : ℕ, IsPointSourceLimit (n : ℝ) 0 (V n)) ∧ Measurable F ∧
        ∀ x, Monotone (fun n => V n (1, x)) ∧
          Tendsto (fun n => V n (1, x)) atTop (𝓝 (F x)) ∧
          0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x := by
  obtain ⟨C, hC, hbar⟩ := exists_pointSourceLimit_gaussianEnvelope hd hd₁
  choose V hV using fun n : ℕ => exists_isPointSourceLimit (Nat.cast_nonneg n) 0
  let F : ℝ → ℝ := fun x => ⨆ n : ℕ, V n (1, x)
  have hmono (x : ℝ) : Monotone (fun n => V n (1, x)) := by
    intro n m hnm
    exact (hV n).le_of_strength_le (hV m) (Nat.cast_nonneg n)
      (by exact_mod_cast hnm) zero_lt_one x
  have hb (n : ℕ) (x : ℝ) : V n (1, x) ≤ pointSourceGaussianBarrier C d 1 x :=
    hbar (Nat.cast_nonneg n) (hV n) 1 zero_lt_one x
  have hB (x : ℝ) : BddAbove (range (fun n => V n (1, x))) := by
    refine ⟨pointSourceGaussianBarrier C d 1 x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hb n x
  have hlim (x : ℝ) : Tendsto (fun n => V n (1, x)) atTop (𝓝 (F x)) :=
    tendsto_atTop_ciSup (hmono x) (hB x)
  have hm (n : ℕ) : Measurable (fun x => V n (1, x)) :=
    (hV n).1.comp (measurable_const.prodMk measurable_id)
  refine ⟨C, hC, V, F, hV, measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hlim), ?_⟩
  intro x
  exact ⟨hmono x, hlim x, ((hV 0).2.1 1 zero_lt_one x).1.trans (le_ciSup (hB x) 0),
    ciSup_le (fun n => hb n x)⟩

end SBM

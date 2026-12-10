import SBM.InfinitePointSourceRestart
import SBM.OrnsteinUhlenbeckCompactEndpointBounds
import SBM.HeatFlowInitialDerivative

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace SBM

/-- Uniform identification with every sufficiently strong finite source
uniquely determines the infinite-strength time-one profile. -/
theorem pointSourceProfile_unique_uniform {F G : ℝ → ℝ}
    (hF : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
      ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    (hG : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
      ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, G x - v (1, x) ∈ Icc 0 e) : F = G := by
  funext x
  apply eq_of_abs_sub_le_all
  intro e he
  obtain ⟨N, hN⟩ := hF e he
  obtain ⟨M, hM⟩ := hG e he
  obtain ⟨v, hv⟩ := exists_isPointSourceLimit (Nat.cast_nonneg (max N M)) 0
  have h₁ := hN (by exact_mod_cast le_max_left N M) hv x
  have h₂ := hM (by exact_mod_cast le_max_right N M) hv x
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

/-- A finite point source is bounded above by the actual scaled infinite
profile at every positive time. -/
theorem finitePointSource_le_infinite {F : ℝ → ℝ}
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    {q : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    {s : ℝ} (hs : 0 < s) (x : ℝ) : v (s, x) ≤ infinitePointSource F (s, x) := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hrsq : r ^ 2 = s := Real.sq_sqrt hs.le
  obtain ⟨w, hw⟩ := exists_isPointSourceLimit (mul_nonneg hq hr.le) 0
  have h := hv.parabolic_scale hw hq hr zero_lt_one (x / r)
  rw [mul_one, mul_div_cancel₀ _ hr.ne', hrsq] at h
  obtain ⟨N, hN⟩ := hconv 1 zero_lt_one
  let Q := max (q * r) (N : ℝ)
  obtain ⟨u, hu⟩ := exists_isPointSourceLimit (q := Q) ((mul_nonneg hq hr.le).trans (le_max_left _ _)) 0
  have hh := hw.le_of_strength_le hu (mul_nonneg hq hr.le) (le_max_left _ _) zero_lt_one (x / r)
  have hi := (hN (le_max_right _ _) hu (x / r)).1
  rw [infinitePointSource, le_div_iff₀ hs, mul_comm, h]
  exact hh.trans (sub_nonneg.mp hi)

private theorem measurable_infinitePointSource_of_continuous {F : ℝ → ℝ} (hF : Continuous F) :
    Measurable (infinitePointSource F) :=
  (hF.measurable.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst))).div
    measurable_fst

private theorem heatFlow_sub_for_finite_difference {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) (t x : ℝ) :
    heatFlow (fun y => f y - g y) t x = heatFlow f t x - heatFlow g t x := by
  have hneg : heatFlow (fun y => -g y) t x = -heatFlow g t x := by
    simpa only [neg_one_mul] using heatFlow_const_mul g (-1) t x
  simpa only [sub_eq_add_neg, hneg] using heatFlow_add_bounded hf hg.neg hM
    (fun y => by rw [abs_neg]; exact hN y) t x

/-- Subtract the finite-source and infinite-source restarted mild equations.
The difference has the exact time-dependent killing ((V^infty+V^q)/2). -/
theorem pointSource_difference_linear_mild {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    {q : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    {a s : ℝ} (ha : 0 < a) (has : a < s) (x : ℝ) :
    let U := infinitePointSource F
    let W := fun p => U p - v p
    let A := fun p => (U p + v p) / 2
    W (s, x) = heatFlow (fun y => W (a, y)) (s - a) x -
      heatDuhamel (fun p => A p * W p) a s x := by
  let U := infinitePointSource F
  let W := fun p => U p - v p
  let A := fun p => (U p + v p) / 2
  have hu : Measurable U := measurable_infinitePointSource_of_continuous hF
  obtain ⟨_, _, _, F', _, _, hconv', hrestart⟩ :=
    exists_pointSourceProfile_restart (d := 1 / 4) (by norm_num) (by norm_num)
  have hEq : F' = F := pointSourceProfile_unique_uniform hconv' hconv
  subst F'
  let M := B / a
  have hU (r : ℝ) (hr : a ≤ r) (y : ℝ) : U (r, y) ∈ Icc 0 M := by
    have hr₀ := ha.trans_le hr
    have hB := (hFB 0).1.trans (hFB 0).2
    exact ⟨div_nonneg (hFB _).1 hr₀.le,
      (div_le_div_of_nonneg_right (hFB _).2 hr₀.le).trans (div_le_div_of_nonneg_left hB ha hr)⟩
  have hV (r : ℝ) (hr : a ≤ r) (y : ℝ) : v (r, y) ∈ Icc 0 M := by
    have hr₀ := ha.trans_le hr
    exact ⟨(hv.2.1 r hr₀ y).1, (finitePointSource_le_infinite hconv hq hv hr₀ y).trans (hU r hr y).2⟩
  have hbU (r : ℝ) (hr : a ≤ r) (y : ℝ) : |U (r, y)| ≤ M := by
    rw [abs_of_nonneg (hU r hr y).1]; exact (hU r hr y).2
  have hbV (r : ℝ) (hr : a ≤ r) (y : ℝ) : |v (r, y)| ≤ M := by
    rw [abs_of_nonneg (hV r hr y).1]; exact (hV r hr y).2
  have hinit := heatFlow_sub_for_finite_difference
    (hu.comp (measurable_const.prodMk measurable_id)) (hv.1.comp (measurable_const.prodMk measurable_id))
    (hbU a le_rfl) (hbV a le_rfl) (s - a) x
  change heatFlow (fun y => U (a, y) - v (a, y)) (s - a) x =
    heatFlow (fun y => U (a, y)) (s - a) x - heatFlow (fun y => v (a, y)) (s - a) x at hinit
  have hsource := heatDuhamel_sub_bounded (a := a) (s := s) (hu.pow_const 2) (hv.1.pow_const 2)
    (M := M ^ 2) (N := M ^ 2)
    (fun r hr y => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (U (r, y))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbU r hr.1.le y) _)
    (fun r hr y => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (v (r, y))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbV r hr.1.le y) _) x
  have he : (fun p => A p * W p) = (fun p => (1 / 2 : ℝ) * (U p ^ 2 - v p ^ 2)) := by
    funext p
    dsimp [A, W]
    ring
  have h₁ := hrestart a ha s has x
  have h₂ := hv.restart hq ha has x
  change U (s, x) = quadraticAbsorptionMap (fun y => U (a, y)) U a s x at h₁
  simp only [quadraticAbsorptionMap] at h₁ h₂
  change U (s, x) - v (s, x) = heatFlow (fun y => U (a, y) - v (a, y)) (s - a) x -
    heatDuhamel (fun p => A p * W p) a s x
  rw [he, heatDuhamel_const_mul, hsource, hinit, h₁, h₂]
  ring

/-- On all sufficiently late slices the logarithmic-time killing in the
finite/infinite difference lies between (F-arepsilon) and (F). -/
theorem pointSource_difference_scaled_killing_bounds {F : ℝ → ℝ}
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ {q : ℝ}, 0 ≤ q →
      ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {s : ℝ}, 0 < s → (N : ℝ) ≤ q * Real.sqrt s → ∀ x,
          s * ((infinitePointSource F (s, Real.sqrt s * x) + v (s, Real.sqrt s * x)) / 2)
            ∈ Icc (F x - e) (F x) := by
  obtain ⟨N, hN⟩ := hconv e he
  refine ⟨N, fun {q} hq {v} hv {s} hs hqs x => ?_⟩
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  obtain ⟨w, hw⟩ := exists_isPointSourceLimit (mul_nonneg hq hr.le) 0
  have hscale := hv.parabolic_scale hw hq hr zero_lt_one x
  rw [mul_one, show r ^ 2 = s from Real.sq_sqrt hs.le] at hscale
  have hU : s * infinitePointSource F (s, r * x) = F x := by
    change s * (F (r * x / r) / s) = _
    rw [mul_div_cancel_left₀ _ hr.ne']
    field_simp
  have h := hN hqs hw x
  change s * ((infinitePointSource F (s, r * x) + v (s, r * x)) / 2) ∈ Icc (F x - e) (F x)
  rw [← mul_div_assoc, mul_add, hU, hscale]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The relative density of the finite/infinite difference is in Gaussian
L² at every positive starting time. -/
theorem memLp_pointSource_difference_relative {F : ℝ → ℝ} (hF : Continuous F)
    {B d : ℝ} (hd : 1 / 4 < d)
    (hbar : ∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier B d 1 x)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    {q : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    {s : ℝ} (hs : 0 < s) :
    MemLp (fun x => (Real.sqrt s *
      (infinitePointSource F (s, Real.sqrt s * x) - v (s, Real.sqrt s * x))) /
      heatKernel 1 x) 2 pointSourceStandardGaussian := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have harg : Measurable (fun x : ℝ => (s, r * x)) := by fun_prop
  have hU := measurable_infinitePointSource_of_continuous hF
  have hi := (memLp_relativeProfile_of_gaussianBarrier hF.measurable hd hbar).const_mul (r / s)
  refine hi.mono'
    ((((hU.comp harg).sub (hv.1.comp harg)).const_mul r).div
      (continuous_heatKernel zero_lt_one).measurable).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  change ‖(r * (infinitePointSource F (s, r * x) - v (s, r * x))) / heatKernel 1 x‖ ≤
    (r / s) * (F x / heatKernel 1 x)
  have h₀ := sub_nonneg.mpr (finitePointSource_le_infinite hconv hq hv hs (r * x))
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hr.le h₀) (heatKernel_nonneg _ _))]
  have hu : infinitePointSource F (s, r * x) = F x / s := by
    change F (r * x / r) / s = _
    rw [mul_div_cancel_left₀ _ hr.ne']
  calc
    _ ≤ (r * infinitePointSource F (s, r * x)) / heatKernel 1 x :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ (hv.2.1 s hs _).1) hr.le) (heatKernel_nonneg _ _)
    _ = _ := by rw [hu]; ring

end SBM

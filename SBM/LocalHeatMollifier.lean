import SBM.SpatialLocalHeatConvolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Convolution

namespace SBM

/-- Compactly supported spatial mollifiers on a countable sequence of scales. -/
noncomputable def localHeatBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  ⟨r / 2, r, by positivity, by linarith⟩

noncomputable def localHeatMollifier (n : ℕ) : ℝ → ℝ :=
  (localHeatBump n).normed volume

theorem localHeatMollifier_contDiff (n : ℕ) : ContDiff ℝ 2 (localHeatMollifier n) :=
  (localHeatBump n).contDiff_normed

theorem localHeatMollifier_compact (n : ℕ) : HasCompactSupport (localHeatMollifier n) :=
  (localHeatBump n).hasCompactSupport_normed

theorem tendsto_localHeatBump_radius :
    Tendsto (fun n => (localHeatBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Translate and reflect a mollifier to test a spatial convolution at a center. -/
noncomputable def localHeatTest (n : ℕ) (x : ℝ) : ℝ → ℝ :=
  fun y => localHeatMollifier n (x - y)

theorem localHeatTest_contDiff (n : ℕ) (x : ℝ) : ContDiff ℝ 2 (localHeatTest n x) :=
  (localHeatMollifier_contDiff n).comp (contDiff_const.sub contDiff_id)

theorem localHeatTest_tsupport (n : ℕ) (x : ℝ) :
    tsupport (localHeatTest n x) ⊆ closedBall x (localHeatBump n).rOut := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have h : x - y ∈ Function.support (localHeatMollifier n) := hy
  rw [localHeatMollifier, (localHeatBump n).support_normed_eq] at h
  rw [mem_ball, Real.dist_eq, sub_zero] at h
  rw [mem_closedBall, Real.dist_eq, abs_sub_comm]
  exact h.le

theorem localHeatTest_compact (n : ℕ) (x : ℝ) : HasCompactSupport (localHeatTest n x) :=
  (isCompact_closedBall x (localHeatBump n).rOut).of_isClosed_subset isClosed_closure (localHeatTest_tsupport n x)

theorem localHeatTest_second (n : ℕ) (x y : ℝ) :
    deriv (deriv (localHeatTest n x)) y = deriv (deriv (localHeatMollifier n)) (x - y) := by
  let ψ := deriv (localHeatMollifier n)
  have hψ : Differentiable ℝ ψ :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp (localHeatMollifier_contDiff n)).2.2).1
  have h₁ (y : ℝ) : deriv (localHeatTest n x) y = -ψ (x - y) := by
    have h := (((localHeatMollifier_contDiff n).differentiable (by decide) (x - y)).hasDerivAt.comp
      y ((hasDerivAt_id y).const_sub x)).deriv
    simpa [localHeatTest, ψ] using h
  rw [funext h₁]
  have h := ((hψ (x - y)).hasDerivAt.comp y ((hasDerivAt_id y).const_sub x)).neg.deriv
  simpa [ψ] using h

/-- Normalization preserves uniform spatial approximation on any slab
where the field oscillates by at most ε within the mollifier's radius. -/
theorem abs_spatialTestConvolution_mollifier_sub_le {u : ℝ → ℝ → ℝ}
    (n : ℕ) {t x ε : ℝ} (hu : Continuous (u t))
    (h : ∀ y ∈ ball x (localHeatBump n).rOut, |u t y - u t x| ≤ ε) :
    |spatialTestConvolution u (localHeatMollifier n) t x - u t x| ≤ ε := by
  rw [spatialTestConvolution_eq_shift u (localHeatMollifier_contDiff n).continuous hu]
  simpa only [Real.dist_eq, localHeatMollifier, convolution, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul] using (localHeatBump n).dist_normed_convolution_le
    (μ := (volume : Measure ℝ)) hu.aestronglyMeasurable
    (fun y hy => by simpa only [Real.dist_eq] using h y hy)

end SBM

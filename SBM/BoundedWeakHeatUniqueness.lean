import SBM.HeatMaximumPrinciple
import SBM.SpatialTestConvolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SBM

private theorem compactSupport_translate_reflect {θ : ℝ → ℝ} (hs : HasCompactSupport θ) (x : ℝ) :
    HasCompactSupport (fun y => θ (x - y)) := by
  obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall (0 : ℝ)
  refine HasCompactSupport.intro (K := Icc (x - r) (x + r)) isCompact_Icc ?_
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hh := hr h
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hh
  exact hy ⟨by linarith [hh.2], by linarith [hh.1]⟩

/-- Bounded continuous solutions to the compactly tested deterministic
heat equation with zero initial data vanish. Spatial mollification
reduces the claim to the classical maximum principle. -/
theorem bounded_weakHeat_eq_zero
    (u : ℝ → ℝ → ℝ) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hCont : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hBound : ∀ t x, |u t x| ≤ M)
    (hInit : ∀ x, u 0 x = 0)
    (hWeak : ∀ t ∈ Icc 0 T, ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x, φ x * u t x) = (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, deriv (deriv φ) x * u r x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = 0 := by
  have hMollifier {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ) :
      ∀ t ∈ Icc 0 T, ∀ x, spatialTestConvolution u θ t x = 0 := by
    let ψ := deriv θ
    let ξ := deriv ψ
    have hψ : Continuous ψ := by
      simpa only [ψ, iteratedDeriv_succ, iteratedDeriv_zero] using hθ.continuous_iteratedDeriv 1 (by decide)
    have hξ : Continuous ξ := by
      simpa only [ξ, ψ, iteratedDeriv_succ, iteratedDeriv_zero] using hθ.continuous_iteratedDeriv 2 le_rfl
    have hψd : Differentiable ℝ ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hθ).2.2).1
    have hθd : Differentiable ℝ θ := hθ.differentiable (by decide)
    have hi := hθ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
    have hξi := hξ.integrable_of_hasCompactSupport (μ := volume) hc.deriv.deriv
    have hu (t : ℝ) : Continuous (u t) := hCont.comp (continuous_const.prodMk continuous_id)
    let v := spatialTestConvolution u θ
    have h₁ (t x : ℝ) : HasDerivAt (v t) (spatialTestConvolution u ψ t x) x :=
      hasDerivAt_spatialTestConvolution (hu t) (hBound t) hθ.continuous hψ
        (fun x => (hθd x).hasDerivAt) hc hc.deriv x
    have h₂ (t x : ℝ) : HasDerivAt (spatialTestConvolution u ψ t) (spatialTestConvolution u ξ t x) x :=
      hasDerivAt_spatialTestConvolution (hu t) (hBound t) hψ hξ
        (fun x => (hψd x).hasDerivAt) hc.deriv hc.deriv.deriv x
    have hDeriv (t : ℝ) : deriv (v t) = spatialTestConvolution u ψ t :=
      funext fun x => (h₁ t x).deriv
    have hDeriv₂ (t x : ℝ) : deriv (deriv (v t)) x = spatialTestConvolution u ξ t x := by
      rw [hDeriv]
      exact (h₂ t x).deriv
    have hTInt (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
        v t x = (1 / 2 : ℝ) * ∫ r in 0..t, spatialTestConvolution u ξ r x := by
      let φ (y : ℝ) := θ (x - y)
      have hφ : ContDiff ℝ 2 φ := hθ.comp (contDiff_const.sub contDiff_id)
      have hφc := compactSupport_translate_reflect hc x
      have dφ (y : ℝ) : deriv φ y = -ψ (x - y) := by
        have hh := (hθd (x - y)).hasDerivAt.comp y ((hasDerivAt_id y).const_sub x)
        convert hh.deriv using 1; simp [ψ]
      have ddφ (y : ℝ) : deriv (deriv φ) y = ξ (x - y) := by
        rw [funext dφ]
        have hh := (hψd (x - y)).hasDerivAt.comp y ((hasDerivAt_id y).const_sub x)
        convert hh.neg.deriv using 1; simp [ξ]
      have h := hWeak t ht φ hφ hφc
      simp only [ddφ] at h
      exact h
    let B := (∫ y, |θ y|) * M
    have hB : 0 ≤ B := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hM
    apply bounded_classicalHeat_eq_zero v hT hB
    · exact (continuous_spatialTestConvolution hCont hθ.continuous hi hBound).continuousOn
    · intro t ht
      refine ⟨fun x => (h₁ t x).differentiableAt, ?_⟩
      rw [hDeriv]
      exact fun x => (h₂ t x).differentiableAt
    · intro t ht x
      have hs : Continuous (fun r => spatialTestConvolution u ξ r x) :=
        (continuous_spatialTestConvolution hCont hξ hξi hBound).comp (continuous_id.prodMk continuous_const)
      have hd := (intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 t)
        hs.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt).const_mul (1 / 2 : ℝ)
      rw [hDeriv₂]
      have hD := hd.hasDerivWithinAt.congr (fun r hr => hTInt r hr x) (hTInt t ⟨ht.1.le, ht.2⟩ x)
      convert hD using 1
      ring
    · exact fun t _ x => abs_spatialTestConvolution_le hθ.continuous hi (hu t) (hBound t)
    · intro x
      simp [v, spatialTestConvolution, hInit]
  have hzero (t : ℝ) (ht : t ∈ Icc 0 T) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
      (∫ y, φ y * u t y) = 0 := by
    let θ (y : ℝ) := φ (0 - y)
    have hθ : ContDiff ℝ 2 θ := hφ.comp (contDiff_const.sub contDiff_id)
    have h := hMollifier hθ (compactSupport_translate_reflect hc 0) t ht 0
    simpa [spatialTestConvolution, θ] using h
  intro t ht x
  by_contra hn
  let e : ℝ := if 0 < u t x then 1 else -1
  have he : 0 < e * u t x := by
    rcases lt_or_gt_of_ne hn with h | h <;> simp [e, h, not_lt_of_ge h.le]
  have hcx : Continuous (fun y => e * u t y) :=
    continuous_const.mul (hCont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (hcx.continuousAt.eventually (lt_mem_nhds he))
  let bump : ContDiffBump x := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hb : ContDiff ℝ 2 (bump : ℝ → ℝ) := bump.contDiff
  have hbf : Continuous (fun y => bump y * (e * u t y)) := hb.continuous.mul hcx
  have hbfc : HasCompactSupport (fun y => bump y * (e * u t y)) :=
    bump.hasCompactSupport.mul_right
  have hnb (y : ℝ) : 0 ≤ bump y * (e * u t y) := by
    by_cases hy : y ∈ Metric.ball x δ
    · exact mul_nonneg (bump.nonneg' y) (le_of_lt (hs hy))
    · simp [bump.zero_of_le_dist (by simpa only [Metric.mem_ball, not_lt] using hy : δ ≤ dist y x)]
  have hbₓ : bump x = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hnz : bump x * (e * u t x) ≠ 0 := by rw [hbₓ, one_mul]; exact he.ne'
  have hpos := hbf.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) hbfc hnb hnz
  have hEq : (fun y => bump y * (e * u t y)) = fun y => e * (bump y * u t y) := by
    funext y
    ring
  rw [hEq, integral_const_mul, hzero t ht bump hb bump.hasCompactSupport, mul_zero] at hpos
  exact (lt_irrefl _) hpos

end SBM

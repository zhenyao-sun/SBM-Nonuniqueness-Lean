import SBM.HeatMaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set

namespace SBM

/-- A tempered continuous field with nonpositive initial data stays
nonpositive if on every compact rectangle it admits uniform spatial
regularizations that solve the heat equation at the original field's
strictly positive values away from zero. -/
theorem tempered_nonpos_of_local_heat_approximations (u : ℝ → ℝ → ℝ)
    (hInit : ∀ x, u 0 x ≤ 0)
    (hGrowth : ∀ T ≥ 0, ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x,
      u t x ≤ M * Real.exp (|x| / 2))
    (hApprox : ∀ T R ε : ℝ, 0 ≤ T → 0 ≤ R → 0 < ε →
      ∃ v : ℝ → ℝ → ℝ,
        ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc 0 T ×ˢ Icc (-R) R) ∧
        (∀ t ∈ Icc 0 T, Differentiable ℝ (v t) ∧ Differentiable ℝ (deriv (v t))) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-R) R, |v t x - u t x| ≤ ε) ∧
        ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-R) R, ε < u t x →
          HasDerivWithinAt (fun s => v s x) (deriv (deriv (v t)) x / 2) (Icc 0 T) t) :
    ∀ t ≥ 0, ∀ x, u t x ≤ 0 := by
  intro T hT x
  by_contra hn
  have hpos : 0 < u T x := lt_of_not_ge hn
  let q (t y : ℝ) := Real.exp t * (1 + Real.exp y + Real.exp (-y))
  have hqPos (t y : ℝ) : 0 < q t y := by dsimp [q]; positivity
  have hqTwo (t y : ℝ) (ht : 0 ≤ t) : 2 ≤ q t y := by
    have h1 : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
    have h2 : 1 ≤ Real.exp y + Real.exp (-y) := by
      rcases le_total 0 y with hy | hy
      · linarith [Real.one_le_exp_iff.mpr hy, Real.exp_pos (-y)]
      · linarith [Real.one_le_exp_iff.mpr (neg_nonneg.mpr hy), Real.exp_pos y]
    exact (show 2 ≤ 1 + Real.exp y + Real.exp (-y) by linarith).trans
      (le_mul_of_one_le_left (by positivity) h1)
  let ε := u T x / (2 * (q T x + 1))
  have hε : 0 < ε := div_pos hpos (by linarith [hqPos T x])
  have hεEq : ε * (q T x + 1) = u T x / 2 := by
    dsimp [ε]
    field_simp [show q T x + 1 ≠ 0 by linarith [hqPos T x]]
  obtain ⟨M, hM, hu⟩ := hGrowth T hT
  let R := max |x| (2 * (M / ε + 2))
  have hR : 0 ≤ R := (abs_nonneg x).trans (le_max_left _ _)
  have hx : x ∈ Icc (-R) R := abs_le.mp (le_max_left _ _)
  have hRExp : M + ε ≤ ε * Real.exp (R / 2) := by
    have h₁ : M / ε + 2 ≤ R / 2 := by linarith [le_max_right |x| (2 * (M / ε + 2))]
    have h₂ := mul_le_mul_of_nonneg_left
      (h₁.trans (show R / 2 ≤ Real.exp (R / 2) by linarith [Real.add_one_le_exp (R / 2)])) hε.le
    rw [mul_add, mul_comm ε (M / ε), div_mul_cancel₀ _ hε.ne'] at h₂
    linarith
  have hSide (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ) (hy : |y| = R) :
      u t y + ε ≤ ε * q t y := by
    have hq : Real.exp R ≤ q t y := by
      rw [← hy]
      calc
        Real.exp |y| ≤ 1 + Real.exp y + Real.exp (-y) := by
          rcases le_total 0 y with hy' | hy'
          · rw [abs_of_nonneg hy']
            linarith [Real.exp_pos (-y)]
          · rw [abs_of_nonpos hy']
            linarith [Real.exp_pos y]
        _ ≤ q t y := le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr ht.1)
    have hexp : 1 ≤ Real.exp (R / 2) := Real.one_le_exp_iff.mpr (by positivity)
    calc
      u t y + ε ≤ (M + ε) * Real.exp (R / 2) := by
        have h := hu t ht y
        rw [hy] at h
        linarith [mul_le_mul_of_nonneg_left hexp hε.le]
      _ ≤ (ε * Real.exp (R / 2)) * Real.exp (R / 2) :=
        mul_le_mul_of_nonneg_right hRExp (Real.exp_nonneg _)
      _ = ε * Real.exp R := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      _ ≤ ε * q t y := mul_le_mul_of_nonneg_left hq hε.le
  obtain ⟨v, hvC, hvSpace, hvClose, hvTime⟩ := hApprox T R ε hT hR hε
  let z (t y : ℝ) := v t y - ε * q t y
  have hC : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2) (Icc 0 T ×ˢ Icc (-R) R) :=
    hvC.sub ((show Continuous (fun p : ℝ × ℝ => ε * q p.1 p.2) from by
      dsimp [q]; fun_prop).continuousOn)
  have hS (t y : ℝ) : HasDerivAt (fun y => ε * q t y)
      ((ε * Real.exp t) * (Real.exp y - Real.exp (-y))) y := by
    have hd := ((((hasDerivAt_id y).exp).const_add 1).add ((hasDerivAt_id y).neg.exp)).const_mul
      (ε * Real.exp t)
    convert hd using 1
    · funext x
      simp only [q, Pi.add_apply, Pi.neg_apply, id_eq]
      ring
    · simp only [id_eq, Pi.neg_apply]
      ring
  have hSS (t y : ℝ) : HasDerivAt
      (fun y => (ε * Real.exp t) * (Real.exp y - Real.exp (-y)))
      ((ε * Real.exp t) * (Real.exp y + Real.exp (-y))) y := by
    have hd := (((hasDerivAt_id y).exp).sub ((hasDerivAt_id y).neg.exp)).const_mul
      (ε * Real.exp t)
    convert hd using 1; simp
  have hZSpace (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ) :=
    (((hvSpace t ht).1 y).hasDerivAt.sub (hS t y))
  have hZTime (t : ℝ) (ht : t ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioo (-R) R)
      (hz : 0 < z t y) :
      ∃ d, HasDerivWithinAt (fun s => z s y) d (Icc 0 T) t ∧
        d < deriv (deriv (z t)) y / 2 := by
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have hClose := (abs_le.mp (hvClose t ht' y (Ioo_subset_Icc_self hy))).2
    have huPos : ε < u t y := by
      have hTwo := mul_le_mul_of_nonneg_left (hqTwo t y ht.1.le) hε.le
      change 0 < v t y - ε * q t y at hz
      linarith
    have hBarrierTime : HasDerivAt (fun t => ε * q t y) (ε * q t y) t := by
      have hd := ((hasDerivAt_id t).exp.mul_const (1 + Real.exp y + Real.exp (-y))).const_mul ε
      simpa [q] using hd
    refine ⟨_, (hvTime t ht y hy huPos).sub hBarrierTime.hasDerivWithinAt, ?_⟩
    have he : deriv (z t) = fun x => deriv (v t) x -
        (ε * Real.exp t) * (Real.exp x - Real.exp (-x)) :=
      funext fun x => (hZSpace t ht' x).deriv
    rw [he]
    have hDeriv : deriv (fun x => deriv (v t) x -
        (ε * Real.exp t) * (Real.exp x - Real.exp (-x))) y =
        deriv (deriv (v t)) y - (ε * Real.exp t) * (Real.exp y + Real.exp (-y)) := by
      exact ((((hvSpace t ht').2 y).hasDerivAt).sub (hSS t y)).deriv
    rw [hDeriv]
    dsimp [q]
    nlinarith [mul_pos hε (Real.exp_pos t), mul_pos (mul_pos hε (Real.exp_pos t)) (Real.exp_pos y),
      mul_pos (mul_pos hε (Real.exp_pos t)) (Real.exp_pos (-y))]
  have hInitZ (y : ℝ) (hy : y ∈ Icc (-R) R) : z 0 y ≤ 0 := by
    have hClose := (abs_le.mp (hvClose 0 ⟨le_rfl, hT⟩ y hy)).2
    have hTwo := mul_le_mul_of_nonneg_left (hqTwo 0 y le_rfl) hε.le
    dsimp [z]
    linarith [hInit y]
  have hSideZ (t : ℝ) (ht : t ∈ Icc 0 T) : z t (-R) ≤ 0 ∧ z t R ≤ 0 := by
    have hLeft := (abs_le.mp (hvClose t ht (-R) ⟨le_rfl, by linarith⟩)).2
    have hRight := (abs_le.mp (hvClose t ht R ⟨by linarith, le_rfl⟩)).2
    refine ⟨?_, ?_⟩
    · dsimp [z]; linarith [hSide t ht (-R) (by simp [abs_of_nonneg hR])]
    · dsimp [z]; linarith [hSide t ht R (abs_of_nonneg hR)]
  have hNonpos := heatSubsolution_nonpos_on_rectangle_of_pos z hT hR hC
    (fun t ht y => (hZSpace t ht y).differentiableAt) hZTime hInitZ hSideZ T ⟨hT, le_rfl⟩ x hx
  have hClose := (abs_le.mp (hvClose T ⟨hT, le_rfl⟩ x hx)).1
  dsimp [z] at hNonpos
  linarith

end SBM

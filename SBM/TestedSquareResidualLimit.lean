import SBM.TestedSourceResidual

open MeasureTheory Set Filter Topology

namespace SBM

/-- Removing the vanishing source and a convergent square compensator
preserves bounded tested increments of the prelimit square martingales. -/
theorem tendsto_testedSquareIncrement_of_residual
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {G : ∀ n, Ω n → ℝ} {L R C D : ∀ n, ℝ → Ω n → ℝ} {b s t K : ℝ}
    (hb : 0 ≤ b) (hG : ∀ n, AEStronglyMeasurable (G n) (P n))
    (hBound : ∀ n, ∀ᵐ ω ∂P n, |G n ω| ≤ b)
    (hL : ∀ n u, u ∈ ({s, t} : Set ℝ) → MemLp (L n u) 2 (P n))
    (hR : ∀ n u, u ∈ ({s, t} : Set ℝ) → MemLp (R n u) 2 (P n))
    (hC : ∀ n u, u ∈ ({s, t} : Set ℝ) → Integrable (C n u) (P n))
    (hD : ∀ n u, u ∈ ({s, t} : Set ℝ) → Integrable (D n u) (P n))
    (hLK : ∀ n u, u ∈ ({s, t} : Set ℝ) → testedL2Norm (P n) (L n u) ≤ K)
    (hR0 : ∀ u ∈ ({s, t} : Set ℝ),
      Tendsto (fun n => testedL2Norm (P n) (R n u)) atTop (𝓝 0))
    (hCD : ∀ u ∈ ({s, t} : Set ℝ),
      Tendsto (fun n => ∫ ω, |C n u ω - D n u ω| ∂P n) atTop (𝓝 0))
    (hExact : ∀ n, testedIncrementExpectation (P n) (G n) s t
      (testedCompensatedProduct (L n - R n) (L n - R n) (D n)) = 0) :
    Tendsto (fun n => testedIncrementExpectation (P n) (G n) s t
      (testedCompensatedProduct (L n) (L n) (C n))) atTop (𝓝 0) := by
  have hs : s ∈ ({s, t} : Set ℝ) := by simp
  have ht : t ∈ ({s, t} : Set ℝ) := by simp
  let Err (n : ℕ) (u : ℝ) := testedL2Norm (P n) (R n u)
  have hT : Tendsto (fun n => b * (Err n t * (2 * K + Err n t) +
      Err n s * (2 * K + Err n s)) +
      b * ((∫ ω, |C n t ω - D n t ω| ∂P n) + ∫ ω, |C n s ω - D n s ω| ∂P n))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      (((hR0 t ht).mul ((hR0 t ht).const_add (2 * K))).add
        ((hR0 s hs).mul ((hR0 s hs).const_add (2 * K)))).const_mul b |>.add
        (((hCD t ht).add (hCD s hs)).const_mul b)
  refine squeeze_zero_norm ?_ hT
  intro n
  let X (u : ℝ) := testedCompensatedProduct (L n) (L n) (C n) u
  let Y (u : ℝ) := testedCompensatedProduct (L n) (L n) (D n) u
  have hS := abs_testedIncrementExpectation_sub_residual_square (hG n) hb (hBound n)
    (hL n) (hR n) (hD n)
  rw [hExact n, sub_zero] at hS
  have hS' := hS.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (hLK n t ht) (by norm_num)) _)
      ENNReal.toReal_nonneg)
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (hLK n s hs) (by norm_num)) _)
      ENNReal.toReal_nonneg)) hb)
  have hI (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
      Integrable (fun ω => G n ω * (X u ω - Y u ω)) (P n) := by
    have hE : X u - Y u = D n u - C n u := by
      funext ω
      simp only [X, Y, testedCompensatedProduct, Pi.sub_apply]
      ring
    change Integrable (G n * (X u - Y u)) (P n)
    rw [hE]
    exact ((hD n u hu).sub (hC n u hu)).bdd_mul' (hG n) (by
      simpa only [Real.norm_eq_abs] using hBound n)
  have hX (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : Integrable (fun ω => G n ω * X u ω) (P n) :=
    (((hL n u hu).integrable_mul (hL n u hu)).sub (hC n u hu)).bdd_mul' (hG n) (by
      simpa only [Real.norm_eq_abs] using hBound n)
  have hY (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : Integrable (fun ω => G n ω * Y u ω) (P n) :=
    (((hL n u hu).integrable_mul (hL n u hu)).sub (hD n u hu)).bdd_mul' (hG n) (by
      simpa only [Real.norm_eq_abs] using hBound n)
  have hDiff : testedIncrementExpectation (P n) (G n) s t X -
      testedIncrementExpectation (P n) (G n) s t Y =
      (∫ ω, G n ω * (X t ω - Y t ω) ∂P n) - ∫ ω, G n ω * (X s ω - Y s ω) ∂P n := by
    unfold testedIncrementExpectation
    simp only [mul_sub]
    rw [integral_sub (hX t ht) (hX s hs), integral_sub (hY t ht) (hY s hs),
      integral_sub (hX t ht) (hY t ht), integral_sub (hX s hs) (hY s hs)]
    ring
  have hErr (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
      |∫ ω, G n ω * (X u ω - Y u ω) ∂P n| ≤ b * ∫ ω, |C n u ω - D n u ω| ∂P n := by
    have hE (ω : Ω n) : |X u ω - Y u ω| = |C n u ω - D n u ω| := by
      simpa only [abs_neg] using
        congrArg abs (show X u ω - Y u ω = -(C n u ω - D n u ω) by
          unfold X Y testedCompensatedProduct
          ring)
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (((hC n u hu).sub (hD n u hu)).abs.const_mul b)
      (by filter_upwards [hBound n] with ω hω
          rw [Real.norm_eq_abs, abs_mul, hE]
          exact mul_le_mul_of_nonneg_right hω (abs_nonneg _))
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |testedIncrementExpectation (P n) (G n) s t X -
          testedIncrementExpectation (P n) (G n) s t Y| +
        |testedIncrementExpectation (P n) (G n) s t Y| := by
      have hh := abs_add_le (testedIncrementExpectation (P n) (G n) s t X -
        testedIncrementExpectation (P n) (G n) s t Y) (testedIncrementExpectation (P n) (G n) s t Y)
      rwa [sub_add_cancel] at hh
    _ ≤ _ := by
      rw [hDiff]
      have hTri (x y : ℝ) : |x - y| ≤ |x| + |y| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le x y
      have hE := (hTri _ _).trans (add_le_add (hErr t ht) (hErr s hs))
      rw [← mul_add] at hE
      exact (add_le_add hE hS').trans_eq (add_comm _ _)

end SBM

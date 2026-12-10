import SBM.ReplayTestedLimit

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

section Preorder

variable {Ω ι : Type} [m : MeasurableSpace Ω] [Preorder ι]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ι m}

private theorem integral_mul_martingale_equate {X : ι → Ω → ℝ}
    (hX : Martingale X F P) {s t : ι} (hst : s ≤ t)
    {g : Ω → ℝ} (hg : Measurable[F s] g)
    (ht : Integrable (g * X t) P) :
    (∫ ω, g ω * X t ω ∂P) = ∫ ω, g ω * X s ω ∂P := by
  calc
    _ = ∫ ω, P[g * X t | F s] ω ∂P := (integral_condExp (F.le s)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg.stronglyMeasurable ht (hX.integrable t),
        hX.condExp_ae_eq hst] with ω hω hx
      simp only [hω, Pi.mul_apply, hx]

/-- The joint martingale and cross-compensator identities determine
the expected pairing with every earlier predictable noise increment. -/
theorem integral_indicator_mul_testedCrossIncrement
    {X B C : ι → Ω → ℝ} (hX : Martingale X F P)
    (hCross : Martingale (fun t ω => X t ω * B t ω - C t ω) F P)
    {a b t : ι} (hab : a ≤ b) (hbt : b ≤ t) {A : Set Ω} (hA : MeasurableSet[F a] A)
    (hXm : ∀ r, MemLp (X r) 2 P) (hBa : MemLp (B a) 2 P) (hBb : MemLp (B b) 2 P)
    (hBam : Measurable[F a] (B a)) (hBbm : Measurable[F b] (B b))
    (hCa : Integrable (C a) P) (hCb : Integrable (C b) P) :
    (∫ ω in A, X t ω * (B b ω - B a ω) ∂P) = ∫ ω in A, C b ω - C a ω ∂P := by
  have hA0 := F.le a A hA
  let g : Ω → ℝ := A.indicator (fun _ => 1)
  have hg : Measurable[F a] g := measurable_const.indicator hA
  have hg₁ (ω : Ω) : ‖g ω‖ ≤ 1 := by
    by_cases hω : ω ∈ A <;> simp [g, hω]
  have hXa : Integrable (A.indicator (B a) * X t) P := by
    have hi : Integrable (fun ω => B a ω * X t ω) P := hBa.integrable_mul (hXm t)
    convert hi.indicator hA0 using 1
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hXb : Integrable (A.indicator (B b) * X t) P := by
    have hi : Integrable (fun ω => B b ω * X t ω) P := hBb.integrable_mul (hXm t)
    convert hi.indicator hA0 using 1
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hea := integral_mul_martingale_equate hX (hab.trans hbt) (hBam.indicator hA) hXa
  have heb := integral_mul_martingale_equate hX hbt (hBbm.indicator (F.mono hab _ hA)) hXb
  have heCross := integral_mul_martingale_increment hCross hab hg hg₁
  have hShift (u v : ι) (ω : Ω) :
      A.indicator (B v) ω * X u ω = A.indicator (fun q => X u q * B v q) ω := by
    by_cases hω : ω ∈ A <;> simp [hω, mul_comm]
  simp_rw [hShift, integral_indicator hA0] at hea heb
  have hTest (ω : Ω) : g ω * ((X b ω * B b ω - C b ω) - (X a ω * B a ω - C a ω)) =
      A.indicator (fun q => (X b q * B b q - C b q) - (X a q * B a q - C a q)) ω := by
    by_cases hω : ω ∈ A <;> simp [g, hω]
  simp_rw [hTest, integral_indicator hA0] at heCross
  have hPa (u : ι) : IntegrableOn (fun ω => X u ω * B a ω) A P := (hXm u).integrable_mul hBa |>.integrableOn
  have hPb (u : ι) : IntegrableOn (fun ω => X u ω * B b ω) A P := (hXm u).integrable_mul hBb |>.integrableOn
  have hCompB : IntegrableOn (fun ω => X b ω * B b ω - C b ω) A P := (hPb b).sub hCb.integrableOn
  have hCompA : IntegrableOn (fun ω => X a ω * B a ω - C a ω) A P := (hPa a).sub hCa.integrableOn
  rw [integral_sub hCompB hCompA,
    integral_sub (hPb b) hCb.integrableOn, integral_sub (hPa a) hCa.integrableOn] at heCross
  simp_rw [mul_sub]
  rw [integral_sub (hPb t) (hPa t), hea, heb, integral_sub hCb.integrableOn hCa.integrableOn]
  linarith

end Preorder

variable {Ω ι : Type} [m : MeasurableSpace Ω] [LinearOrder ι]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ι m}

/-- When one factor is evaluated at a fixed time, the cross pairing
uses the compensator only up to that time, even for an interval extending
past it. The remaining increment has zero pairing by the noise martingale law. -/
theorem integral_indicator_mul_testedCrossIncrement_clipped
    {X B C : ι → Ω → ℝ} (hX : Martingale X F P) (hB : Martingale B F P)
    (hCross : Martingale (fun t ω => X t ω * B t ω - C t ω) F P)
    {a b t : ι} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[F a] A)
    (hXm : ∀ r, MemLp (X r) 2 P) (hBm : ∀ r, MemLp (B r) 2 P)
    (hCa : ∀ r, Integrable (C r) P) :
    (∫ ω in A, X t ω * (B b ω - B a ω) ∂P) =
      ∫ ω in A, C (min b t) ω - C (min a t) ω ∂P := by
  have hA0 := F.le a A hA
  have hShift (u v : ι) (hu : a ≤ u) (ht : t ≤ u) (huv : u ≤ v) :
      (∫ ω in A, X t ω * B v ω ∂P) = ∫ ω in A, X t ω * B u ω ∂P := by
    have hG := ((hX.1 t).measurable.mono (F.mono ht) le_rfl).indicator (F.mono hu A hA)
    have hI : Integrable (A.indicator (X t) * B v) P := ((hXm t).indicator hA0).integrable_mul (hBm v)
    have hEq := integral_mul_martingale_equate hB huv hG hI
    have he (r : ι) (ω : Ω) :
        A.indicator (X t) ω * B r ω = A.indicator (fun q => X t q * B r q) ω := by
      by_cases hω : ω ∈ A <;> simp [hω]
    simpa only [he, integral_indicator hA0] using hEq
  have hProd (r : ι) : IntegrableOn (fun ω => X t ω * B r ω) A P :=
    ((hXm t).integrable_mul (hBm r)).integrableOn
  rcases le_total t a with hta | hat
  · simp only [min_eq_right hta, min_eq_right (hta.trans hab), sub_self, integral_zero, mul_sub]
    rw [integral_sub (hProd b) (hProd a), hShift a b le_rfl hta hab, sub_self]
  rcases le_total b t with hbt | htb
  · simpa only [min_eq_left hbt, min_eq_left hat] using
      integral_indicator_mul_testedCrossIncrement hX hCross hab hbt hA hXm (hBm a) (hBm b)
        (hB.1 a).measurable (hB.1 b).measurable (hCa a) (hCa b)
  · rw [min_eq_right htb, min_eq_left hat]
    have hEq := integral_indicator_mul_testedCrossIncrement hX hCross hat le_rfl hA hXm (hBm a) (hBm t)
      (hB.1 a).measurable (hB.1 t).measurable (hCa a) (hCa t)
    rw [← hEq]
    simp only [mul_sub]
    rw [integral_sub (hProd b) (hProd a), integral_sub (hProd t) (hProd a), hShift t b hat le_rfl htb]

end SBM

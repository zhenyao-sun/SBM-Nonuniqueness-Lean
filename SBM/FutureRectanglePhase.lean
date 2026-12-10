import SBM.WhiteNoise
import SBM.GaussianCharacteristicStep
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set Complex Function
open scoped BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- The exact characteristic function of a finite future rectangle
sum factors against a test measurable in the joint filtered past. -/
theorem WhiteNoise.integral_mul_futureRectanglePhase (W : WhiteNoise F)
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (R : Fin n → Rectangle) (a : Fin n → ℝ)
    (hFuture : ∀ j, s ≤ (R j).start) {G : Ω → ℂ} (hG : Measurable[F.filtration s] G)
    (ξ : ℝ) :
    let V := ∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)
    let Z (ω : Ω) := ∑ j, a j * W.value (R j) ω
    (∫ ω, G ω * gaussianPhase ξ (Z ω) ∂P) =
      (∫ ω, G ω ∂P) * Complex.exp (-(ξ ^ 2 * V / 2 : ℝ)) := by
  intro V Z
  have hZ : Measurable Z := Finset.measurable_sum _ fun j _ => (W.measurable_value (R j)).const_mul _
  have hφ : Measurable (gaussianPhase ξ) := by
    unfold gaussianPhase
    fun_prop
  let read (x : Fin n → ℝ) := gaussianPhase ξ (∑ j, a j * x j)
  have hRead : Measurable read := hφ.comp (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _)
  have hFutureRead : Measurable[MeasurableSpace.comap (fun ω j => W.value (R j) ω) inferInstance]
      (fun ω => gaussianPhase ξ (Z ω)) :=
    hRead.comp (Measurable.of_comap_le le_rfl)
  have hIndep : IndepFun G (fun ω => gaussianPhase ξ (Z ω)) P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left (W.independentFuture s hs n R hFuture) hG.comap_le)
      hFutureRead.comap_le
  have hMean : (∫ ω, gaussianPhase ξ (Z ω) ∂P) = Complex.exp (-(ξ ^ 2 * V / 2 : ℝ)) := by
    rw [← integral_map hZ.aemeasurable hφ.aestronglyMeasurable, W.gaussian n R a]
    have hV : 0 ≤ V := rectangleCovariance_quadratic_nonneg n R a
    change (∫ x, gaussianPhase ξ x ∂gaussianReal 0 V.toNNReal) = _
    rw [show (∫ x, gaussianPhase ξ x ∂gaussianReal 0 V.toNNReal) =
      charFun (gaussianReal 0 V.toNNReal) ξ by rw [charFun_apply_real]; simp [gaussianPhase], charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ hV]
    push_cast
    ring_nf
  rw [hIndep.integral_fun_mul_eq_mul_integral ((hG.mono (F.filtration.le _) le_rfl).aestronglyMeasurable)
    (hφ.comp hZ).aestronglyMeasurable, hMean]

end SBM

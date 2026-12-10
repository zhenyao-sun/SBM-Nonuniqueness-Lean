import SBM.AdaptedJointPathObservations
import SBM.FutureRectanglePhase

open MeasureTheory Set Filter Function Complex
open scoped BigOperators

namespace SBM

/-- A time interval over one of the enumerated rational spatial
windows. -/
structure RationalNoiseInterval where
  index : ℕ
  start : ℝ
  stop : ℝ
  nonneg_start : 0 ≤ start
  start_le_stop : start ≤ stop

noncomputable def RationalNoiseInterval.rectangle (r : RationalNoiseInterval) : Rectangle :=
  rationalSpatialRectangle r.index r.start r.stop r.nonneg_start r.start_le_stop

noncomputable def RationalNoiseInterval.increment (r : RationalNoiseInterval)
    (B : BrownianCoordinatePathSpace) : ℝ :=
  B r.index ⟨r.stop, r.nonneg_start.trans r.start_le_stop⟩ - B r.index ⟨r.start, r.nonneg_start⟩

theorem RationalNoiseInterval.continuous_increment (r : RationalNoiseInterval) : Continuous r.increment :=
  ((continuous_eval_const _).comp (continuous_apply r.index)).sub
    ((continuous_eval_const _).comp (continuous_apply r.index))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}
variable [MeasurableSpace TemperedJointLawSpace] [OpensMeasurableSpace TemperedJointLawSpace]

omit [IsProbabilityMeasure P] in
/-- On the law of the actual adapted pair and its common noise paths,
every finite future rational-rectangle phase factors from a bounded
continuous observation of the joint past. -/
theorem WhiteNoise.jointLaw_integral_mul_rationalFuturePhase (W : WhiteNoise F)
    (L R : Ω → TemperedPathSpace) (B : Ω → BrownianCoordinatePathSpace)
    (hB : W.HasRationalSpatialNoisePaths B)
    (hLaw : Measurable (fun ω => (L ω, R ω, B ω) : Ω → TemperedJointLawSpace))
    (hL : ∀ t ≥ 0, ∀ x, Measurable[F.filtration t] (fun ω => (L ω).testedValue t x))
    (hR : ∀ t ≥ 0, ∀ x, Measurable[F.filtration t] (fun ω => (R ω).testedValue t x))
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (R₀ : Fin n → RationalNoiseInterval) (a : Fin n → ℝ)
    (hFuture : ∀ j, s ≤ (R₀ j).start) (ξ : ℝ)
    (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ) :
    let μ := P.map (fun ω => (L ω, R ω, B ω) : Ω → TemperedJointLawSpace)
    let V := ∑ i, ∑ j, a i * a j * rectangleCovariance (R₀ i).rectangle (R₀ j).rectangle
    let Z (u : TemperedJointLawSpace) := ∑ j, a j * (R₀ j).increment u.2.2
    let H (u : TemperedJointLawSpace) := (G (J.restrict (jointPastObservations s u)) : ℂ)
    (∫ u, H u * gaussianPhase ξ (Z u) ∂μ) =
      (∫ u, H u ∂μ) * Complex.exp (-(ξ ^ 2 * V / 2 : ℝ)) := by
  intro μ V Z H
  have hθ : Continuous (gaussianPhase ξ) := by unfold gaussianPhase; fun_prop
  have hH : Continuous H := Complex.continuous_ofReal.comp
    (G.continuous.comp (continuous_pi fun j => continuous_jointPastObservation s j))
  have hZ : Continuous Z := continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((R₀ j).continuous_increment.comp (continuous_snd.comp continuous_snd))
  let Φ (ω : Ω) : TemperedJointLawSpace := (L ω, R ω, B ω)
  let past (ω : Ω) := H (Φ ω)
  have hPast : Measurable[F.filtration s] past :=
    Complex.measurable_ofReal.comp (measurable_jointCylinder_of_adapted L R B hL hR hB.2.1 s J G)
  have hValue : (Z ∘ Φ) =ᵐ[P] fun ω => ∑ j, a j * W.value (R₀ j).rectangle ω := by
    filter_upwards [ae_all_iff.mpr (fun j : Fin n =>
      hB.2.2.2 (R₀ j).index (R₀ j).start (R₀ j).stop (R₀ j).nonneg_start (R₀ j).start_le_stop)] with ω hω
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x => a j * x) (hω j)
  change (∫ u, H u * gaussianPhase ξ (Z u) ∂P.map Φ) = _
  have hCombined : AEStronglyMeasurable
      (fun u => H u * gaussianPhase ξ (Z u)) (P.map Φ) :=
    (hH.mul (hθ.comp hZ)).aestronglyMeasurable
  rw [integral_map (φ := Φ) hLaw.aemeasurable hCombined]
  change (∫ ω, past ω * gaussianPhase ξ ((Z ∘ Φ) ω) ∂P) = _
  rw [integral_congr_ae (hValue.mono fun ω hz => by
    change past ω * gaussianPhase ξ ((Z ∘ Φ) ω) =
      past ω * gaussianPhase ξ (∑ j, a j * W.value (R₀ j).rectangle ω)
    rw [hz])]
  change _ = (∫ u, H u ∂P.map Φ) * _
  rw [integral_map (φ := Φ) hLaw.aemeasurable hH.aestronglyMeasurable]
  exact W.integral_mul_futureRectanglePhase hs (fun j => (R₀ j).rectangle) a hFuture hPast ξ

end SBM

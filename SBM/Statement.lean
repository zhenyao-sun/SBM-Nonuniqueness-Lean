import SBM.Coefficient
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SBM

abbrev SpaceTime := ℝ × ℝ

/-- The Lebesgue noise intensity on positive time and the full real line. -/
noncomputable def intensity : Measure SpaceTime :=
  volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))

instance : SigmaFinite intensity := by
  unfold intensity
  infer_instance

structure Rectangle where
  start : ℝ
  stop : ℝ
  nonneg_start : 0 ≤ start
  start_le_stop : start ≤ stop
  spatial : Set ℝ
  measurable_spatial : MeasurableSet spatial
  finite_spatial : volume spatial < ∞

def Rectangle.region (r : Rectangle) : Set SpaceTime :=
  Ioc r.start r.stop ×ˢ r.spatial

structure StochasticBasis (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) where
  filtration : Filtration ℝ m
  complete₀ : ∀ A : Set Ω, P A = 0 → MeasurableSet[filtration 0] A
  rightContinuous : ∀ (t : ℝ) (_ : 0 ≤ t) (A : Set Ω),
    (∀ s > t, MeasurableSet[filtration s] A) → MeasurableSet[filtration t] A

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Positive-time predictable rectangles and the measurable slice at time zero. -/
def StochasticBasis.predictableGenerators (F : StochasticBasis Ω P) :
    Set (Set (Ω × SpaceTime)) :=
  {E | (∃ (r : Rectangle) (A : Set Ω),
      MeasurableSet[F.filtration r.start] A ∧ E = A ×ˢ r.region) ∨
    (∃ (A : Set Ω) (B : Set ℝ), MeasurableSet[F.filtration 0] A ∧
      MeasurableSet B ∧ E = A ×ˢ ({0} ×ˢ B))}

/-- Predictability in time and the sample, with Borel measurability in space. -/
def StochasticBasis.predictable (F : StochasticBasis Ω P) :
    MeasurableSpace (Ω × SpaceTime) :=
  MeasurableSpace.generateFrom F.predictableGenerators

/-- The positive-time heat kernel with diffusion coefficient one half. -/
noncomputable def heatKernel (t x : ℝ) : ℝ :=
  if 0 < t then (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) else 0

noncomputable def heatFlow (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if 0 < t then ∫ y, heatKernel t (x - y) * f y else f x

/-- The covariance computed by Lebesgue integration of two rectangle indicators. -/
noncomputable def rectangleCovariance (r q : Rectangle) : ℝ :=
  (intensity (r.region ∩ q.region)).toReal

/-- White noise indexed by space-time rectangles. The finite linear
combinations specify the centered joint Gaussian laws and their covariances. -/
structure WhiteNoise (F : StochasticBasis Ω P) where
  value : Rectangle → Ω → ℝ
  adapted : ∀ r, Measurable[F.filtration r.stop] (value r)
  gaussian : ∀ (n : ℕ) (R : Fin n → Rectangle) (a : Fin n → ℝ),
    let variance := ∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)
    Measure.map (fun ω => ∑ i, a i * value (R i) ω) P =
      gaussianReal 0 (Real.toNNReal variance)
  independentFuture : ∀ (t : ℝ) (_ : 0 ≤ t) (n : ℕ) (R : Fin n → Rectangle),
    (∀ i, t ≤ (R i).start) →
    Indep (F.filtration t) (MeasurableSpace.comap (fun ω i => value (R i) ω) inferInstance) P

noncomputable def noiseProductMeasure (P : Measure Ω) : Measure (Ω × SpaceTime) :=
  P.prod intensity

/-- A representative of a predictable square-integrable Walsh integrand. -/
structure PredictableL2 (F : StochasticBasis Ω P) where
  val : Ω × SpaceTime → ℝ
  predictable : Measurable[F.predictable] val
  squareIntegrable : MemLp val 2 (noiseProductMeasure P)

/-- The Walsh integral on predictable square-integrable integrands. Its linear
isometry law and its action on elementary predictable rectangles specify the
integral. The integration variable ranges over all positive space-time. -/
structure WalshIntegral {F : StochasticBasis Ω P} (W : WhiteNoise F) where
  integral : PredictableL2 F → Lp ℝ 2 P
  linear : ∀ (a b : ℝ) (g h k : PredictableL2 F),
    k.val =ᵐ[noiseProductMeasure P] (fun p => a * g.val p + b * h.val p) →
    integral k = a • integral g + b • integral h
  isometry : ∀ g, ‖integral g‖ = ‖g.squareIntegrable.toLp g.val‖
  elementary : ∀ (r : Rectangle) (A : Set Ω) (g : PredictableL2 F),
    MeasurableSet[F.filtration r.start] A →
    g.val =ᵐ[noiseProductMeasure P] (A ×ˢ r.region).indicator (fun _ => 1) →
    (integral g : Ω → ℝ) =ᵐ[P] A.indicator (W.value r)

abbrev Field (Ω : Type) := Ω → ℝ → ℝ → ℝ

noncomputable def weight (μ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-μ * |x|) * |v x|

/-- Paths are continuous in the tempered topology, with seminorms weighted by
all strictly positive spatial exponents. -/
def TemperedPath (v : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, Continuous (v t)) ∧
  (∀ t ≥ 0, ∀ μ > 0, BddAbove (range (weight μ (v t)))) ∧
  ∀ t ≥ 0, ∀ μ > 0, ∀ ε > 0, ∃ δ > 0, ∀ s ≥ 0, |s - t| < δ →
    ∀ x, weight μ (fun y => v s y - v t y) x ≤ ε

noncomputable def weightedSup (μ T : ℝ) (v : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ p : Icc (0 : ℝ) T × ℝ, weight μ (v p.1.val) p.2

noncomputable def convolutionIntegrand (u : Field Ω) (t x : ℝ) (p : Ω × SpaceTime) :
    ℝ :=
  if 0 < p.2.1 ∧ p.2.1 < t then heatKernel (t - p.2.1) (x - p.2.2) *
    Real.sqrt (u p.1 p.2.1 p.2.2) else 0

/-- A nonnegative mild solution with the archived path and moment conventions.
The continuous field `u - heatFlow f` is the version of the convolution, via
almost-sure agreement with the integral at every fixed positive time and point. -/
def IsSolution {F : StochasticBasis Ω P} {W : WhiteNoise F} (I : WalshIntegral W)
    (f : ℝ → ℝ) (u : Field Ω) : Prop :=
  Measurable[F.predictable] (fun p : Ω × SpaceTime => u p.1 p.2.1 p.2.2) ∧
  (∀ᵐ ω ∂P, TemperedPath (u ω) ∧ (∀ t ≥ 0, ∀ x, 0 ≤ u ω t x) ∧
    ∀ x, u ω 0 x = f x) ∧
  (∀ T > 0, ∀ μ > 0, ∀ p : ℝ, 1 ≤ p →
    Integrable (fun ω => weightedSup μ T (u ω) ^ p) P) ∧
  ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
    g.val = convolutionIntegrand u t x ∧
    ∀ᵐ ω ∂P, u ω t x = heatFlow f t x + I.integral g ω

def Indistinguishable (P : Measure Ω) (u v : Field Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ t ≥ 0, ∀ x, u ω t x = v ω t x

/-- The expected proposition for the sole archived target. The two mild
solutions use exactly the same filtered space, noise, and Walsh integral. -/
def Nonuniqueness : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : @Measure Ω m),
    letI := m
    IsProbabilityMeasure P ∧
    ∃ (F : StochasticBasis Ω P) (W : WhiteNoise F) (I : WalshIntegral W)
      (u v : Field Ω), IsSolution I tent u ∧ IsSolution I tent v ∧
        ¬Indistinguishable P u v

end SBM

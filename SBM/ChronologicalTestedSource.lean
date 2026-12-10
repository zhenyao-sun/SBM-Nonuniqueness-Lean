import SBM.ChronologicalSourceCentering
import SBM.StoppedSourceDensityCancellation
import SBM.TestedSourceHistory

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- An interval-tested source is centered against every start test
that is unchanged by later signs, from the single-slot running
likelihood cancellation and integrability. -/
theorem chronological_signMean_centeredTestedSource
    (clock : ℕ → ℝ) (hClock : Monotone clock) (h₀ : 0 ≤ clock 0)
    (L : ℕ → Bool → Ω → ℝ)
    (hL : ∀ k b, Measurable[F.filtration (clock (k + 1))] (L k b))
    (hBound : ∀ k b, ∀ᵐ ω ∂P, L k b ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hMean : ∀ k b, P[L k b | F.filtration (clock k)] =ᵐ[P] 1)
    {n : ℕ} (i : Fin n) (test : Signs n → Ω → ℝ)
    (hTest : ∀ e, Measurable[F.filtration (clock i)] (test e))
    (hPast : ∀ e e', (∀ j : Fin n, j.val < i.val → e j = e' j) → test e = test e')
    (source : Bool → Field Ω) (ref : Field Ω)
    (hp : ∀ b, Measurable[F.predictable] (fun z : Ω × SpaceTime => source b z.1 z.2.1 z.2.2))
    {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hRunning : ∀ b r, r ∈ Ioc (clock i) (clock (i + 1)) → ∀ᵐ ω ∂P, ∀ x,
      P[L i b | F.filtration r] ω * source b ω r x = signValue b * ref ω r x) :
    let prior (e : Signs n) := chronologicalDensity (fun k => L k (extendSigns e k)) i
    let J (b : Bool) (r : ℝ) (ω : Ω) := ∫ x, φ x * source b ω r x
    let Z (r : ℝ) (ω : Ω) := ∫ x, φ x * ref ω r x
    let μ := (volume : Measure ℝ).restrict (Ioc (clock i) (clock (i + 1)))
    (∀ e, Integrable (fun z : ℝ × Ω => prior e z.2 * test e z.2 * J (e i) z.1 z.2 * L i (e i) z.2)
      (μ.prod P)) →
    (∀ e, Integrable (fun z : ℝ × Ω => prior e z.2 * test e z.2 * Z z.1 z.2) (μ.prod P)) →
    signMean (fun e => ∫ ω, test e ω * (∫ r in clock i..clock (i + 1), J (e i) r ω)
      ∂likelihoodMeasure P (chronologicalDensity (fun k => L k (extendSigns e k)) n)) = 0 := by
  intro prior J Z μ hJ hZ
  have hst := hClock (Nat.le_succ i.val)
  have hs : 0 ≤ clock i := h₀.trans (hClock (Nat.zero_le i.val))
  have ht := hs.trans hst
  refine chronological_signMean_centeredSource F.filtration clock hClock L hL hBound hMean i
    test (fun e ω => ∫ r in clock i..clock (i + 1), J (e i) r ω) hTest
    (fun e => F.measurable_testedSourcePrimitive ht hst _ (hp (e i)) hφ) hPast
    (fun ω => ∫ r in clock i..clock (i + 1), Z r ω) ?_
  intro e
  have hPrefix : Measurable[F.filtration (clock i)] (prior e) := by
    apply Finset.measurable_prod
    intro j hj
    exact (hL j _).mono (F.filtration.mono (hClock (Finset.mem_range.mp hj))) le_rfl
  have hLi : Integrable (L i (e i)) P := by
    apply (integrable_const (3 / 2 : ℝ)).mono' ((hL i _).mono (F.filtration.le _) le_rfl).aestronglyMeasurable
    filter_upwards [hBound i (e i)] with ω hω
    rw [Real.norm_of_nonneg (by linarith [hω.1])]
    exact hω.2
  have hZM : Integrable (fun z : ℝ × Ω => (prior e z.2 * test e z.2) * (signValue (e i) * Z z.1 z.2))
      (μ.prod P) := by
    convert (hZ e).const_mul (signValue (e i)) using 1
    funext z
    ring
  have hCancel (r : ℝ) (hr : r ∈ Ioc (clock i) (clock (i + 1))) :
      (fun ω => P[L i (e i) | F.filtration r] ω * J (e i) r ω) =ᵐ[P]
        fun ω => signValue (e i) * Z r ω := by
    have he := stoppedSource_density_cancel_spatialTest
      (source (e i) · r) (fun ω x => signValue (e i) * ref ω r x) φ (hRunning (e i) r hr)
    refine he.trans (EventuallyEq.of_eq ?_)
    funext ω
    simp only [Z, mul_left_comm (φ _) (signValue (e i)), integral_const_mul]
  have he := integral_stoppedSource_density_cancel hst hLi (hPrefix.mul (hTest e)) (J (e i))
    (fun r ω => signValue (e i) * Z r ω)
    (fun r hr => F.measurable_testedSource (hs.trans hr.1.le) _ (hp (e i)) hφ)
    (hJ e) hZM hCancel
  simpa only [intervalIntegral.integral_const_mul] using he

end SBM

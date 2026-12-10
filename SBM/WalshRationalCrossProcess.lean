import SBM.RationalNoiseWalshCoordinate
import SBM.WalshCrossRate
import SBM.WalshEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A rational coordinate path gives a square-integrable martingale and
the exact compensated product with a Walsh process. Finite-horizon
rectangles suffice to verify each conditional expectation identity. -/
theorem WhiteNoise.rationalCoordinate_crossMartingale (W : WhiteNoise F)
    (B : Ω → BrownianCoordinatePathSpace) (hB : W.HasRationalSpatialNoisePaths B)
    (k : ℕ) (g : PredictableL2 F) :
    let Z (u : ℝ≥0) (ω : Ω) := B ω k ⟨u, mem_Ici.mpr u.coe_nonneg⟩
    let e : ℝ → ℝ := (Ioc ((rationalSpatialEndpoints k).1 : ℝ) ((rationalSpatialEndpoints k).2 : ℝ)).indicator
      (fun _ => 1)
    let D (u : ℝ≥0) (ω : Ω) := ∫ r in 0..(u : ℝ), ∫ x, g.val (ω, r, x) * e x
    Martingale Z F.nonnegativeFiltration P ∧
      (∀ u, MemLp (Z u) 2 P) ∧ (∀ u, Integrable (D u) P) ∧
      Martingale (fun (t : ℝ≥0) ω => W.walshProcess g t ω * Z t ω - D t ω) F.nonnegativeFiltration P := by
  intro Z e D
  have hLocal (H : ℝ≥0) : ∃ N : PredictableL2 F,
      (∀ u : ℝ≥0, u ≤ H → W.walshProcess N u =ᵐ[P] Z u) ∧
      ∀ u : ℝ≥0, u ≤ H → g.crossEnergy N u =ᵐ[P] D u := by
    obtain ⟨N, hN, hEq⟩ := W.walshProcess_rationalSpatialCoordinate B hB k H.coe_nonneg
    refine ⟨N, fun u hu => hEq u ⟨u.coe_nonneg, hu⟩, ?_⟩
    intro u hu
    filter_upwards [g.crossEnergy_ae_eq_integral_crossRate N u.coe_nonneg] with ω hω
    change g.crossEnergy N u ω = ∫ r in 0..(u : ℝ), ∫ x, g.val (ω, r, x) * e x
    rw [hω, intervalIntegral.integral_of_le u.coe_nonneg, intervalIntegral.integral_of_le u.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    unfold PredictableL2.crossRate
    simp only [hN, if_pos (show r ∈ Ioc 0 (H : ℝ) from ⟨hr.1, hr.2.trans hu⟩)]
    rfl
  let L (t : ℝ≥0) := W.walshProcess g t
  have hZmeas (u : ℝ≥0) : Measurable[F.nonnegativeFiltration u] (Z u) := hB.2.1 k _
  have hZm (u : ℝ≥0) : MemLp (Z u) 2 P := by
    obtain ⟨N, hN, _⟩ := hLocal u
    exact (memLp_congr_ae ((W.walshProcess_ae_eq N u).symm.trans (hN u le_rfl))).mp
      (Lp.memLp (W.walshIntegral.integral (N.restrictTime u)))
  have hZ : Martingale Z F.nonnegativeFiltration P := by
    refine ⟨fun u => (hZmeas u).stronglyMeasurable, ?_⟩
    intro s t hst
    obtain ⟨N, hN, _⟩ := hLocal t
    exact (condExp_congr_ae (hN t le_rfl).symm).trans
      (((W.walshProcess_martingale N).condExp_ae_eq (show (s : ℝ) ≤ t from hst)).trans (hN s hst))
  have hDi (u : ℝ≥0) : Integrable (D u) P := by
    obtain ⟨N, _, hD⟩ := hLocal u
    exact (g.integrable_crossEnergy N u).congr (hD u le_rfl)
  let Q (t : ℝ≥0) (ω : Ω) := L t ω * Z t ω - D t ω
  have hQ (H : ℝ≥0) : ∃ N : PredictableL2 F,
      ∀ u : ℝ≥0, u ≤ H → W.crossCompensated g N u =ᵐ[P] Q u := by
    obtain ⟨N, hN, hD⟩ := hLocal H
    refine ⟨N, ?_⟩
    intro u hu
    filter_upwards [hN u hu, hD u hu] with ω hω hδ
    change W.walshProcess g u ω * W.walshProcess N u ω - g.crossEnergy N u ω =
      W.walshProcess g u ω * Z u ω - D u ω
    rw [hω, hδ]
  refine ⟨hZ, hZm, hDi, ?_⟩
  change Martingale Q F.nonnegativeFiltration P
  refine ⟨?_, ?_⟩
  · intro u
    obtain ⟨N, hN⟩ := hQ u
    exact (F.measurable_of_ae_eq u.coe_nonneg
      ((W.crossCompensated_martingale g N).1 u).measurable (hN u le_rfl)).stronglyMeasurable
  · intro s t hst
    obtain ⟨N, hN⟩ := hQ t
    exact (condExp_congr_ae (hN t le_rfl).symm).trans
      (((W.crossCompensated_martingale g N).condExp_ae_eq hst).trans (hN s hst))

end SBM

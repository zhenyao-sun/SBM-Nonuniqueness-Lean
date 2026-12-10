import SBM.PhysicalBridgeCanonicalNoise
import SBM.PhysicalBridgePathArchivedKernelBounds

open Set
open scoped NNReal

namespace SBM

/-- Both global upper estimates for the finite point-source killed kernel,
with the bridge realized by the project's canonical white noise. -/
theorem exists_finitePointSourceKilledHeatKernel_global_upper
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∃ C > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        (∀ {b s : ℝ}, 0 < s → 0 ≤ b → b ≤ s / 2 → ∀ y z,
          finitePointSourceKilledHeatKernel v b s y z ≤ C / Real.sqrt s *
            min 1 (((b + (q ^ 2)⁻¹ + y ^ 2) / s) ^ ell)) ∧
        (∀ {s : ℝ}, 0 < s → ∀ z, finitePointSourceKilledHeatKernel v 0 s 0 z ≤
          C / Real.sqrt s * min 1 ((q ^ 2 * s) ^ (-ell)) *
            Real.exp (-(1 / 3) * z ^ 2 / s)) :=
  exists_finitePointSourceKilledHeatKernel_global_upper_of_drivingLaw
    canonicalPhysicalBridgeDrivingLaw hd hd'

/-- The centered large-time lower estimate for the finite point-source
killed kernel, with the bridge realized by the project's canonical white noise. -/
theorem exists_finitePointSourceKilledHeatKernel_largeTime_lower
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {s x : ℝ}, 4 ≤ q ^ 2 * s → |x| ≤ R * Real.sqrt s →
          c / Real.sqrt s * (q ^ 2 * s) ^ (-ell) ≤ finitePointSourceKilledHeatKernel v 0 s 0 x :=
  exists_finitePointSourceKilledHeatKernel_largeTime_lower_of_drivingLaw
    canonicalPhysicalBridgeDrivingLaw hd hd'

/-- The compact point-to-point lower estimate for the finite point-source
killed kernel, with the bridge realized by the project's canonical white noise. -/
theorem exists_finitePointSourceKilledHeatKernel_compact_lower
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {a s y x : ℝ}, (q ^ 2)⁻¹ ≤ a → a ≤ 2 * (q ^ 2)⁻¹ → 4 * a ≤ s →
          |y| ≤ q⁻¹ → |x| ≤ R * Real.sqrt s →
          c / Real.sqrt s * (a / s) ^ ell ≤ finitePointSourceKilledHeatKernel v a s y x :=
  exists_finitePointSourceKilledHeatKernel_compact_lower_of_drivingLaw
    canonicalPhysicalBridgeDrivingLaw hd hd'

end SBM

import SBM.TiltCoordinate
import Mathlib.Analysis.ODE.Gronwall

open MeasureTheory Set Filter Function
open scoped NNReal Topology

namespace SBM

/-- Two continuous solutions to the same additive equation agree whenever
they have the same input on the interval. Restriction to a shorter time
interval gives the causal uniqueness needed before stopping. -/
theorem eqOn_additiveDrift {s T : ℝ} (hsT : s ≤ T)
    {B C D b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    (hC : ContinuousOn C (Icc s T)) (hD : ContinuousOn D (Icc s T))
    (hCe : ∀ t ∈ Icc s T, C t = B t + ∫ r in s..t, b (C r))
    (hDe : ∀ t ∈ Icc s T, D t = B t + ∫ r in s..t, b (D r)) :
    EqOn C D (Icc s T) := by
  let g (t : ℝ) := b (C t) - b (D t)
  have hCg : ContinuousOn (b ∘ C) (Icc s T) := hb.continuous.comp_continuousOn hC
  have hDg : ContinuousOn (b ∘ D) (Icc s T) := hb.continuous.comp_continuousOn hD
  have hg : ContinuousOn g (Icc s T) := hCg.sub hDg
  have heq (t : ℝ) (ht : t ∈ Icc s T) : C t - D t = ∫ r in s..t, g r := by
    have hsub : uIcc s t ⊆ Icc s T := uIcc_subset_Icc ⟨le_rfl, hsT⟩ ht
    have hintC : IntervalIntegrable (b ∘ C) volume s t := (hCg.mono hsub).intervalIntegrable
    have hintD : IntervalIntegrable (b ∘ D) volume s t := (hDg.mono hsub).intervalIntegrable
    rw [hCe t ht, hDe t ht, add_sub_add_left_eq_sub]
    exact (intervalIntegral.integral_sub hintC hintD).symm
  have hderiv (t : ℝ) (ht : t ∈ Ico s T) :
      HasDerivWithinAt (fun r => C r - D r) (g t) (Ici t) t := by
    have ht' : t ∈ Icc s T := ⟨ht.1, ht.2.le⟩
    have hgc : ContinuousOn (uncurry (fun r (_ : ℝ) => g r)) (Icc s T ×ˢ (univ : Set ℝ)) :=
      hg.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hraw := ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, hsT⟩ hgc
      (continuousOn_const (c := (0 : ℝ))) (fun _ _ => mem_univ _) 0 ht'
    change HasDerivWithinAt (fun t => 0 + ∫ r in s..t, g r) (g t) (Icc s T) t at hraw
    simp only [zero_add] at hraw
    have hloc : Icc s T =ᶠ[𝓝 t] Ici s := by
      filter_upwards [Iio_mem_nhds ht.2] with r hr
      exact propext ⟨And.left, fun h => ⟨h, hr.le⟩⟩
    exact ((hraw.congr_of_mem heq ht').congr_set hloc).mono (Ici_subset_Ici.mpr ht.1)
  have hzero : C s - D s = 0 := by rw [heq s ⟨le_rfl, hsT⟩, intervalIntegral.integral_same]
  have hbound (t : ℝ) (_ : t ∈ Ico s T) : ‖g t‖ ≤ (K : ℝ) * ‖C t - D t‖ := by
    simpa only [g, dist_eq_norm] using hb.dist_le_mul (C t) (D t)
  intro t ht
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hC.sub hD) hderiv hzero hbound t ht)

end SBM

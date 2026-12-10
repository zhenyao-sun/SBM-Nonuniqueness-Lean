import SBM.SelectionLatticeScalarWalsh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace SBM.SelectionLatticeCoordinate

open MeasureTheory Set Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- Extend compact-horizon coordinates to globally continuous adapted
versions, replacing a common null set by the deterministic initial state. -/
theorem exists_clamped_continuous_version {T v : ℝ} (hT : 0 ≤ T)
    (X : ℝ → Ω → ℝ)
    (hm : ∀ t ∈ Icc 0 T, Measurable[F.filtration t] (X t))
    (hc : ∀ᵐ ω ∂P, X 0 ω = v ∧ ContinuousOn (fun t => X t ω) (Icc 0 T)) :
    ∃ Y : ℝ → Ω → ℝ, Adapted F.filtration Y ∧ (∀ ω, Continuous fun t => Y t ω) ∧
      (∀ ω, Y 0 ω = v) ∧ (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y t ω = X t ω) := by
  classical
  let G := {ω | X 0 ω = v ∧ ContinuousOn (fun t => X t ω) (Icc 0 T)}
  let r (t : ℝ) := min T (max t 0)
  let Y (t : ℝ) (ω : Ω) := if ω ∈ G then X (r t) ω else v
  have hr (t : ℝ) : r t ∈ Icc 0 T := ⟨le_min hT (le_max_right _ _), min_le_left _ _⟩
  have hfix (t : ℝ) (ht : t ∈ Icc 0 T) : r t = t := by
    dsimp only [r]
    rw [max_eq_left ht.1, min_eq_right ht.2]
  have hzero : r 0 = 0 := hfix _ ⟨le_rfl, hT⟩
  have hG : ∀ᵐ ω ∂P, ω ∈ G := hc
  refine ⟨Y, ?_, ?_, ?_, hG.mono fun ω hg t ht => by simp only [Y, if_pos hg, hfix t ht]⟩
  · intro t
    rcases le_total 0 t with ht | ht
    · have hrt : r t ≤ t := by simp [r, max_eq_left ht]
      exact (F.measurable_of_ae_eq ht ((hm _ (hr t)).mono (F.filtration.mono hrt) le_rfl)
        (hG.mono fun ω hg => (if_pos hg).symm)).stronglyMeasurable
    · have he : r t = 0 := by simp [r, max_eq_right ht, min_eq_right hT]
      have H : Y t = fun _ => v := by
        ext ω
        by_cases hg : ω ∈ G
        · simp only [Y, if_pos hg, he, hg.1]
        · simp only [Y, if_neg hg]
      rw [H]
      exact stronglyMeasurable_const
  · intro ω
    by_cases hg : ω ∈ G
    · simpa only [Y, if_pos hg] using
        hg.2.comp_continuous (continuous_const.min (continuous_id.max continuous_const)) hr
    · simp only [Y, if_neg hg, continuous_const]
  · intro ω
    by_cases hg : ω ∈ G
    · simp only [Y, if_pos hg, hzero, hg.1]
    · simp only [Y, if_neg hg]

omit [IsProbabilityMeasure P] in
/-- A fixed-time almost-sure identity between continuous paths holds on
one event simultaneously at every time of the compact horizon. -/
theorem ae_all_Icc_eq_of_continuous {T : ℝ} (X Y : ℝ → Ω → ℝ)
    (hX : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hY : ∀ᵐ ω ∂P, ContinuousOn (fun t => Y t ω) (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X t ω = Y t ω := by
  obtain ⟨D, hd, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have H : ∀ᵐ ω ∂P, ∀ t ∈ D, X t ω = Y t ω :=
    (ae_ball_iff hd).mpr (fun t _ => h t t.property)
  filter_upwards [H, hX, hY] with ω hω hx hy
  intro t ht
  have hs : IsClosed {r : Icc (0 : ℝ) T | X r ω = Y r ω} :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp hx) (continuousOn_iff_continuous_restrict.mp hy)
  exact closure_minimal hω hs (hD (⟨t, ht⟩ : Icc (0 : ℝ) T))

/-- Time primitives of jointly integrable densities have continuous paths on
the closed horizon almost surely. -/
theorem ae_continuousOn_timePrimitive {T : ℝ} (hT : 0 ≤ T) (a : ℝ → Ω → ℝ)
    (ha : Integrable (fun z : Ω × ℝ => a z.2 z.1) (P.prod (volume.restrict (Ioc 0 T)))) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t => ∫ s in Ioc 0 t, a s ω) (Icc 0 T) := by
  filter_upwards [ha.prod_right_ae] with ω hω
  have hi : IntervalIntegrable (fun r => a r ω) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hω
  have H := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc (a := (0 : ℝ)) (b := T))
  rw [uIcc_of_le hT] at H
  exact H.congr (fun t ht => (intervalIntegral.integral_of_le ht.1).symm)

end SBM.SelectionLatticeCoordinate

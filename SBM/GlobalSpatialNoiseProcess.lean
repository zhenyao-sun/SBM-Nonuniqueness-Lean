import SBM.WhiteNoiseWeightedProcess
import SBM.ShiftedSourceCoordinate

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A spatial L² weight has a single continuous Walsh coordinate on
all nonnegative times. The finite-horizon versions agree on their
overlap outside one null set measurable at time zero. -/
theorem WhiteNoise.exists_global_spatialWeightProcess (W : WhiteNoise F)
    {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume) :
    ∃ Y : ℝ → Ω → ℝ, (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, ContinuousOn (fun t => Y t ω) (Ici 0)) ∧
      (∀ ω, Y 0 ω = 0) ∧
      ∀ s (hs : 0 ≤ s) t (hst : s ≤ t),
        (Y t - Y s) =ᵐ[P]
          (W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst hw hL) : Ω → ℝ) := by
  classical
  let T (n : ℕ) : ℝ := n + 1
  have hT (n : ℕ) : 0 ≤ T n := by unfold T; positivity
  choose Z hZm hZc hZ₀ hZi using fun n : ℕ => W.exists_continuous_spatialWeightProcess
    (r := 0) le_rfl (hT n) hw hL
  have hAgree (n m : ℕ) : ∀ᵐ ω ∂P,
      EqOn (fun t => Z n t ω) (fun t => Z m t ω) (Icc 0 (min (T n) (T m))) := by
    apply ae_eqOn_Icc_of_continuousOn (ae_of_all _ fun ω => (hZc n ω).continuousOn)
      (ae_of_all _ fun ω => (hZc m ω).continuousOn)
    intro t ht
    have hn := hZi n 0 ⟨le_rfl, hT n⟩ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ ht.1
    have hm := hZi m 0 ⟨le_rfl, hT m⟩ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ ht.1
    filter_upwards [hn, hm, hZ₀ n, hZ₀ m] with ω hnω hmω hn₀ hm₀
    change Z n t ω - Z n 0 ω = _ at hnω
    change Z m t ω - Z m 0 ω = _ at hmω
    change Z n 0 ω = 0 at hn₀
    change Z m 0 ω = 0 at hm₀
    rw [hn₀, sub_zero] at hnω
    rw [hm₀, sub_zero] at hmω
    exact hnω.trans hmω.symm
  let Bad : Set Ω := {ω | ¬( (∀ n, Z n 0 ω = 0) ∧
    ∀ n m, EqOn (fun t => Z n t ω) (fun t => Z m t ω) (Icc 0 (min (T n) (T m))))}
  have hGood : ∀ᵐ ω ∂P, ω ∉ Bad := by
    filter_upwards [ae_all_iff.mpr hZ₀, ae_all_iff.mpr fun n => ae_all_iff.mpr (hAgree n)] with ω hz h
    exact fun hb => hb ⟨hz, h⟩
  have hBad : MeasurableSet[F.filtration 0] Bad := F.complete₀ Bad (by simpa using ae_iff.mp hGood)
  let k (t : ℝ) := ⌈t⌉₊
  have hk (t : ℝ) : t < T (k t) := (Nat.le_ceil t).trans_lt (lt_add_one _)
  let Y (t : ℝ) (ω : Ω) := if ω ∈ Bad then 0 else Z (k t) t ω
  have hLocal (n : ℕ) {ω : Ω} (hω : ω ∉ Bad) {t : ℝ} (ht : t ∈ Icc 0 (T n)) : Y t ω = Z n t ω := by
    have h := not_not.mp hω
    rw [show Y t ω = Z (k t) t ω from if_neg hω]
    exact h.2 (k t) n ⟨ht.1, le_min (hk t).le ht.2⟩
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact Measurable.ite (F.filtration.mono ht Bad hBad) measurable_const (hZm (k t) t ht)
  · intro ω
    by_cases hω : ω ∈ Bad
    · simpa only [Y, if_pos hω] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ici 0))
    · intro t ht
      have hnear : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] t, r < T (k t) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hk t))
      have he : (fun r => Y r ω) =ᶠ[𝓝[Ici (0 : ℝ)] t] fun r => Z (k t) r ω := by
        filter_upwards [hnear, self_mem_nhdsWithin] with r hr hr₀
        exact hLocal (k t) hω ⟨hr₀, hr.le⟩
      exact (hZc (k t) ω).continuousWithinAt.congr_of_eventuallyEq he (hLocal (k t) hω ⟨ht, (hk t).le⟩)
  · intro ω
    by_cases hω : ω ∈ Bad
    · exact if_pos hω
    · rw [hLocal 0 hω ⟨le_rfl, hT 0⟩]
      exact (not_not.mp hω).1 0
  · intro s hs t hst
    have hs' : s ∈ Icc (0 : ℝ) (T (k t)) := ⟨hs, hst.trans (hk t).le⟩
    have ht' : t ∈ Icc (0 : ℝ) (T (k t)) := ⟨hs.trans hst, (hk t).le⟩
    filter_upwards [hGood, hZi (k t) s hs' t ht' hst] with ω hω hi
    simpa only [Pi.sub_apply, hLocal (k t) hω hs', hLocal (k t) hω ht'] using hi

end SBM

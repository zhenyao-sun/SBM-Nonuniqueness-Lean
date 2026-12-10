import SBM.FrozenGapDensityStop
import SBM.SelectionLikelihoodLowerTail

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Extend a normalized density martingale on the observation interval
by one before its start and by its terminal value afterwards. -/
theorem frozen_density_martingale_extension {a T : ℝ} (haT : a ≤ T)
    {D : ℝ → Ω → ℝ}
    (hStart : D a = fun _ => 1)
    (hD : Martingale (fun r : Icc a T => D r)
      (⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h, fun r => F.filtration.le r⟩ :
        Filtration (Icc a T) mΩ) P) :
    Martingale (fun r => if r < a then fun _ => 1 else D (min T r)) F.filtration P := by
  let time (r : ℝ) : Icc a T := ⟨max a (min T r), le_max_left _ _, max_le haT (min_le_left _ _)⟩
  let M (r : ℝ) := if r < a then fun _ : Ω => (1 : ℝ) else D (min T r)
  have hMono : Monotone time := fun _ _ h => max_le_max_left _ (min_le_min_left _ h)
  have hId (r : ℝ) : M r = D (time r) := by
    by_cases hr : r < a
    · have he : (time r : ℝ) = a := max_eq_left ((min_le_right _ _).trans hr.le)
      simp only [M, if_pos hr, he, hStart]
    · have he : (time r : ℝ) = min T r := max_eq_right (le_min haT (le_of_not_gt hr))
      simp only [M, if_neg hr, he]
  have hAt (r : ℝ) (hr : ¬ r < a) : (time r : ℝ) ≤ r :=
    max_le (le_of_not_gt hr) (min_le_right _ _)
  refine ⟨fun r => ?_, fun s t hst => ?_⟩
  · change StronglyMeasurable[F.filtration r] (M r)
    by_cases hr : r < a
    · simp only [M, if_pos hr, stronglyMeasurable_const]
    · rw [hId]
      exact (hD.1 (time r)).mono (F.filtration.mono (hAt r hr))
  · change P[M t | F.filtration s] =ᵐ[P] M s
    rw [hId t, hId s]
    have hRel := hD.condExp_ae_eq (i := time s) (j := time t) (hMono hst)
    change P[D (time t) | F.filtration (time s)] =ᵐ[P] D (time s) at hRel
    by_cases hs : s < a
    · have he : (time s : ℝ) = a := max_eq_left ((min_le_right _ _).trans hs.le)
      rw [he, hStart] at hRel
      rw [he, hStart]
      exact (condExp_condExp_of_le (F.filtration.mono hs.le) (F.filtration.le a)).symm.trans
        ((condExp_congr_ae hRel).trans
          (condExp_of_stronglyMeasurable (F.filtration.le s) stronglyMeasurable_const
            (integrable_const (1 : ℝ))).eventuallyEq)
    · have hs' := hAt s hs
      rcases le_or_gt s T with hsT | hsT
      · have he : (time s : ℝ) = s := by
          simp only [time, min_eq_right hsT, max_eq_right (le_of_not_gt hs)]
        simpa only [he] using hRel
      · have hSame (r : ℝ) (hr : T ≤ r) : (time r : ℝ) = T := by
          simp only [time, min_eq_left hr, max_eq_right haT]
        rw [hSame s hsT.le, hSame t (hsT.le.trans hst)]
        exact (condExp_of_stronglyMeasurable (F.filtration.le s)
          ((hD.1 ⟨T, haT, le_rfl⟩).mono (F.filtration.mono hsT.le))
          (hD.integrable ⟨T, haT, le_rfl⟩)).eventuallyEq

/-- Under the terminal gap likelihood a lower-density stop before the
horizon costs at most twice its cutoff. -/
theorem frozen_density_lower_stop_bound {a T δ : ℝ} (haT : a ≤ T)
    (hδ : 0 < δ) {D : ℝ → Ω → ℝ} (hStart : D a = fun _ => 1)
    (hD₀ : ∀ t ω, 0 ≤ D t ω)
    (hCont : ∀ ω, ContinuousOn (fun t => D t ω) (Icc a T))
    (hD : Martingale (fun r : Icc a T => D r)
      (⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h, fun r => F.filtration.le r⟩ :
        Filtration (Icc a T) mΩ) P)
    (hMean : (∫ ω, D T ω ∂P) = 1)
    {τ : Ω → ℝ} (hτB : ∀ ω, τ ω ∈ Icc a T)
    (hHit : ∀ ω, τ ω < T → D (τ ω) ω ≤ δ) :
    (likelihoodMeasure P (D T)).real {ω | τ ω < T} ≤ 2 * δ := by
  let M (r : ℝ) := if r < a then fun _ : Ω => (1 : ℝ) else D (min T r)
  have hEq (t : ℝ) (ht : t ∈ Icc a T) : M t = D t := by simp [M, ht.1.not_gt, min_eq_right ht.2]
  have hM := frozen_density_martingale_extension haT hStart hD
  have hM₀ (t : ℝ) (ω : Ω) : 0 ≤ M t ω := by
    unfold M
    split
    · exact zero_le_one
    · exact hD₀ _ _
  have hMc (ω : Ω) : ContinuousOn (fun t => M t ω) (Icc a T) :=
    (hCont ω).congr (fun t ht => congrFun (hEq t ht) ω)
  have hBound := likelihoodMeasure_interval_downcrossing_le F.filtration hM haT le_rfl hM₀ hMc
    (c := 2 * δ) (by positivity) (A := univ) MeasurableSet.univ
  change (likelihoodMeasure P (M T)).real (univ ∩
    {ω | ∃ t ∈ Icc a T, M t ω < 2 * δ * M a ω}) ≤
      2 * δ * (likelihoodMeasure P (M T)).real univ at hBound
  rw [hEq T ⟨haT, le_rfl⟩, hEq a ⟨le_rfl, haT⟩, hStart] at hBound
  let Q := likelihoodMeasure P (D T)
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability
    (hD.integrable ⟨T, haT, le_rfl⟩) (ae_of_all _ (hD₀ T)) hMean
  simp only [univ_inter, measureReal_univ_eq_one, mul_one] at hBound
  refine (measureReal_mono (μ := Q) ?_).trans hBound
  intro ω hω
  exact ⟨τ ω, hτB ω, by rw [hEq _ (hτB ω)]; linarith [hHit ω hω]⟩

end SBM

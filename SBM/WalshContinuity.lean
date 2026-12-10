import SBM.WhiteNoiseCoordinateContinuity
import SBM.WalshMartingale

open Filter MeasureTheory Set
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The integral of an elementary predictable rectangle has a continuous
modification, adapted at each nonnegative time. -/
theorem WhiteNoise.exists_continuous_walsh_elementary (W : WhiteNoise F)
    (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A) :
    ∃ Y : ℝ → Ω → ℝ,
      (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ t, Y t =ᵐ[P] W.walshProcess (PredictableL2.elementary r A hA) t) ∧
      ∀ ω, Continuous (fun t => Y t ω) := by
  obtain ⟨C, _, hCeq, hCcont⟩ := W.exists_continuous_coordinate r.spatial
    r.measurable_spatial r.finite_spatial
  let start : ℝ≥0 := ⟨r.start, r.nonneg_start⟩
  let clock (t : ℝ) : ℝ≥0 :=
    ⟨max r.start (min r.stop t), r.nonneg_start.trans (le_max_left _ _)⟩
  let Y := fun t => A.indicator (fun ω => C (clock t) ω - C start ω)
  have heq (t : ℝ) : Y t =ᵐ[P] W.walshProcess (PredictableL2.elementary r A hA) t := by
    filter_upwards [hCeq (clock t), hCeq start, W.value_ae_eq_sub_coordinate (r.until t),
      W.walshProcess_elementary_ae r A hA t] with ω h₁ h₂ h₃ h₄
    change W.value (r.until t) ω =
      W.coordinate r.spatial r.measurable_spatial r.finite_spatial (clock t) ω -
      W.coordinate r.spatial r.measurable_spatial r.finite_spatial start ω at h₃
    rw [h₄]
    by_cases hω : ω ∈ A <;> simp [Y, Set.indicator, hω, h₁, h₂, h₃]
  refine ⟨Y, fun t ht => F.measurable_of_ae_eq ht
    ((W.walshProcess_martingale (PredictableL2.elementary r A hA)).1 t).measurable
      (heq t).symm, heq, ?_⟩
  intro ω
  have hclock : Continuous clock :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  by_cases hω : ω ∈ A
  · simpa [Y, Set.indicator, hω] using ((hCcont ω).comp hclock).sub continuous_const
  · simpa [Y, Set.indicator, hω] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

/-- Terminal (L^2) variables whose conditional-expectation martingales
admit continuous modifications. -/
def StochasticBasis.continuousCondExp (F : StochasticBasis Ω P) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {u | ∃ Y : ℝ → Ω → ℝ, (∀ t, Y t =ᵐ[P] P[(u : Ω → ℝ) | F.filtration t]) ∧
    ∀ ω, Continuous (fun t => Y t ω)}
  zero_mem' := by
    refine ⟨fun _ _ => 0, ?_, fun _ => continuous_const⟩
    intro t
    refine (condExp_congr_ae (Lp.coeFn_zero ℝ 2 P)).trans ?_ |>.symm
    exact EventuallyEq.of_eq condExp_zero
  add_mem' := by
    rintro u v ⟨Y, hY, hcY⟩ ⟨Z, hZ, hcZ⟩
    refine ⟨fun t ω => Y t ω + Z t ω, ?_, fun ω => (hcY ω).add (hcZ ω)⟩
    intro t
    have h := (condExp_congr_ae (Lp.coeFn_add u v)).trans
      (condExp_add ((Lp.memLp u).integrable (by norm_num))
        ((Lp.memLp v).integrable (by norm_num)) (F.filtration t))
    have h' : (fun ω => Y t ω + Z t ω) =ᵐ[P]
        P[(u : Ω → ℝ) | F.filtration t] + P[(v : Ω → ℝ) | F.filtration t] := by
      filter_upwards [hY t, hZ t] with ω h₁ h₂
      rw [h₁, h₂]
      rfl
    exact h'.trans h.symm
  smul_mem' := by
    rintro a u ⟨Y, hY, hcY⟩
    refine ⟨fun t ω => a * Y t ω, ?_, fun ω => continuous_const.mul (hcY ω)⟩
    intro t
    have h := (condExp_congr_ae (Lp.coeFn_smul a u)).trans
      (condExp_smul a (u : Ω → ℝ) (F.filtration t))
    have h' : (fun ω => a * Y t ω) =ᵐ[P] a • P[(u : Ω → ℝ) | F.filtration t] := by
      filter_upwards [hY t] with ω hω
      change a * Y t ω = a * _
      rw [hω]
    exact h'.trans h.symm

theorem WhiteNoise.elementary_terminal_mem_continuousCondExp (W : WhiteNoise F)
    (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A) :
    W.walshIntegral.integral (PredictableL2.elementary r A hA) ∈ F.continuousCondExp := by
  obtain ⟨Y, _, heq, hcont⟩ := W.exists_continuous_walsh_elementary r A hA
  exact ⟨Y, heq, hcont⟩

end SBM

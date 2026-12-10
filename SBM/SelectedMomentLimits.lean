import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped Topology ENNReal

namespace SBM

/-- A uniform first-moment bound for nonnegative observations passes
through almost sure convergence. -/
theorem nonneg_integral_le_of_ae_limit {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hf : ∀ n, Integrable (f n) Q) (hfn : ∀ n, 0 ≤ᵐ[Q] f n)
    (hg : AEStronglyMeasurable g Q) (hgn : 0 ≤ᵐ[Q] g)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ ω, f n ω ∂Q) ≤ C) :
    Integrable g Q ∧ (∫ ω, g ω ∂Q) ≤ C := by
  have hAe := hlim.mono fun ω hw => ((ENNReal.continuous_ofReal.tendsto (g ω)).comp hw).liminf_eq
  have hLi : (∫⁻ ω, ENNReal.ofReal (g ω) ∂Q) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂Q :=
        lintegral_congr_ae (hAe.mono fun _ h => h.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂Q) atTop :=
        lintegral_liminf_le' (fun n => (hf n).aemeasurable.ennreal_ofReal)
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hfn n)]
        exact ENNReal.ofReal_le_ofReal (hbound n))
  have hgi := (lintegral_ofReal_ne_top_iff_integrable hg hgn).mp
    (lt_of_le_of_lt hLi ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hgn, ENNReal.ofReal_le_ofReal_iff hC] at hLi
  exact ⟨hgi, hLi⟩

/-- A lower bound on a nonnegative first moment also passes to the
limit when the approximants have a common second-moment bound. -/
theorem le_integral_of_ae_limit_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {c C : ℝ}
    (hf : ∀ n, Integrable (f n) Q) (hfn : ∀ n, 0 ≤ᵐ[Q] f n)
    (hg : Integrable g Q) (hgn : 0 ≤ᵐ[Q] g)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hfi : ∀ n, Integrable (fun ω => f n ω ^ 2) Q)
    (hsecond : ∀ n, (∫ ω, f n ω ^ 2 ∂Q) ≤ C)
    (hlower : ∀ n, c ≤ ∫ ω, f n ω ∂Q) :
    c ≤ ∫ ω, g ω ∂Q := by
  have hcut (R : ℝ) (hR : 0 < R) : c - C / R ≤ ∫ ω, g ω ∂Q := by
    let T (n : ℕ) (ω : Ω) := min (f n ω) R
    let S (ω : Ω) := min (g ω) R
    have hTi (n : ℕ) : Integrable (T n) Q := (hf n).inf (integrable_const _)
    have hSi : Integrable S Q := hg.inf (integrable_const _)
    have ht : Tendsto (fun n => ∫ ω, T n ω ∂Q) atTop (𝓝 (∫ ω, S ω ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => R)
        (fun n => (hTi n).aestronglyMeasurable) (integrable_const R) ?_ ?_
      · intro n
        filter_upwards [hfn n] with ω hω
        change ‖min (f n ω) R‖ ≤ R
        rw [Real.norm_of_nonneg (le_min hω hR.le)]
        exact min_le_right _ _
      · exact hlim.mono fun ω hω => hω.min tendsto_const_nhds
    have htail (n : ℕ) : (∫ ω, f n ω ∂Q) ≤ (∫ ω, T n ω ∂Q) + C / R := by
      have he (z : ℝ) (hz : 0 ≤ z) : z ≤ min z R + z ^ 2 / R := by
        by_cases hr : z ≤ R
        · rw [min_eq_left hr]
          exact le_add_of_nonneg_right (div_nonneg (sq_nonneg z) hR.le)
        · rw [min_eq_right (le_of_not_ge hr)]
          have hh : z ≤ z ^ 2 / R :=
            (le_div_iff₀ hR).2 (by
              rw [pow_two]
              exact mul_le_mul_of_nonneg_left (le_of_not_ge hr) hz)
          exact hh.trans (le_add_of_nonneg_left hR.le)
      have hi := integral_mono_ae (hf n) ((hTi n).add ((hfi n).div_const R))
        ((hfn n).mono fun ω hω => he (f n ω) hω)
      change _ ≤ ∫ ω, T n ω + f n ω ^ 2 / R ∂Q at hi
      rw [integral_add (hTi n) ((hfi n).div_const R), integral_div] at hi
      exact hi.trans (add_le_add_left (div_le_div_of_nonneg_right (hsecond n) hR.le) _)
    have hEventually : ∀ᶠ n : ℕ in atTop, c - C / R ≤ ∫ ω, T n ω ∂Q :=
      Eventually.of_forall fun n => sub_le_iff_le_add.mpr ((hlower n).trans (htail n))
    have hS : c - C / R ≤ ∫ ω, S ω ∂Q := ge_of_tendsto ht hEventually
    exact hS.trans (integral_mono hSi hg (fun _ => min_le_left _ _))
  have hLim : Tendsto (fun R : ℝ => c - C / R) atTop (𝓝 (c - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id))
  simpa only [sub_zero] using le_of_tendsto hLim (eventually_gt_atTop (0 : ℝ) |>.mono hcut)

end SBM

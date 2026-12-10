import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SBM

/-- A nonnegative conditional expectation identity extends from
increasing truncations when the limiting earlier test is integrable.
This also gives integrability of the later test. -/
theorem condExp_of_monotone_nonneg_limits
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y : ℕ → Ω → ℝ} {x y : Ω → ℝ}
    (hXi : ∀ n, Integrable (X n) Q) (hYi : ∀ n, Integrable (Y n) Q)
    (hce : ∀ n, Q[X n | m] =ᵐ[Q] Y n)
    (hX : ∀ᵐ ω ∂Q, 0 ≤ X 0 ω ∧ Monotone (fun n => X n ω) ∧ Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (hY : ∀ᵐ ω ∂Q, 0 ≤ Y 0 ω ∧ Monotone (fun n => Y n ω) ∧ Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (hxm : AEStronglyMeasurable[mΩ] x Q) (hym : StronglyMeasurable[m] y) (hyi : Integrable y Q) :
    Integrable x Q ∧ Q[x | m] =ᵐ[Q] y := by
  have hn₀ {V : ℕ → Ω → ℝ} {v : Ω → ℝ}
      (hV : ∀ᵐ ω ∂Q, 0 ≤ V 0 ω ∧ Monotone (fun n => V n ω) ∧
        Tendsto (fun n => V n ω) atTop (𝓝 (v ω))) :
      ∀ᵐ ω ∂Q, (∀ n, 0 ≤ V n ω ∧ V n ω ≤ v ω) ∧ 0 ≤ v ω := by
    filter_upwards [hV] with ω h
    have hb (n : ℕ) : V n ω ≤ v ω :=
      ge_of_tendsto (f := fun k : ℕ => V k ω) h.2.2 (show ∀ᶠ k : ℕ in atTop, V n ω ≤ V k ω from
        eventually_atTop.mpr ⟨n, fun _ hk => h.2.1 hk⟩)
    exact ⟨fun n => ⟨h.1.trans (h.2.1 (Nat.zero_le n)), hb n⟩, h.1.trans (hb 0)⟩
  have hXB := hn₀ hX
  have hYB := hn₀ hY
  have hXL := lintegral_tendsto_of_tendsto_of_monotone (μ := Q)
    (fun n => (hXi n).aemeasurable.ennreal_ofReal)
    (hX.mono fun ω hw => fun _ _ hij => ENNReal.ofReal_le_ofReal (hw.2.1 hij))
    (hX.mono fun ω hw => (ENNReal.continuous_ofReal.tendsto (x ω)).comp hw.2.2)
  have hYL := lintegral_tendsto_of_tendsto_of_monotone (μ := Q)
    (fun n => (hYi n).aemeasurable.ennreal_ofReal)
    (hY.mono fun ω hw => fun _ _ hij => ENNReal.ofReal_le_ofReal (hw.2.1 hij))
    (hY.mono fun ω hw => (ENNReal.continuous_ofReal.tendsto (y ω)).comp hw.2.2)
  have hL (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (X n ω) ∂Q) = ∫⁻ ω, ENNReal.ofReal (Y n ω) ∂Q := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hXi n) (hXB.mono fun _ h => (h.1 n).1),
      ← ofReal_integral_eq_lintegral_ofReal (hYi n) (hYB.mono fun _ h => (h.1 n).1),
      ← integral_condExp (f := X n) hm, integral_congr_ae (hce n)]
  simp_rw [hL] at hXL
  have he := tendsto_nhds_unique hXL hYL
  have hxi : Integrable x Q := (lintegral_ofReal_ne_top_iff_integrable hxm (hXB.mono fun _ h => h.2)).mp
    (he ▸ (lintegral_ofReal_ne_top_iff_integrable hyi.aestronglyMeasurable
      (hYB.mono fun _ h => h.2)).mpr hyi)
  refine ⟨hxi, ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hxi (fun _ _ _ => hyi.integrableOn) ?_
    hym.aestronglyMeasurable
  intro E hE _
  have hT {V : ℕ → Ω → ℝ} {v : Ω → ℝ} (hi : ∀ n, Integrable (V n) Q) (hvi : Integrable v Q)
      (hV : ∀ᵐ ω ∂Q, 0 ≤ V 0 ω ∧ Monotone (fun n => V n ω) ∧
        Tendsto (fun n => V n ω) atTop (𝓝 (v ω))) :
      Tendsto (fun n => ∫ ω in E, V n ω ∂Q) atTop (𝓝 (∫ ω in E, v ω ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence v (fun n => (hi n).integrableOn.aestronglyMeasurable)
      hvi.integrableOn (fun n => ?_) (ae_restrict_of_ae (hV.mono fun _ h => h.2.2))
    exact ae_restrict_of_ae ((hn₀ hV).mono fun ω h => by
      rw [Real.norm_of_nonneg (h.1 n).1]
      exact (h.1 n).2)
  have hxE := hT hXi hxi hX
  have hyE := hT hYi hyi hY
  have he (n : ℕ) : (∫ ω in E, X n ω ∂Q) = ∫ ω in E, Y n ω ∂Q :=
    (setIntegral_condExp hm (hXi n) hE).symm.trans
      (integral_congr_ae (ae_restrict_of_ae (hce n)))
  simp_rw [he] at hxE
  exact tendsto_nhds_unique hyE hxE


/-- The limiting later integral may initially be extended-valued.
The conditional transport of its bounded approximations forces it
to be finite almost surely. -/
theorem condExp_toReal_of_monotone_nonneg_limits
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y : ℕ → Ω → ℝ} {x : Ω → ℝ≥0∞} {y : Ω → ℝ}
    (hXi : ∀ n, Integrable (X n) Q) (hYi : ∀ n, Integrable (Y n) Q)
    (hce : ∀ n, Q[X n | m] =ᵐ[Q] Y n)
    (hX : ∀ᵐ ω ∂Q, 0 ≤ X 0 ω ∧ Monotone (fun n => X n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop (𝓝 (x ω)))
    (hY : ∀ᵐ ω ∂Q, 0 ≤ Y 0 ω ∧ Monotone (fun n => Y n ω) ∧ Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (hxm : @AEMeasurable Ω ℝ≥0∞ _ mΩ x Q) (hym : StronglyMeasurable[m] y) (hyi : Integrable y Q) :
    (∀ᵐ ω ∂Q, x ω < ∞) ∧ Integrable (fun ω => (x ω).toReal) Q ∧
      Q[(fun ω => (x ω).toReal) | m] =ᵐ[Q] y := by
  have hXL := lintegral_tendsto_of_tendsto_of_monotone (μ := Q)
    (fun n => (hXi n).aemeasurable.ennreal_ofReal)
    (hX.mono fun ω hw _ _ hij => ENNReal.ofReal_le_ofReal (hw.2.1 hij))
    (hX.mono fun _ hw => hw.2.2)
  have hYL := lintegral_tendsto_of_tendsto_of_monotone (μ := Q)
    (fun n => (hYi n).aemeasurable.ennreal_ofReal)
    (hY.mono fun ω hw _ _ hij => ENNReal.ofReal_le_ofReal (hw.2.1 hij))
    (hY.mono fun ω hw => (ENNReal.continuous_ofReal.tendsto (y ω)).comp hw.2.2)
  have hL (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (X n ω) ∂Q) = ∫⁻ ω, ENNReal.ofReal (Y n ω) ∂Q := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hXi n) (hX.mono fun _ h => h.1.trans (h.2.1 (Nat.zero_le n))),
      ← ofReal_integral_eq_lintegral_ofReal (hYi n) (hY.mono fun _ h => h.1.trans (h.2.1 (Nat.zero_le n))),
      ← integral_condExp (f := X n) hm, integral_congr_ae (hce n)]
  simp_rw [hL] at hXL
  have he := tendsto_nhds_unique hXL hYL
  have hFin := @ae_lt_top' Ω mΩ Q x hxm (he ▸ hyi.lintegral_lt_top.ne)
  refine ⟨hFin, condExp_of_monotone_nonneg_limits (mΩ := mΩ) hm hXi hYi hce ?_ hY
    hxm.ennreal_toReal.aestronglyMeasurable hym hyi⟩
  filter_upwards [hX, hFin] with ω hw hf
  refine ⟨hw.1, hw.2.1, ?_⟩
  have ht := (ENNReal.tendsto_toReal hf.ne).comp hw.2.2
  convert ht using 1
  funext n
  exact (ENNReal.toReal_ofReal (hw.1.trans (hw.2.1 (Nat.zero_le n)))).symm

end SBM

import SBM.ConditionalNonnegativeLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

private theorem tendsto_lowerClip_nat (K x : ℝ) :
    Tendsto (fun n : ℕ => max (-(K + n)) x) atTop (𝓝 x) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-x - K)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun k hk => ?_⟩)
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
  exact (max_eq_right (by linarith)).symm

/-- A uniform lower bound for expectations of lower-clipped rewards
implies integrability when the original reward is bounded above. -/
theorem integrable_reward_of_clipped_lower_mean
    {X : Ω → ℝ} (hX : Measurable X) {K L : ℝ} (hK : 0 ≤ K) (hXB : ∀ ω, X ω ≤ K)
    (hL : ∀ n : ℕ, L ≤ ∫ ω, max (-(K + n)) (X ω) ∂Q) :
    Integrable X Q := by
  let Z (n : ℕ) (ω : Ω) := K - max (-(K + n)) (X ω)
  have hZ (n : ℕ) : Measurable (Z n) := (measurable_const.max hX).const_sub _
  have hZ₀ (n : ℕ) (ω : Ω) : 0 ≤ Z n ω :=
    sub_nonneg.mpr (max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hXB ω))
  have hi (n : ℕ) : Integrable (fun ω => max (-(K + n)) (X ω)) Q := by
    refine (integrable_const (K + n : ℝ)).mono' (measurable_const.max hX).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) ((hXB ω).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))⟩
  have hZi (n : ℕ) : Integrable (Z n) Q := (integrable_const K).sub (hi n)
  have hZmon (ω : Ω) : Monotone (fun n => Z n ω) := by
    intro i j hij
    exact sub_le_sub_left (max_le_max_right _ (neg_le_neg (add_le_add_left (Nat.cast_le.mpr hij) K))) _
  have hLim (ω : Ω) : Tendsto (fun n => Z n ω) atTop (𝓝 (K - X ω)) :=
    tendsto_const_nhds.sub (tendsto_lowerClip_nat K (X ω))
  have hBound (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (Z n ω) ∂Q) ≤ ENNReal.ofReal (K - L) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hZi n) (ae_of_all _ (hZ₀ n))]
    change ENNReal.ofReal (∫ ω, K - max (-(K + n)) (X ω) ∂Q) ≤ _
    rw [integral_sub (integrable_const K) (hi n), integral_const, measureReal_univ_eq_one, one_smul]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hL n) _)
  have ht := lintegral_tendsto_of_tendsto_of_monotone (μ := Q)
    (fun n => (hZ n).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun ω _ _ hij => ENNReal.ofReal_le_ofReal (hZmon ω hij))
    (ae_of_all _ fun ω => (ENNReal.continuous_ofReal.tendsto (K - X ω)).comp (hLim ω))
  have hTop : (∫⁻ ω, ENNReal.ofReal (K - X ω) ∂Q) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' ht hBound)
  have hKi : Integrable (fun ω => K - X ω) Q :=
    (lintegral_ofReal_ne_top_iff_integrable (hX.const_sub K).aestronglyMeasurable
      (ae_of_all _ fun ω => sub_nonneg.mpr (hXB ω))).mp hTop
  exact ((integrable_const K).sub hKi).congr (ae_of_all _ fun ω => by
    simp only [Pi.sub_apply]; ring)

/-- A conditional lower bound on an earlier event survives removal
of the lower clip from an integrable reward. -/
theorem condExp_reward_ge_of_clipped
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ} (hXi : Integrable X Q)
    {K L : ℝ} (hK : 0 ≤ K)
    {G : Set Ω} (hG : MeasurableSet[m] G)
    (hClip : ∀ n : ℕ, ∀ᵐ ω ∂Q, ω ∈ G →
      L ≤ Q[(fun ω => max (-(K + n)) (X ω)) | m] ω) :
    ∀ᵐ ω ∂Q, ω ∈ G → L ≤ Q[X | m] ω := by
  letI : MeasurableSpace Ω := mΩ
  let Y := Q[X | m]
  let L₀ := G.indicator (fun _ : Ω => L)
  let Y₀ := G.indicator Y
  have hG' := hm _ hG
  have hLm : StronglyMeasurable[m] L₀ := stronglyMeasurable_const.indicator hG
  have hYm : StronglyMeasurable[m] Y₀ := stronglyMeasurable_condExp.indicator hG
  have hLi : Integrable L₀ Q := (integrable_const L).indicator hG'
  have hYi : Integrable Y₀ Q := integrable_condExp.indicator hG'
  have hCl (n : ℕ) (ω : Ω) : |max (-(K + n)) (X ω)| ≤ |X ω| := by
    refine abs_le.mpr ⟨(neg_abs_le (X ω)).trans (le_max_right _ _), ?_⟩
    exact max_le ((neg_nonpos.mpr (by positivity : 0 ≤ K + n)).trans (abs_nonneg _)) (le_abs_self _)
  have hi (n : ℕ) : Integrable (fun ω => max (-(K + n)) (X ω)) Q :=
    hXi.abs.mono' (aemeasurable_const.max hXi.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hCl n ω)
  have hr : L₀ ≤ᵐ[Q] Y₀ := by
    apply ae_le_of_ae_le_trim (hm := hm)
    refine ae_le_of_forall_setIntegral_le (hLi.trim hm hLm) (hYi.trim hm hYm) ?_
    intro E hE _
    rw [← setIntegral_trim hm hLm hE, ← setIntegral_trim hm hYm hE]
    simp only [L₀, Y₀, integral_indicator hG', Measure.restrict_restrict hG']
    have hEG : MeasurableSet[m] (G ∩ E) := hG.inter hE
    rw [setIntegral_condExp hm hXi hEG]
    have hL (n : ℕ) : (∫ ω in G ∩ E, L ∂Q) ≤
        ∫ ω in G ∩ E, max (-(K + n)) (X ω) ∂Q := by
      rw [← setIntegral_condExp hm (hi n) hEG]
      exact integral_mono_ae (integrable_const L) integrable_condExp.integrableOn
        (by
          filter_upwards [ae_restrict_of_ae (hClip n), ae_restrict_mem (hm _ hEG)] with ω he hω
          exact he hω.1)
    have ht := tendsto_integral_of_dominated_convergence (μ := Q.restrict (G ∩ E)) (fun ω => |X ω|)
      (fun n => (hi n).integrableOn.aestronglyMeasurable) hXi.abs.integrableOn
      (fun n => ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hCl n ω)
      (ae_of_all _ fun ω => tendsto_lowerClip_nat K (X ω))
    exact ge_of_tendsto' ht hL
  filter_upwards [hr] with ω he hω
  simpa only [L₀, Y₀, indicator_of_mem hω] using he

end SBM

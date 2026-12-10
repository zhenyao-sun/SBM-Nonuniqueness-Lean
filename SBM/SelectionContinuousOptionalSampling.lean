import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace SBM.SelectionContinuousOptionalSampling

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
variable {F : Filtration ℝ m₀}

/-- The upward rounded stopping time, with the original deterministic cap.
Integer rungs also handle negative observation times. -/
noncomputable def roundUp (T : ℝ) (τ : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  min T ((⌈τ ω*((n : ℝ)+1)⌉ : ℤ) / ((n : ℝ)+1))

theorem roundUp_isStoppingTime {τ : Ω → ℝ} (hτ : IsStoppingTime F τ)
    (T : ℝ) (n : ℕ) : IsStoppingTime F (roundUp T τ n) := by
  intro r
  let d : ℝ := (n : ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  by_cases hr : T ≤ r
  · simpa only [roundUp, min_le_iff, hr, true_or, setOf_true] using
      (@MeasurableSet.univ Ω (F r))
  · have hq : (⌊r*d⌋ : ℤ) / d ≤ r := (div_le_iff₀ hd).mpr (Int.floor_le _)
    have he : {ω | roundUp T τ n ω ≤ r} = {ω | τ ω ≤ (⌊r*d⌋ : ℤ) / d} := by
      ext ω
      change min T ((⌈τ ω*d⌉ : ℤ) / d) ≤ r ↔ τ ω ≤ (⌊r*d⌋ : ℤ) / d
      simp only [min_le_iff,hr,false_or]
      rw [div_le_iff₀ hd,le_div_iff₀ hd,← Int.le_floor,Int.ceil_le]
    rw [he]
    exact F.mono hq _ (hτ _)

omit m₀ in
theorem roundUp_countable (T : ℝ) (τ : Ω → ℝ) (n : ℕ) :
    (range (roundUp T τ n)).Countable := by
  refine (countable_range (fun z : ℤ => min T ((z : ℝ)/((n : ℝ)+1)))).mono ?_
  rintro _ ⟨ω,rfl⟩
  exact ⟨⌈τ ω*((n : ℝ)+1)⌉,rfl⟩

omit m₀ in
theorem le_roundUp {T : ℝ} {τ : Ω → ℝ} (hT : ∀ ω, τ ω ≤ T) (n : ℕ) (ω : Ω) :
    τ ω ≤ roundUp T τ n ω := by
  refine le_min (hT ω) ((le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr ?_)
  exact Int.le_ceil _

omit m₀ in
theorem roundUp_tendsto {T : ℝ} {τ : Ω → ℝ} (hT : ∀ ω, τ ω ≤ T) (ω : Ω) :
    Tendsto (fun n => roundUp T τ n ω) atTop (𝓝 (τ ω)) := by
  have h : Tendsto (fun n : ℕ => τ ω + 1/((n : ℝ)+1)) atTop (𝓝 (τ ω)) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (τ ω)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => le_roundUp hT n ω) (fun n => ?_)
  refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr ?_)
  have hh := Int.ceil_lt_add_one (τ ω*((n : ℝ)+1))
  calc
    _ ≤ τ ω*((n : ℝ)+1)+1 := hh.le
    _ = _ := by field_simp

/-- Optional sampling at a real bounded stopping time for a continuous
martingale. Countable upward approximations are uniformly integrable
because all their sampled values are conditional expectations at the same cap. -/
theorem stoppedValue_ae_eq_condExp [IsFiniteMeasure P]
    {M : ℝ → Ω → ℝ} (hM : Martingale M F P) (hMc : ∀ ω, Continuous (fun t => M t ω))
    {τ : Ω → ℝ} (hτ : IsStoppingTime F τ) {T : ℝ} (hT : ∀ ω, τ ω ≤ T) :
    stoppedValue M τ =ᵐ[P] P[M T|hτ.measurableSpace] := by
  let ρ (n : ℕ) := roundUp T τ n
  have hρ (n : ℕ) : IsStoppingTime F (ρ n) := roundUp_isStoppingTime hτ T n
  have hρT (n : ℕ) (ω : Ω) : ρ n ω ≤ T := min_le_left _ _
  have hmρ (n : ℕ) : (hρ n).measurableSpace ≤ m₀ := (hρ n).measurableSpace_le
  let V (n : ℕ) := stoppedValue M (ρ n)
  let V₀ := stoppedValue M τ
  have hVe (n : ℕ) : V n =ᵐ[P] P[M T|(hρ n).measurableSpace] :=
    hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hρ n) (hρT n)
      (roundUp_countable T τ n)
  have hUi : UniformIntegrable V 1 P :=
    ((hM.integrable T).uniformIntegrable_condExp hmρ).ae_eq (fun n => (hVe n).symm)
  have hProg := hM.adapted.progMeasurable_of_continuous hMc
  have hV₀m : Measurable[hτ.measurableSpace] V₀ := measurable_stoppedValue hProg hτ
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (V₀ ω)) :=
    ae_of_all _ fun ω => (hMc ω).continuousAt.tendsto.comp (roundUp_tendsto hT ω)
  have hb : eLpNorm V₀ 1 P ≤ eLpNorm (M T) 1 P := by
    refine (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm hUi.1 V₀ hlim).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
      (eLpNorm_congr_ae (hVe n)).trans_le (eLpNorm_one_condExp_le_eLpNorm (M T)))
  have hV₀i : MemLp V₀ 1 P :=
    ⟨(hV₀m.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable,
      hb.trans_lt (memLp_one_iff_integrable.mpr (hM.integrable T)).2⟩
  have hLp := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hUi.1 hV₀i hUi.2.1 hlim
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hM.integrable T)
    (fun _ _ _ => (memLp_one_iff_integrable.mp hV₀i).integrableOn) ?_ hV₀m.aestronglyMeasurable
  intro S hS _
  have hs (n : ℕ) : MeasurableSet[(hρ n).measurableSpace] S :=
    hτ.measurableSpace_mono (hρ n) (le_roundUp hT n) S hS
  have hSeq (n : ℕ) : (∫ ω in S, V n ω ∂P) = ∫ ω in S, M T ω ∂P := by
    rw [setIntegral_congr_ae (hmρ n S (hs n)) ((hVe n).mono fun _ hw _ => hw)]
    exact setIntegral_condExp (hmρ n) (hM.integrable T) (hs n)
  have hLimS := tendsto_setIntegral_of_L1' V₀ (memLp_one_iff_integrable.mp hV₀i)
    (Eventually.of_forall fun n => integrable_condExp.congr (hVe n).symm) hLp S
  exact tendsto_nhds_unique hLimS (by simpa only [hSeq] using tendsto_const_nhds)

/-- A continuous martingale stopped at any real stopping time remains a martingale.
Only the deterministically bounded stops `s ∧ τ` and `t ∧ τ` are sampled. -/
theorem stoppedProcess_martingale [IsFiniteMeasure P]
    {M : ℝ → Ω → ℝ} (hM : Martingale M F P) (hMc : ∀ ω, Continuous (fun t => M t ω))
    {τ : Ω → ℝ} (hτ : IsStoppingTime F τ) :
    Martingale (stoppedProcess M τ) F P := by
  have hProg := hM.adapted.progMeasurable_of_continuous hMc
  refine ⟨hProg.adapted_stoppedProcess hτ,?_⟩
  intro s t hst
  let σ (ω : Ω) := min (τ ω) s
  let π (ω : Ω) := min (τ ω) t
  have hσ := hτ.min_const s
  have hπ := hτ.min_const t
  have hs := stoppedValue_ae_eq_condExp hM hMc hσ (fun ω => (min_le_right _ _).trans hst)
  have ht := stoppedValue_ae_eq_condExp hM hMc hπ (fun _ => min_le_right _ _)
  let U := stoppedValue M σ
  let V := stoppedValue M π
  have hiU : Integrable U P := integrable_condExp.congr hs.symm
  have hiV : Integrable V P := integrable_condExp.congr ht.symm
  have hUs : StronglyMeasurable[F s] U := stronglyMeasurable_stoppedValue_of_le hProg hσ
    (fun _ => min_le_right _ _)
  have hEq : U =ᵐ[P] P[V|F s] := ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hiV
    (fun _ _ _ => hiU.integrableOn) ?_ hUs.aestronglyMeasurable
  · change P[stoppedProcess M τ t|F s] =ᵐ[P] stoppedProcess M τ s
    simpa only [U,V,σ,π,stoppedValue,stoppedProcess,min_comm] using hEq.symm
  intro S hS _
  let E : Set Ω := {ω | τ ω ≤ s}
  let S₀ := S ∩ E
  let S₁ := S \ E
  have hE : MeasurableSet[F s] E := hτ s
  have hS₀ : MeasurableSet[F s] S₀ := hS.inter hE
  have hS₁ : MeasurableSet[F s] S₁ := hS.diff hE
  have hS₁σ : MeasurableSet[hσ.measurableSpace] S₁ := by
    intro r
    by_cases hr : s ≤ r
    · have he : S₁ ∩ {ω | σ ω ≤ r} = S₁ :=
        inter_eq_left.mpr fun ω _ => (min_le_right _ _).trans hr
      rw [he]
      exact F.mono hr S₁ hS₁
    · have he : S₁ ∩ {ω | σ ω ≤ r} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hw => by
        have hω : s < τ ω := lt_of_not_ge hw.1.2
        have hr' : s ≤ r := (min_eq_right hω.le).symm.le.trans hw.2
        exact hr hr'
      rw [he]
      exact @MeasurableSet.empty Ω (F r)
  have hS₁π : MeasurableSet[hπ.measurableSpace] S₁ :=
    hσ.measurableSpace_mono hπ (fun _ => min_le_min_left _ hst) _ hS₁σ
  have he₁ : (∫ ω in S₁, U ω ∂P) = ∫ ω in S₁, V ω ∂P := by
    rw [setIntegral_congr_ae (F.le s _ hS₁) (hs.mono fun _ hw _ => hw),
      setIntegral_congr_ae (F.le s _ hS₁) (ht.mono fun _ hw _ => hw),
      setIntegral_condExp hσ.measurableSpace_le (hM.integrable t) hS₁σ,
      setIntegral_condExp hπ.measurableSpace_le (hM.integrable t) hS₁π]
  have he₀ : (∫ ω in S₀, U ω ∂P) = ∫ ω in S₀, V ω ∂P := by
    refine setIntegral_congr_fun (F.le s _ hS₀) fun ω hw => ?_
    have hω : τ ω ≤ s := hw.2
    simp only [U,V,σ,π,stoppedValue,min_eq_left hω,min_eq_left (hω.trans hst)]
  have hu : S₀ ∪ S₁ = S := by
    ext ω
    simp only [S₀,S₁,mem_union,mem_inter_iff,mem_diff]
    tauto
  have hd : Disjoint S₀ S₁ := disjoint_left.mpr fun _ h₀ h₁ => h₁.2 h₀.2
  rw [← hu,setIntegral_union hd (F.le s _ hS₁) hiU.integrableOn hiU.integrableOn,
    setIntegral_union hd (F.le s _ hS₁) hiV.integrableOn hiV.integrableOn,he₀,he₁]

end SBM.SelectionContinuousOptionalSampling

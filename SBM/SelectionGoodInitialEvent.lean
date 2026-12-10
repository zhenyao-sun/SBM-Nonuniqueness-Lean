import SBM.SelectionSourceTruncation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set

namespace SBM.SelectionGoodInitialEvent

open SBM.SelectionSourceTruncation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The two signed interval masses add, and the centered mass noise
contributes only its bracket to the second-moment bound. The measure
may already be restricted to a selection event. -/
theorem paired_mass_moments {m c : ℝ} {M S N : Ω → ℝ}
    (hS : Measurable S) (hSrange : ∀ ω, 0 ≤ S ω ∧ S ω ≤ 2 * m)
    (hSmean : c * m * μ.real univ ≤ ∫ ω, S ω ∂μ)
    (hN : MemLp N 2 μ) (hNcenter : (∫ ω, N ω ∂μ) = 0)
    (hbracket : (∫ ω, N ω ^ 2 ∂μ) ≤ 2 * m ^ 2 * μ.real univ)
    (hmass : M =ᵐ[μ] S + N) :
    MemLp M 2 μ ∧ c * m * μ.real univ ≤ (∫ ω, M ω ∂μ) ∧
      (∫ ω, M ω ^ 2 ∂μ) ≤ 12 * m ^ 2 * μ.real univ := by
  have hS2 : Integrable (fun ω => S ω ^ 2) μ :=
    (integrable_const ((2 * m) ^ 2)).mono' (hS.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hSrange ω).1 (hSrange ω).2 2)
  have hSLp := (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).2 hS2
  have hMLp := (memLp_congr_ae hmass).mpr (hSLp.add hN)
  refine ⟨hMLp, ?_, ?_⟩
  · rw [integral_congr_ae hmass]
    change _ ≤ ∫ ω, S ω + N ω ∂μ
    rw [integral_add (hSLp.integrable one_le_two) (hN.integrable one_le_two), hNcenter, add_zero]
    exact hSmean
  · have h₁ : (∫ ω, S ω ^ 2 ∂μ) ≤ (2 * m) ^ 2 * μ.real univ := by
      have h := integral_mono hS2 (integrable_const ((2 * m) ^ 2))
        (fun ω => pow_le_pow_left₀ (hSrange ω).1 (hSrange ω).2 2)
      simpa [measureReal_def, mul_comm] using h
    calc
      _ ≤ ∫ ω, (2 * S ω ^ 2 + 2 * N ω ^ 2) ∂μ := by
        refine integral_mono_ae hMLp.integrable_sq
          ((hS2.const_mul 2).add (hN.integrable_sq.const_mul 2)) ?_
        filter_upwards [hmass] with ω hω
        change M ω = S ω + N ω at hω
        rw [hω]
        nlinarith [sq_nonneg (S ω - N ω)]
      _ = 2 * (∫ ω, S ω ^ 2 ∂μ) + 2 * (∫ ω, N ω ^ 2 ∂μ) := by
        have h := integral_add (hS2.const_mul 2) (hN.integrable_sq.const_mul 2)
        simpa only [Pi.add_apply, integral_const_mul] using h
      _ ≤ _ := by nlinarith only [h₁, hbracket]

/-- Exact factor obtained by integrating the bracket estimate on the
one proposal interval. -/
theorem mass_bracket_le {s m P0 : ℝ} (hm : 0 < m) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume s (s + m))
    (h : ∀ v ∈ Icc s (s + m), f v ≤ 2 * m * P0) :
    (∫ v in s..s + m, f v) ≤ 2 * m ^ 2 * P0 := by
  calc
    _ ≤ ∫ _v in s..s + m, (2 * m * P0) :=
      intervalIntegral.integral_mono_on (le_add_of_nonneg_right hm.le)
        hf intervalIntegrable_const h
    _ = _ := by simp [intervalIntegral.integral_const]; ring

/-- Cauchy–Schwarz after restricting to a measurable selection event.
The lower bound has the same probability factor as the input moments. -/
theorem occupationProbability_finite {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : 0 ≤ᵐ[μ] X) (hX₂ : MemLp X 2 μ)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hmean : c * μ.real univ ≤ ∫ ω, X ω ∂μ)
    (hsq : (∫ ω, X ω ^ 2 ∂μ) ≤ K * μ.real univ) :
    ((c / 2) ^ 2 / K) * μ.real univ ≤ μ.real {ω | c / 2 ≤ X ω} := by
  let A := {ω | c / 2 ≤ X ω}
  let P0 := μ.real univ
  have hm0 : 0 ≤ P0 := measureReal_nonneg
  by_cases hp : P0 = 0
  · change _ * P0 ≤ _
    rw [hp, mul_zero]
    exact measureReal_nonneg
  have hp' : 0 < P0 := lt_of_le_of_ne hm0 (fun h => hp h.symm)
  have hA : MeasurableSet A := measurableSet_le measurable_const hX
  have hXi := hX₂.integrable one_le_two
  have hsmall : (∫ ω in Aᶜ, X ω ∂μ) ≤ (c / 2) * P0 := by
    have hb : (∫ ω in Aᶜ, X ω ∂μ) ≤ ∫ _ω in Aᶜ, c / 2 ∂μ :=
      setIntegral_mono_on hXi.integrableOn (integrable_const _).integrableOn hA.compl
        (fun _ hω => le_of_lt (lt_of_not_ge hω))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by positivity))
  have hsplit := integral_add_compl hA hXi
  have hbig : (c / 2) * P0 ≤ ∫ ω in A, X ω ∂μ := by
    change c * P0 ≤ _ at hmean
    linarith
  have hCS := integral_event_le_sqrt_moment hX₂ hX₀ hA
  have hroot : (c / 2) * P0 ≤ Real.sqrt (K * P0) * Real.sqrt (μ.real A) :=
    hbig.trans (hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)))
  have hs := pow_le_pow_left₀ (show 0 ≤ (c / 2) * P0 by positivity) hroot 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hK.le hm0),
    Real.sq_sqrt measureReal_nonneg] at hs
  have hcancel : (c / 2) ^ 2 * P0 ≤ K * μ.real A := by
    apply le_of_mul_le_mul_right _ hp'
    nlinarith only [hs]
  change ((c / 2) ^ 2 / K) * P0 ≤ μ.real A
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hK).2 (by simpa only [mul_comm K] using hcancel)

omit [IsFiniteMeasure μ] in
/-- Markov loss for a finite, possibly restricted, measure. -/
theorem markov_loss {X : Ω → ℝ} (hX : Integrable X μ) (hX₀ : 0 ≤ᵐ[μ] X)
    {a : ℝ} (ha : 0 < a) : μ.real {ω | a < X ω} ≤ (∫ ω, X ω ∂μ) / a := by
  have hi : Integrable (fun ω => X ω / a) μ := hX.div_const _
  have hn : ∀ᵐ ω ∂μ, 0 ≤ X ω / a := hX₀.mono fun _ h => div_nonneg h ha.le
  have h := hi.measure_le_integral hn (s := {ω | a < X ω}) (fun ω hω =>
    (le_div_iff₀ ha).2 (by simpa only [one_mul] using le_of_lt (show a < X ω from hω)))
  rw [integral_div] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (integral_nonneg_of_ae hX₀) ha.le))

omit [IsFiniteMeasure μ] in
/-- Uniform loss for a deterministic cutoff, proportional to the
selection probability. -/
theorem cutoff_loss {X : Ω → ℝ} (hX : Integrable X μ) (hX₀ : 0 ≤ᵐ[μ] X)
    {B p a : ℝ} (hB : 0 ≤ B) (hp : 0 < p)
    (hmean : (∫ ω, X ω ∂μ) ≤ B * μ.real univ)
    (ha : 4 * (B + 1) / p ≤ a) :
    μ.real {ω | a < X ω} ≤ p * μ.real univ / 4 := by
  have ha₀ : 0 < a := (by positivity : 0 < 4 * (B + 1) / p).trans_le ha
  have hh := (div_le_iff₀ hp).1 ha
  refine ((markov_loss hX hX₀ ha₀).trans (div_le_div_of_nonneg_right hmean ha₀.le)).trans ?_
  apply (div_le_iff₀ ha₀).2
  have hr := mul_le_mul_of_nonneg_right hh (show 0 ≤ μ.real univ from measureReal_nonneg)
  nlinarith only [hr, show 0 ≤ μ.real univ from measureReal_nonneg]

/-- Simultaneous good initial event after the two loss estimates. `X`
is the normalized total gap mass, `T` is its normalized exponential
spatial mass, and `Y` is the prefix screen statistic. -/
theorem goodInitialEvent_probability {X T Y : Ω → ℝ}
    (hXm : Measurable X)
    (hX₀ : 0 ≤ᵐ[μ] X) (hT₀ : 0 ≤ᵐ[μ] T) (hY₀ : 0 ≤ᵐ[μ] Y)
    (hX : MemLp X 2 μ) (hT : Integrable T μ) (hY : Integrable Y μ)
    {c K V U a : ℝ} (hc : 0 < c) (hK : 0 < K) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hXmean : c * μ.real univ ≤ ∫ ω, X ω ∂μ)
    (hXsq : (∫ ω, X ω ^ 2 ∂μ) ≤ K * μ.real univ)
    (hTmean : (∫ ω, T ω ∂μ) ≤ V * μ.real univ)
    (hYmean : (∫ ω, Y ω ∂μ) ≤ U * μ.real univ)
    (hXT : ∀ᵐ ω ∂μ, X ω ≤ T ω)
    (haT : 4 * (V + 1) / ((c / 2) ^ 2 / K) ≤ a)
    (haY : 4 * (U + 1) / ((c / 2) ^ 2 / K) ≤ a) :
    (((c / 2) ^ 2 / K) / 2) * μ.real univ ≤
      μ.real {ω | c / 2 ≤ X ω ∧ X ω ≤ a ∧ T ω ≤ a ∧ Y ω ≤ a} := by
  let p := (c / 2) ^ 2 / K
  let A := {ω | c / 2 ≤ X ω}
  let loss := {ω | a < T ω} ∪ {ω | a < Y ω}
  have hp : 0 < p := by dsimp [p]; positivity
  let good := {ω | c / 2 ≤ X ω ∧ X ω ≤ a ∧ T ω ≤ a ∧ Y ω ≤ a}
  have hpack : A \ loss ≤ᵐ[μ] good := hXT.mono fun ω hXTω hω => by
    have ht : T ω ≤ a := le_of_not_gt fun h => hω.2 (Or.inl h)
    have hy : Y ω ≤ a := le_of_not_gt fun h => hω.2 (Or.inr h)
    exact ⟨hω.1, hXTω.trans ht, ht, hy⟩
  have hmono : μ.real (A \ loss) ≤ μ.real good :=
    ENNReal.toReal_mono (measure_ne_top μ good) (measure_mono_ae hpack)
  have hbad := (measureReal_union_le (μ := μ) {ω | a < T ω} {ω | a < Y ω}).trans
    (add_le_add (cutoff_loss hT hT₀ hV hp hTmean haT) (cutoff_loss hY hY₀ hU hp hYmean haY))
  have hbig := occupationProbability_finite hXm hX₀ hX hc hK hXmean hXsq
  have hdiff := le_measureReal_diff (μ := μ) (s₁ := A) (s₂ := loss)
  change (p / 2) * μ.real univ ≤ μ.real good
  linarith

omit [MeasurableSpace Ω] in
/-- Integrate a conditional lower bound exactly over a start-measurable
selection event. The resulting probability factor is the measure of the
selection event under the original law. -/
theorem selection_integral_ge_of_condExp {m₀ : MeasurableSpace Ω} {κ : Measure Ω}
    [IsFiniteMeasure κ] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    {A : Set Ω} (hA : MeasurableSet[g] A) {f : Ω → ℝ}
    (hf : Integrable f κ) {c : ℝ}
    (hbound : ∀ᵐ ω ∂κ.restrict A, c ≤ (κ[f | g]) ω) :
    c * κ.real A ≤ ∫ ω in A, f ω ∂κ := by
  have h := integral_mono_ae (integrable_const c) integrable_condExp.integrableOn hbound
  rw [setIntegral_condExp hg hf hA, setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

omit [MeasurableSpace Ω] in
/-- The corresponding upper conditional bound. -/
theorem selection_integral_le_of_condExp {m₀ : MeasurableSpace Ω} {κ : Measure Ω}
    [IsFiniteMeasure κ] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    {A : Set Ω} (hA : MeasurableSet[g] A) {f : Ω → ℝ}
    (hf : Integrable f κ) {c : ℝ}
    (hbound : ∀ᵐ ω ∂κ.restrict A, (κ[f | g]) ω ≤ c) :
    (∫ ω in A, f ω ∂κ) ≤ c * κ.real A := by
  have h := integral_mono_ae integrable_condExp.integrableOn (integrable_const c) hbound
  rw [setIntegral_condExp hg hf hA, setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The entire good-initial-event probability bound on a selected
interval, integrated over the actual conditional start. The four
conditional estimates may hold almost surely on the selected event. -/
theorem goodInitialEvent_on_selection {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[g] A) {X T Y : Ω → ℝ}
    (hXm : @Measurable Ω ℝ mΩ _ X) (hTm : @Measurable Ω ℝ mΩ _ T)
    (hYm : @Measurable Ω ℝ mΩ _ Y)
    (hX₀ : 0 ≤ᵐ[μ.restrict A] X) (hT₀ : 0 ≤ᵐ[μ.restrict A] T) (hY₀ : 0 ≤ᵐ[μ.restrict A] Y)
    (hX : MemLp X 2 μ) (hT : Integrable T μ) (hY : Integrable Y μ)
    {c K V U a : ℝ} (hc : 0 < c) (hK : 0 < K) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hXmean : ∀ᵐ ω ∂μ.restrict A, c ≤ (μ[X | g]) ω)
    (hXsq : ∀ᵐ ω ∂μ.restrict A, (μ[(fun ω => X ω ^ 2) | g]) ω ≤ K)
    (hTmean : ∀ᵐ ω ∂μ.restrict A, (μ[T | g]) ω ≤ V)
    (hYmean : ∀ᵐ ω ∂μ.restrict A, (μ[Y | g]) ω ≤ U)
    (hXT : ∀ᵐ ω ∂μ.restrict A, X ω ≤ T ω)
    (haT : 4 * (V + 1) / ((c / 2) ^ 2 / K) ≤ a)
    (haY : 4 * (U + 1) / ((c / 2) ^ 2 / K) ≤ a) :
    (((c / 2) ^ 2 / K) / 2) * μ.real A ≤
      μ.real (A ∩ {ω | c / 2 ≤ X ω ∧ X ω ≤ a ∧ T ω ≤ a ∧ Y ω ≤ a}) := by
  let B := {ω | c / 2 ≤ X ω ∧ X ω ≤ a ∧ T ω ≤ a ∧ Y ω ≤ a}
  have hB : MeasurableSet[mΩ] B := (measurableSet_le measurable_const hXm).inter
    ((measurableSet_le hXm measurable_const).inter
      ((measurableSet_le hTm measurable_const).inter (measurableSet_le hYm measurable_const)))
  have h₁ : c * μ.real A ≤ ∫ ω in A, X ω ∂μ :=
    selection_integral_ge_of_condExp hg hA (hX.integrable one_le_two) hXmean
  have h₂ : (∫ ω in A, X ω ^ 2 ∂μ) ≤ K * μ.real A :=
    selection_integral_le_of_condExp hg hA hX.integrable_sq hXsq
  have ht : (∫ ω in A, T ω ∂μ) ≤ V * μ.real A :=
    selection_integral_le_of_condExp hg hA hT hTmean
  have hy : (∫ ω in A, Y ω ∂μ) ≤ U * μ.real A :=
    selection_integral_le_of_condExp hg hA hY hYmean
  have h := goodInitialEvent_probability (mΩ := mΩ) (μ := μ.restrict A) hXm hX₀ hT₀ hY₀
    (hX.mono_measure Measure.restrict_le_self) hT.integrableOn hY.integrableOn
    hc hK hV hU
    (by simpa only [measureReal_restrict_apply_univ] using h₁)
    (by simpa only [measureReal_restrict_apply_univ] using h₂)
    (by simpa only [measureReal_restrict_apply_univ] using ht)
    (by simpa only [measureReal_restrict_apply_univ] using hy) hXT haT haY
  change _ * (μ.restrict A).real univ ≤ (μ.restrict A).real B at h
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply hB, inter_comm] at h
  exact h

/-- Feed the archived mass estimates directly into the normalized
good-event calculation. -/
theorem normalized_paired_mass_moments {m c : ℝ} (hm : 0 < m) {M S N : Ω → ℝ}
    (hS : Measurable S) (hSrange : ∀ ω, 0 ≤ S ω ∧ S ω ≤ 2 * m)
    (hSmean : c * m * μ.real univ ≤ ∫ ω, S ω ∂μ)
    (hN : MemLp N 2 μ) (hNcenter : (∫ ω, N ω ∂μ) = 0)
    (hbracket : (∫ ω, N ω ^ 2 ∂μ) ≤ 2 * m ^ 2 * μ.real univ)
    (hmass : M =ᵐ[μ] S + N) :
    MemLp (fun ω => M ω / m) 2 μ ∧ c * μ.real univ ≤ (∫ ω, M ω / m ∂μ) ∧
      (∫ ω, (M ω / m) ^ 2 ∂μ) ≤ 12 * μ.real univ := by
  obtain ⟨hM, hmean, hsq⟩ := paired_mass_moments hS hSrange hSmean hN hNcenter hbracket hmass
  refine ⟨by simpa only [div_eq_inv_mul] using hM.const_mul m⁻¹, ?_, ?_⟩
  · rw [integral_div]
    exact (le_div_iff₀ hm).2 (by linarith only [hmean])
  · simp_rw [div_pow, integral_div]
    exact (div_le_iff₀ (sq_pos_of_pos hm)).2 (by linarith only [hsq])

/-- Sum the two stopped signed-mass lower bounds under the same
start-measurable selection event. For the minus copy, the input is
the mass after multiplication by its sign. -/
theorem selected_signed_sources_lower {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[g] A) {Splus Sminus : Ω → ℝ}
    (hp : Integrable Splus μ) (hn : Integrable Sminus μ) {cplus cminus m : ℝ}
    (hplus : ∀ᵐ ω ∂μ.restrict A, cplus * m ≤ (μ[Splus | g]) ω)
    (hminus : ∀ᵐ ω ∂μ.restrict A, cminus * m ≤ (μ[Sminus | g]) ω) :
    (cplus + cminus) * m * μ.real A ≤ ∫ ω in A, Splus ω + Sminus ω ∂μ := by
  have h1 := selection_integral_ge_of_condExp hg hA hp hplus
  have h2 := selection_integral_ge_of_condExp hg hA hn hminus
  rw [integral_add hp.integrableOn hn.integrableOn]
  linarith only [h1, h2]

/-- Apply the good-event bound starting with the physical terminal
mass and the exact decomposition into source and centered noise.
The tail statistic is already divided by the step size. -/
theorem goodInitialEvent_of_paired_mass {M S N T Y : Ω → ℝ} {m c V U a : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hM : Measurable M) (hM₀ : 0 ≤ᵐ[μ] M)
    (hS : Measurable S) (hSrange : ∀ ω, 0 ≤ S ω ∧ S ω ≤ 2 * m)
    (hSmean : c * m * μ.real univ ≤ ∫ ω, S ω ∂μ)
    (hN : MemLp N 2 μ) (hNcenter : (∫ ω, N ω ∂μ) = 0)
    (hbracket : (∫ ω, N ω ^ 2 ∂μ) ≤ 2 * m ^ 2 * μ.real univ)
    (hmass : M =ᵐ[μ] S + N)
    (hT₀ : 0 ≤ᵐ[μ] T) (hY₀ : 0 ≤ᵐ[μ] Y) (hT : Integrable T μ) (hY : Integrable Y μ)
    (hTmean : (∫ ω, T ω ∂μ) ≤ V * μ.real univ)
    (hYmean : (∫ ω, Y ω ∂μ) ≤ U * μ.real univ)
    (hMT : ∀ᵐ ω ∂μ, M ω / m ≤ T ω)
    (haT : 4 * (V + 1) / ((c / 2) ^ 2 / 12) ≤ a)
    (haY : 4 * (U + 1) / ((c / 2) ^ 2 / 12) ≤ a) :
    (((c / 2) ^ 2 / 12) / 2) * μ.real univ ≤
      μ.real {ω | (c / 2) * m ≤ M ω ∧ M ω ≤ a * m ∧ T ω ≤ a ∧ Y ω ≤ a} := by
  obtain ⟨hlp, hmean, hsq⟩ :=
    normalized_paired_mass_moments hm hS hSrange hSmean hN hNcenter hbracket hmass
  have h := goodInitialEvent_probability (X := fun ω => M ω / m)
    (hM.div_const m) (hM₀.mono fun _ h => div_nonneg h hm.le) hT₀ hY₀ hlp hT hY
    hc (by norm_num) hV hU hmean hsq hTmean hYmean hMT haT haY
  simp only [le_div_iff₀ hm, div_le_iff₀ hm] at h
  exact h

end SBM.SelectionGoodInitialEvent

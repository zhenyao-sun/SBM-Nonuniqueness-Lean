import SBM.PredictableDensity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : StochasticBasis Ω P}

/-- The rectangle and its event in the filtration at the left endpoint. -/
structure WalshPastRectangle (F : StochasticBasis Ω P) where
  rectangle : Rectangle
  event : Set Ω
  event_past : MeasurableSet[F.filtration rectangle.start] event

noncomputable def WalshPastRectangle.toLp (a : WalshPastRectangle F) :
    Lp ℝ 2 (noiseProductMeasure P) :=
  let g := PredictableL2.elementary a.rectangle a.event a.event_past
  g.squareIntegrable.toLp g.val

theorem WalshPastRectangle.coeFn_toLp (a : WalshPastRectangle F) :
    (a.toLp : Ω × SpaceTime → ℝ) =ᵐ[noiseProductMeasure P]
      (a.event ×ˢ a.rectangle.region).indicator (fun _ ↦ 1) :=
  (PredictableL2.elementary a.rectangle a.event a.event_past).squareIntegrable.coeFn_toLp

/-- Expose the finite elementary approximants from the already constructed
predictable $L^2$ domain. This uses the projection of the closed Walsh graph. -/
theorem WhiteNoise.predictable_mem_closure_elementary_inputSpan
    (W : WhiteNoise F) (g : PredictableL2 F) :
    g.squareIntegrable.toLp g.val ∈ closure
      (Submodule.span ℝ (Set.range (WalshPastRectangle.toLp (F := F))) :
        Set (Lp ℝ 2 (noiseProductMeasure P))) := by
  let S := Submodule.span ℝ (Set.range (WalshPastRectangle.toLp (F := F)))
  have hdom := W.predictable_mem_domain g
  unfold WhiteNoise.walshOperator at hdom
  rw [Submodule.toLinearPMap_domain] at hdom
  obtain ⟨x, hx, hfst⟩ := hdom
  change x.1 = g.squareIntegrable.toLp g.val at hfst
  rw [← hfst]
  refine closure_minimal ?_ (isClosed_closure.preimage continuous_fst) hx
  intro p hp
  apply subset_closure
  change p ∈ Submodule.span ℝ _ at hp
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨r, A, hA, rfl⟩ := h
    exact Submodule.subset_span ⟨⟨r, A, hA⟩, rfl⟩
  | zero => exact S.zero_mem
  | add p q _ _ hp hq => exact S.add_mem hp hq
  | smul a p _ hp => exact S.smul_mem a hp

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_sub_toLp_eq (g : PredictableL2 F) (x : Lp ℝ 2 (noiseProductMeasure P)) :
    eLpNorm ((x : Ω × SpaceTime → ℝ) - g.val) 2 (noiseProductMeasure P) =
      ENNReal.ofReal (dist x (g.squareIntegrable.toLp g.val)) := by
  rw [dist_eq_norm, ofReal_norm, Lp.enorm_def]
  apply eLpNorm_congr_ae
  exact ((Lp.coeFn_sub x (g.squareIntegrable.toLp g.val)).trans
    (Filter.EventuallyEq.rfl.sub g.squareIntegrable.coeFn_toLp)).symm

omit [IsProbabilityMeasure P] in
private theorem ae_coeFn_sum {J : Type*} (K : Finset J)
    (u : J → Lp ℝ 2 (noiseProductMeasure P)) :
    ((∑ j ∈ K, u j : Lp ℝ 2 (noiseProductMeasure P)) : Ω × SpaceTime → ℝ) =ᵐ[noiseProductMeasure P]
      fun z ↦ ∑ j ∈ K, u j z := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℝ 2 (noiseProductMeasure P))
  | insert j K hj ih =>
    simp only [Finset.sum_insert hj]
    exact (Lp.coeFn_add (u j) _).trans (Filter.EventuallyEq.rfl.add ih)

private theorem coeFn_linearCombination_elementary (l : WalshPastRectangle F →₀ ℝ) :
    (((Finsupp.linearCombination ℝ (WalshPastRectangle.toLp (F := F))) l :
      Lp ℝ 2 (noiseProductMeasure P)) : Ω × SpaceTime → ℝ) =ᵐ[noiseProductMeasure P]
      fun z ↦ ∑ i ∈ l.support,
        l i * (i.event ×ˢ i.rectangle.region).indicator (fun _ ↦ (1 : ℝ)) z := by
  classical
  rw [Finsupp.linearCombination_apply]
  change ((∑ i ∈ l.support, l i • i.toLp : Lp ℝ 2 (noiseProductMeasure P)) :
    Ω × SpaceTime → ℝ) =ᵐ[_] _
  refine (ae_coeFn_sum l.support _).trans ?_
  have h : ∀ᵐ z ∂noiseProductMeasure P, ∀ i : ↥l.support,
      ((l i • i.val.toLp : Lp ℝ 2 (noiseProductMeasure P)) : Ω × SpaceTime → ℝ) z =
        l i * (i.val.event ×ˢ i.val.rectangle.region).indicator (fun _ ↦ (1 : ℝ)) z := by
    apply ae_all_iff.mpr
    intro i
    exact (Lp.coeFn_smul (l i) i.val.toLp).trans
      (i.val.coeFn_toLp.mono fun z hz ↦ by rw [Pi.smul_apply, smul_eq_mul, hz])
  filter_upwards [h] with z hz
  exact Finset.sum_congr rfl fun i hi ↦ hz ⟨i, hi⟩

/-- Pointwise finite sums of elementary rectangles approximate every
predictable integrand in the product $L^2$ metric. -/
theorem WhiteNoise.exists_elementary_input_tendsto_two (W : WhiteNoise F)
    (g : PredictableL2 F) :
    ∃ l : ℕ → WalshPastRectangle F →₀ ℝ,
      Tendsto (fun k ↦ eLpNorm ((fun z ↦ ∑ i ∈ (l k).support,
        l k i * (i.event ×ˢ i.rectangle.region).indicator (fun _ ↦ (1 : ℝ)) z) - g.val)
        2 (noiseProductMeasure P)) atTop (𝓝 0) := by
  let S := Submodule.span ℝ (Set.range (WalshPastRectangle.toLp (F := F)))
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp
    (W.predictable_mem_closure_elementary_inputSpan g)
  have hl (k : ℕ) : ∃ l : WalshPastRectangle F →₀ ℝ,
      Finsupp.linearCombination ℝ WalshPastRectangle.toLp l = x k := by
    exact (Finsupp.mem_span_image_iff_linearCombination ℝ
      (s := univ) (v := WalshPastRectangle.toLp)).mp (by simpa only [image_univ] using hx k) |>.imp
        (fun _ h ↦ h.2)
  choose l hl using hl
  refine ⟨l, ?_⟩
  have hd : Tendsto (fun k ↦ ENNReal.ofReal (dist (x k) (g.squareIntegrable.toLp g.val))) atTop (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_iff_dist_tendsto_zero.mp hlim)
  refine hd.congr fun k ↦ ?_
  rw [← eLpNorm_sub_toLp_eq g (x k), ← hl k]
  apply eLpNorm_congr_ae
  exact (coeFn_linearCombination_elementary (l k)).sub Filter.EventuallyEq.rfl

end SBM

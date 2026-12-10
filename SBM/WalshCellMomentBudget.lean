import SBM.WalshBracketMomentBudget
import SBM.FrozenWalshIncrement
import SBM.WalshEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1250000 in
/-- A deterministic cell inherits the moment budget from its spatial
test. Both the noise increment and the bracket increment refer to
the exact same restricted stochastic integral. -/
theorem WhiteNoise.walsh_test_cell_moment_budget (W : WhiteNoise F) (g : PredictableL2 F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (k : SpaceTime → ℝ) (hk : Measurable k) (hi : Integrable (fun z => k z ^ 2) intensity)
    (v : Ω × SpaceTime → ℝ) (hv : Measurable v)
    (hg : g.val = fun p => k p.2 * v p) {M : ℝ} (hM : 0 ≤ M)
    (hV : ∀ᵐ z ∂intensity, z.1 ∈ Ioc s t → k z ≠ 0 →
      Integrable (fun ω => v (ω, z) ^ 4) P ∧ (∫ ω, v (ω, z) ^ 4 ∂P) ≤ M) :
    let X (ω : Ω) := W.walshProcess g t ω - W.walshProcess g s ω
    let J (ω : Ω) := g.crossEnergy g t ω - g.crossEnergy g s ω
    let b := ∫ z in Ioc s t ×ˢ (univ : Set ℝ), k z ^ 2 ∂intensity
    MemLp X 4 P ∧ (∫ ω, X ω ^ 4 ∂P) ≤ (gaussianEvenStepConstant 2 * Real.sqrt M * b) ^ 2 ∧
      MemLp J 2 P ∧ (∫ ω, J ω ^ 2 ∂P) ≤ M * b ^ 2 := by
  intro X J b
  let S := Ioc s t ×ˢ (univ : Set ℝ)
  let k₀ := S.indicator k
  let g₀ := (g.afterTime s).restrictTime t
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hk₀ : Measurable k₀ := hk.indicator hS
  have hkSq (z : SpaceTime) : k₀ z ^ 2 = S.indicator (fun z => k z ^ 2) z := by
    by_cases he : z ∈ S <;> simp [k₀, he]
  have hi₀ : Integrable (fun z => k₀ z ^ 2) intensity := by
    simpa only [hkSq] using hi.indicator hS
  have hb : (∫ z, k₀ z ^ 2 ∂intensity) = b := by
    simp_rw [hkSq, integral_indicator hS]
    rfl
  have hg₀ : g₀.val = fun p => k₀ p.2 * v p := by
    funext p
    have hstS : p.2 ∈ S ↔ p ∈ timeCut Ω t ∧ p ∉ timeCut Ω s := by
      constructor
      · intro hp
        exact ⟨⟨mem_univ _, ⟨hs.trans_lt hp.1.1, hp.1.2⟩, mem_univ _⟩, fun he => hp.1.1.not_ge he.2.1.2⟩
      · intro hp
        refine ⟨⟨?_, hp.1.2.1.2⟩, mem_univ _⟩
        exact lt_of_not_ge (fun he => hp.2 ⟨mem_univ _, ⟨hp.1.2.1.1, he⟩, mem_univ _⟩)
    change (timeCut Ω t).indicator ((timeCut Ω s)ᶜ.indicator g.val) p = _
    rw [hg]
    by_cases ht : p ∈ timeCut Ω t
    · by_cases hs' : p ∈ timeCut Ω s
      · simp [ht, hs', k₀, hstS]
      · simp [ht, hs', k₀, hstS]
    · simp [ht, k₀, hstS]
  have hV₀ : ∀ᵐ z ∂intensity, k₀ z ≠ 0 → Integrable (fun ω => v (ω, z) ^ 4) P ∧
      (∫ ω, v (ω, z) ^ 4 ∂P) ≤ M := by
    filter_upwards [hV] with z hz hn
    have hs' : z ∈ S := by
      by_contra he
      exact hn (indicator_of_notMem he _)
    exact hz hs'.1 (by simpa only [k₀, indicator_of_mem hs'] using hn)
  have hMom := W.walsh_test_moment_budget g₀ k₀ hk₀ hi₀ v hv hg₀ hM hV₀
  dsimp only at hMom
  rw [hb] at hMom
  have hX : (W.walshIntegral.integral g₀ : Ω → ℝ) =ᵐ[P] X :=
    (W.walshProcess_ae_eq (g.afterTime s) t).symm.trans (W.walshProcess_afterTime g hst)
  have hJ : (fun ω => ∫ z, g₀.val (ω, z) ^ 2 ∂intensity) =ᵐ[P] J := by
    have hiS := ((g.restrictTime s).squareIntegrable.integrable_sq).prod_right_ae
    have hiT := ((g.restrictTime t).squareIntegrable.integrable_sq).prod_right_ae
    filter_upwards [hiS, hiT] with ω hsω htω
    have hsq (z : SpaceTime) : g₀.val (ω, z) ^ 2 =
        (g.restrictTime t).val (ω, z) ^ 2 - (g.restrictTime s).val (ω, z) ^ 2 := by
      have hSub (h : (ω, z) ∈ timeCut Ω s) : (ω, z) ∈ timeCut Ω t :=
        ⟨h.1, ⟨h.2.1.1, h.2.1.2.trans hst⟩, h.2.2⟩
      change ((timeCut Ω t).indicator ((timeCut Ω s)ᶜ.indicator g.val) (ω, z)) ^ 2 =
        ((timeCut Ω t).indicator g.val (ω, z)) ^ 2 - ((timeCut Ω s).indicator g.val (ω, z)) ^ 2
      by_cases he : (ω, z) ∈ timeCut Ω s
      · simp [he, hSub he]
      · by_cases hq : (ω, z) ∈ timeCut Ω t <;> simp [he, hq]
    simp_rw [hsq]
    rw [integral_sub htω hsω]
    simp only [J, PredictableL2.crossEnergy, pow_two]
  refine ⟨hMom.1.ae_eq hX, ?_, hMom.2.2.1.ae_eq hJ, ?_⟩
  · rw [← integral_congr_ae (hX.mono fun _ he => congrArg (fun x : ℝ => x ^ 4) he)]
    exact hMom.2.1
  · rw [← integral_congr_ae (hJ.mono fun _ he => congrArg (fun x : ℝ => x ^ 2) he)]
    exact hMom.2.2.2

end SBM

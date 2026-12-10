import SBM.FrozenStoppedExpectedTest

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 2400000 in
/-- Under the original selected law, the tested response on survival
is bounded by its stopped source and moving generator terms. -/
theorem WhiteNoise.integral_surviving_moving_test_le (W : WhiteNoise F)
    {a t T : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτa : ∀ ω, a ≤ τ ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    (g : PredictableL2 F) (hg₀ : ∀ z, z.2.1 < a → g.val z = 0)
    (H : ℝ → Ω → ℝ) (b : Ω → ℝ → ℝ)
    (hb : ∀ᵐ ω ∂P, IntervalIntegrable (b ω) volume a t)
    (hEq : ∀ r ∈ Icc a t, H r =ᵐ[P] fun ω =>
      H a ω + W.walshProcess g r ω + ∫ s in a..r, b ω s)
    (hH₀ : ∀ r ∈ Icc a t, 0 ≤ᵐ[P] H r)
    (hHa : H a =ᵐ[P[|E]] 0)
    {S C : Ω → ℝ} (hS : Integrable S (P[|E])) (hC : Integrable C (P[|E]))
    (hDrift : ∀ᵐ ω ∂P[|E],
      (∫ r in a..t, if r ≤ τ ω then b ω r else 0) = S ω + C ω) :
    Integrable ({ω | t < τ ω}.indicator (H t)) (P[|E]) ∧
    (∫ ω in {ω | t < τ ω}, H t ω ∂P[|E]) ≤
      (∫ ω, S ω ∂P[|E]) + ∫ ω, C ω ∂P[|E] := by
  let Q := P[|E]
  have hQP : Q ≪ P := cond_absolutelyContinuous
  let F' : Filtration (Icc a T) mΩ :=
    ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h, fun r => F.filtration.le r⟩
  let gτ := g.restrict {z | z.2.1 ≤ τ z.1}
    (F.predictable_throughStoppingTime hτ (fun ω => ha.trans (hτa ω)))
  obtain ⟨Y, Z, hYc, _, hY, hZ, hStop⟩ :=
    W.exists_continuous_stopped_walshProcess hτ (fun ω => ha.trans (hτa ω)) g
  let V (r : ℝ) (ω : Ω) := H a ω + Y r ω + ∫ s in a..r, b ω s
  let N (r : Icc a T) := W.walshProcess gτ r
  let t' : Icc a T := ⟨t, hat, htT⟩
  have hVc : ∀ᵐ ω ∂P, ContinuousOn (V · ω) (Icc a t) := by
    filter_upwards [hb] with ω hbi
    have hCont := intervalIntegral.continuousOn_primitive_interval' hbi
      (left_mem_uIcc (a := a) (b := t))
    rw [uIcc_of_le hat] at hCont
    exact (continuousOn_const.add (hYc ω).1.continuousOn).add hCont
  have hVe (r : ℝ) (hr : r ∈ Icc a t) : V r =ᵐ[P] H r := by
    filter_upwards [hY r, hEq r hr] with ω hy he
    simp only [V, hy, he]
  have hV₀ (r : ℝ) (hr : r ∈ Icc a t) : 0 ≤ᵐ[P] V r := by
    filter_upwards [hVe r hr, hH₀ r hr] with ω hr₁ hr₂
    exact hr₁.symm ▸ hr₂
  have hN : Martingale N F' P := by
    have he := W.walshProcess_martingale gτ
    exact ⟨fun r => he.adapted r, fun r s hrs => he.condExp_ae_eq hrs⟩
  have hG₀ : (gτ.restrictTime a).val =ᵐ[noiseProductMeasure P] 0 := by
    have ht₀ : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≠ a :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun
        (measurable_fst.comp measurable_snd)
        (measurable_const : Measurable (fun _ : Ω × SpaceTime => a))).compl)).2
        (ae_of_all _ fun _ => ae_time_ne a)
    filter_upwards [ht₀] with z hz
    change (timeCut Ω a).indicator ({p | p.2.1 ≤ τ p.1}.indicator g.val) z = _
    by_cases h : z ∈ timeCut Ω a
    · have hl : z.2.1 < a := lt_of_le_of_ne h.2.1.2 hz
      rw [indicator_of_mem h]
      by_cases hh : z.2.1 ≤ τ z.1
      · exact (indicator_of_mem (show z ∈ {p | p.2.1 ≤ τ p.1} from hh) _).trans (hg₀ z hl)
      · exact indicator_of_notMem (show z ∉ {p | p.2.1 ≤ τ p.1} from hh) _
    · exact indicator_of_notMem h _
  have hW₀ : W.walshProcess gτ a =ᵐ[P] 0 := by
    have hz : W.walshIntegral.integral (gτ.restrictTime a) = 0 := by
      simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 gτ gτ (gτ.restrictTime a)
        (hG₀.trans (ae_of_all _ fun _ => by simp))
    exact (W.walshProcess_ae_eq gτ a).trans (hz ▸ Lp.coeFn_zero ℝ 2 P)
  have hTest : (fun ω => V (min t (τ ω)) ω) =ᵐ[Q] fun ω => N t' ω + S ω + C ω := by
    filter_upwards [hQP.ae_le hStop, hQP.ae_le (hZ t), hHa, hDrift] with ω hs hz hi hd
    have hCut : (∫ r in a..min t (τ ω), b ω r) =
        ∫ r in a..t, if r ≤ τ ω then b ω r else 0 := by
      rw [intervalIntegral.integral_of_le (le_min hat (hτa ω)), intervalIntegral.integral_of_le hat]
      have he : Ioc a (min t (τ ω)) = Ioc a t ∩ Iic (τ ω) := by ext r; simp
      rw [he, inter_comm, ← Measure.restrict_restrict measurableSet_Iic]
      exact (integral_indicator measurableSet_Iic).symm
    change H a ω + Y (min t (τ ω)) ω + _ = _
    rw [← hs t, hz, hCut, hd, show H a ω = 0 from hi]
    dsimp only [N, t']
    ring
  have hN₀ : ∀ᵐ ω ∂P[|E], N ⟨a, le_rfl, hat.trans htT⟩ ω = 0 := hQP.ae_le hW₀
  have hSurv : MeasurableSet {ω | (t' : ℝ) < τ ω} :=
    hτ.measurableSpace_le _ (hτ.measurableSet_gt' t)
  exact integral_surviving_test_le_of_stopped_identity (Q := P) (E := E) (τ := τ) (t := t')
    (hat.trans htT) F' (fun r => F.filtration.mono r.2.1 _ hE) hEP V H hτa hSurv hVc hV₀
    (hVe t ⟨hat, le_rfl⟩) N hN hN₀ hS hC hTest

end SBM

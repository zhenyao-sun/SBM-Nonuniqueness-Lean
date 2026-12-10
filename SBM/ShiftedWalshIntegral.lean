import SBM.ShiftedWalshElementary
import SBM.LikelihoodL2
import SBM.L2BoundedRows

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 650000 in
/-- The rectangle-level shifted white noise identifies the full
Walsh integral under the likelihood. The drift term is the ordinary
space-time product with the predictable likelihood correction. -/
theorem WhiteNoise.walshIntegral_likelihood_ae_eq (W : WhiteNoise F)
    {L : Ω → ℝ} (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    [IsProbabilityMeasure (likelihoodMeasure P L)]
    {M : ℝ} (hM : 0 ≤ M) (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    (k : PredictableL2 F) {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2)
    (W' : WhiteNoise (F.ofLikelihood hLm hLpos))
    (hW : ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator)
    (g : PredictableL2 F) (g' : PredictableL2 (F.ofLikelihood hLm hLpos))
    (hg : g'.val = g.val) :
    (W'.walshIntegral.integral g' : Ω → ℝ) =ᵐ[P] W.shiftedWalshValue k g := by
  let Q := likelihoodMeasure P L
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  let Qbound := likelihoodMeasure_le_smul hLb
  let B := L2DominationCLM hM Qbound
  let A := L2DominationCLM hM (noiseProductMeasure_le_smul Qbound)
  let R := L2BoundedRowCLM k.val k.squareIntegrable hC hk
  let fst := ContinuousLinearMap.fst ℝ (Lp ℝ 2 (noiseProductMeasure P)) (Lp ℝ 2 P)
  let snd := ContinuousLinearMap.snd ℝ (Lp ℝ 2 (noiseProductMeasure P)) (Lp ℝ 2 P)
  let K := (A.comp fst).prod (B.comp snd - B.comp (R.comp fst))
  have hA (u : PredictableL2 F) (u' : PredictableL2 (F.ofLikelihood hLm hLpos))
      (h : u'.val = u.val) :
      A (u.squareIntegrable.toLp u.val) = u'.squareIntegrable.toLp u'.val := by
    have hu' : MemLp u.val 2 (noiseProductMeasure Q) := h ▸ u'.squareIntegrable
    exact (L2DominationCLM_toLp hM (noiseProductMeasure_le_smul Qbound) u.squareIntegrable hu').trans
      (MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq h.symm))
  have hOp (u : PredictableL2 F) :
      (⇑((K (u.squareIntegrable.toLp u.val, W.walshIntegral.integral u)).2)) =ᵐ[Q]
        W.shiftedWalshValue k u := by
    let z := u.squareIntegrable.toLp u.val
    let I := W.walshIntegral.integral u
    have hR : (R z : Ω → ℝ) =ᵐ[P] fun ω => ∫ p, k.val (ω, p) * u.val (ω, p) ∂intensity := by
      refine (L2BoundedRowCLM_ae_eq k.val k.squareIntegrable hC hk z).trans ?_
      filter_upwards [Measure.ae_ae_of_ae_prod u.squareIntegrable.coeFn_toLp] with ω hω
      exact integral_congr_ae (hω.mono fun _ hz => congrArg (_ * ·) hz)
    change ((B I - B (R z) : Lp ℝ 2 Q) : Ω → ℝ) =ᵐ[Q] W.shiftedWalshValue k u
    filter_upwards [Lp.coeFn_sub (B I) (B (R z)), L2DominationCLM_ae_eq hM Qbound I,
      L2DominationCLM_ae_eq hM Qbound (R z), hR.filter_mono hQP.ae_le] with ω h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, shiftedWalshValue]
  have hElem (r : Rectangle) (S : Set Ω) (hS : MeasurableSet[F.filtration r.start] S)
      (x : W.walshOperator.domain)
      (hx : x.val = (PredictableL2.elementary r S hS).squareIntegrable.toLp
        (PredictableL2.elementary r S hS).val) :
      K (x.val, W.walshOperator x) ∈ W'.walshOperator.graph := by
    let u : PredictableL2 F := PredictableL2.elementary r S hS
    have hS' : MeasurableSet[(F.ofLikelihood hLm hLpos).filtration r.start] S := hS
    let u' : PredictableL2 (F.ofLikelihood hLm hLpos) := PredictableL2.elementary r S hS'
    have hu : u'.val = u.val := rfl
    have hxI : W.walshOperator x = W.walshIntegral.integral u := by
      apply W.eq_walshIntegral_of_graph_mem u
      rw [← hx]
      exact W.walshOperator.mem_graph x
    have hR := W'.walshIntegral.elementary r S u' hS' (ae_of_all _ fun _ => rfl)
    have hShift := W.shiftedWalshValue_elementary k r S hS
    have hval : ((K (u.squareIntegrable.toLp u.val, W.walshIntegral.integral u)).2 :
        Ω → ℝ) =ᵐ[Q] W'.walshIntegral.integral u' := by
      refine (hOp u).trans ((hShift.filter_mono hQP.ae_le).trans ?_)
      refine EventuallyEq.trans ?_ hR.symm
      filter_upwards [(hW r).filter_mono hQP.ae_le] with ω hω
      simp only [Set.indicator, hω]
    have hPair : K (x.val, W.walshOperator x) =
        (u'.squareIntegrable.toLp u'.val, W'.walshIntegral.integral u') := by
      rw [hx, hxI]
      apply Prod.ext
      · exact hA u u' hu
      · exact Lp.ext hval
    rw [hPair]
    exact W'.walshIntegral_graph_mem u'
  have hG := W.walshIntegral_graph_mem g
  obtain ⟨x, hx₁, hx₂⟩ := (LinearPMap.mem_graph_iff _).mp hG
  change x.val = g.squareIntegrable.toLp g.val at hx₁
  change W.walshOperator x = W.walshIntegral.integral g at hx₂
  have he : K (g.squareIntegrable.toLp g.val, W.walshIntegral.integral g) ∈ W'.walshOperator.graph := by
    rw [← hx₁, ← hx₂]
    exact W.walsh_graph_mem_of_elementary_into W' K hElem x
  have he' : (g'.squareIntegrable.toLp g'.val,
      (K (g.squareIntegrable.toLp g.val, W.walshIntegral.integral g)).2) ∈ W'.walshOperator.graph := by
    rw [← hA g g' hg]
    exact he
  have hvalue := W'.eq_walshIntegral_of_graph_mem g' _ he'
  have h := hOp g
  rw [hvalue] at h
  exact h.filter_mono (le_of_eq (likelihoodMeasure_ae_eq hLm hLpos).symm)

end SBM

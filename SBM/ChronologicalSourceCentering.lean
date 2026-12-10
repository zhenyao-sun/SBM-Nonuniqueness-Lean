import SBM.ChronologicalSignLaw

open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Endpoint-measurable observations can be integrated using the
chronological likelihood stopped at that endpoint. -/
theorem chronologicalLikelihood_integral_past
    (F : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (clock : ℕ → ℝ)
    (hClock : Monotone clock) (L : ℕ → Ω → ℝ)
    (hL : ∀ k, Measurable[F (clock (k + 1))] (L k))
    (hBound : ∀ k, ∀ᵐ ω ∂P, L k ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hMean : ∀ k, P[L k | F (clock k)] =ᵐ[P] 1)
    {i n : ℕ} (hi : i ≤ n) {X : Ω → ℝ} (hX : Measurable[F (clock i)] X) :
    (∫ ω, X ω ∂likelihoodMeasure P (chronologicalDensity L n)) =
      ∫ ω, X ω ∂likelihoodMeasure P (chronologicalDensity L i) := by
  let Qn := likelihoodMeasure P (chronologicalDensity L n)
  let Qi := likelihoodMeasure P (chronologicalDensity L i)
  have he : Qn.trim (F.le (clock i)) = Qi.trim (F.le (clock i)) := by
    refine @Measure.ext Ω (F (clock i)) _ _ (fun A hA => ?_)
    rw [trim_measurableSet_eq (F.le (clock i)) hA, trim_measurableSet_eq (F.le (clock i)) hA]
    exact chronologicalLikelihood_apply_past F clock hClock L hL hBound hMean hi hA
  calc
    _ = ∫ ω, X ω ∂Qn.trim (F.le (clock i)) := integral_trim (F.le (clock i)) hX.stronglyMeasurable
    _ = ∫ ω, X ω ∂Qi.trim (F.le (clock i)) := by rw [he]
    _ = _ := (integral_trim (F.le (clock i)) hX.stronglyMeasurable).symm

private noncomputable def flipSign {n : ℕ} (i : Fin n) : Equiv.Perm (Signs n) :=
  Function.Involutive.toPerm (fun e => forceSign e i (!e i)) (by
    intro e
    funext j
    by_cases hj : j = i
    · subst j
      simp [forceSign]
    · simp [forceSign, Function.update_of_ne hj])

set_option maxHeartbeats 1000000 in
/-- The weighted source increment is centered in the fair-sign
experiment. The start test may depend on the earlier signs and noise.
The cancellation hypothesis is the single-slot density identity for
the stopped source, evaluated on the common reference field. -/
theorem chronological_signMean_centeredSource
    (F : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (clock : ℕ → ℝ) (hClock : Monotone clock)
    (L : ℕ → Bool → Ω → ℝ)
    (hL : ∀ k b, Measurable[F (clock (k + 1))] (L k b))
    (hBound : ∀ k b, ∀ᵐ ω ∂P, L k b ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hMean : ∀ k b, P[L k b | F (clock k)] =ᵐ[P] 1)
    {n : ℕ} (i : Fin n) (test source : Signs n → Ω → ℝ)
    (hTest : ∀ e, Measurable[F (clock i)] (test e))
    (hSource : ∀ e, Measurable[F (clock (i + 1))] (source e))
    (hPast : ∀ e e', (∀ j : Fin n, j.val < i.val → e j = e' j) → test e = test e')
    (common : Ω → ℝ)
    (hCancel : ∀ e,
      (∫ ω, (chronologicalDensity (fun k => L k (extendSigns e k)) i ω * test e ω) *
          source e ω * L i (e i) ω ∂P) =
      ∫ ω, (chronologicalDensity (fun k => L k (extendSigns e k)) i ω * test e ω) *
        (signValue (e i) * common ω) ∂P) :
    signMean (fun e => ∫ ω, test e ω * source e ω
      ∂likelihoodMeasure P (chronologicalDensity (fun k => L k (extendSigns e k)) n)) = 0 := by
  classical
  let ds (e : Signs n) (k : ℕ) := L k (extendSigns e k)
  let pastDensity (e : Signs n) := chronologicalDensity (ds e) i.val
  let H (e : Signs n) := ∫ ω, test e ω * source e ω
      ∂likelihoodMeasure P (chronologicalDensity (ds e) n)
  have hTerm (e : Signs n) : H e = ∫ ω, (pastDensity e ω * test e ω) * (signValue (e i) * common ω) ∂P := by
    have hX : Measurable[F (clock (i + 1))] (fun ω => test e ω * source e ω) :=
      ((hTest e).mono (F.mono (hClock (Nat.le_succ i.val))) le_rfl).mul (hSource e)
    change (∫ ω, test e ω * source e ω ∂likelihoodMeasure P (chronologicalDensity (ds e) n)) = _
    rw [chronologicalLikelihood_integral_past F clock hClock (ds e)
      (fun k => hL k _) (fun k => hBound k _) (fun k => hMean k _) i.isLt hX]
    have hD : Measurable (chronologicalDensity (ds e) (i.val + 1)) :=
      Finset.measurable_prod _ fun k _ => (hL k _).mono (F.le _) le_rfl
    rw [likelihoodMeasure, integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integral_congr_ae ?_).trans (hCancel e)
    filter_upwards [chronologicalDensity_mem_Icc (ds e) (fun k => hBound k _) (i.val + 1)] with ω hp
    rw [ENNReal.toReal_ofReal (le_trans (by positivity) hp.1), smul_eq_mul]
    change (∏ k ∈ Finset.range (i.val + 1), ds e k ω) * (test e ω * source e ω) = _
    rw [Finset.prod_range_succ]
    have hs : ds e i.val ω = L i (e i) ω := by simp [ds, extendSigns, i.isLt]
    rw [hs]
    change pastDensity e ω * L i (e i) ω * (test e ω * source e ω) =
      (pastDensity e ω * test e ω) * source e ω * L i (e i) ω
    ring
  let E := flipSign i
  have hOpp (e : Signs n) : H (E e) = - H e := by
    have hPres (j : Fin n) (hj : j.val < i.val) : E e j = e j := by
      exact Function.update_of_ne (fun h => hj.ne (congrArg Fin.val h)) _ _
    have hPrefix : pastDensity (E e) = pastDensity e := by
      funext ω
      apply Finset.prod_congr rfl
      intro k hk
      have hki := Finset.mem_range.mp hk
      have hkn := hki.trans i.isLt
      simp only [ds, extendSigns, dif_pos hkn, hPres ⟨k, hkn⟩ hki]
    have hSign : signValue (E e i) = - signValue (e i) := by
      change signValue (forceSign e i (!e i) i) = _
      rw [show forceSign e i (!e i) i = !e i from Function.update_self ..]
      cases e i <;> norm_num [signValue]
    rw [hTerm, hTerm, hPrefix, hPast (E e) e hPres, hSign, ← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by ring
  have hsum : (∑ e, H e) = 0 := by
    have he : (∑ e, H (E e)) = ∑ e, H e := Equiv.sum_comp E H
    simp_rw [hOpp, Finset.sum_neg_distrib] at he
    linarith
  change signMean H = 0
  simp [signMean, hsum]

end SBM

import SBM.SelectionLikelihoodLowerTail
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- The doubly clipped log of a terminal-to-initial density ratio has
conditional lower bound minus one and the exponential lower tail
under terminal size bias. -/
theorem condExp_tilted_clipped_log_bounds
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (hD₀ : ∀ r ω, 0 ≤ D r ω) (hDT : (∫ ω, D T ω ∂P) = 1)
    {K B : ℝ} (hK : 0 ≤ K) (hB : K ≤ B) :
    let Q := likelihoodMeasure P (D T)
    let L (ω : Ω) := max (-B) (min K (Real.log (D t ω / D s ω)))
    ((fun _ : Ω => (-1 : ℝ)) ≤ᵐ[Q] Q[L | F s]) ∧
      (∀ u : ℝ, 0 ≤ u →
        Q[({ω | L ω < -u} : Set Ω).indicator (fun _ => (1 : ℝ)) | F s]
          ≤ᵐ[Q] fun _ => Real.exp (-u)) := by
  intro Q L
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  have hB₀ := hK.trans hB
  have hLme : StronglyMeasurable[F t] L :=
    (measurable_const.max (measurable_const.min (Real.measurable_log.comp
      ((hD.adapted t).measurable.div ((hD.adapted s).mono (F.mono hst)).measurable)))).stronglyMeasurable
  have hLb (ω : Ω) : |L ω| ≤ B :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) ((min_le_left _ _).trans hB)⟩
  have hLi : Integrable L Q :=
    (integrable_const B).mono' (hLme.mono (F.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hLb ω)
  have hDme : Measurable (D T) := ((hD.adapted T).mono (F.le T)).measurable
  have hDprod (r : ι) : Integrable (D r * L) P := by
    rw [mul_comm]
    exact (hD.integrable r).bdd_mul (hLme.mono (F.le t)).aestronglyMeasurable
      ⟨B, fun ω => by simpa only [Real.norm_eq_abs] using hLb ω⟩
  have hScalar (ω : Ω) : -D s ω ≤ D t ω * L ω := by
    by_cases hs₀ : D s ω = 0
    · simp [L, hs₀, hK, neg_nonpos.mpr hB₀]
    by_cases ht₀ : D t ω = 0
    · simpa only [ht₀, zero_mul, neg_nonpos] using hD₀ s ω
    have hsP : 0 < D s ω := (hD₀ s ω).lt_of_ne' hs₀
    have htP : 0 < D t ω := (hD₀ t ω).lt_of_ne' ht₀
    let r := D t ω / D s ω
    have hr : 0 < r := div_pos htP hsP
    by_cases hl : 0 ≤ Real.log r
    · have he : 0 ≤ L ω := (le_min hK hl).trans (le_max_right _ _)
      exact (neg_nonpos.mpr hsP.le).trans (mul_nonneg htP.le he)
    · have hR : -1 ≤ r * Real.log r := by
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
        rw [Real.log_inv] at hlog
        have he := mul_le_mul_of_nonneg_left hlog hr.le
        rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at he
        linarith [hr.le]
      have hL' : Real.log r ≤ L ω :=
        (le_of_eq (min_eq_right ((le_of_not_ge hl).trans hK)).symm).trans (le_max_right _ _)
      calc
        -D s ω = D s ω * (-1) := by ring
        _ ≤ D s ω * (r * Real.log r) := mul_le_mul_of_nonneg_left hR hsP.le
        _ = D t ω * Real.log r := by rw [← mul_assoc, mul_comm (D s ω), div_mul_cancel₀ _ hsP.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hL' htP.le
  constructor
  · apply ae_le_of_ae_le_trim (hm := F.le s)
    refine ae_le_of_forall_setIntegral_le ((integrable_const _).trim (F.le s) stronglyMeasurable_const)
      (integrable_condExp.trim (F.le s) stronglyMeasurable_condExp) ?_
    intro E hE _
    rw [← setIntegral_trim (F.le s) stronglyMeasurable_const hE,
      ← setIntegral_trim (F.le s) stronglyMeasurable_condExp hE,
      setIntegral_condExp (F.le s) hLi hE]
    have hS := setIntegral_likelihoodMeasure F s hDme (hD.integrable T) (hD₀ T)
      (Z := fun _ => (-1 : ℝ)) stronglyMeasurable_const
      (by simpa only [Pi.mul_def, mul_neg_one, Pi.neg_apply] using (hD.integrable T).neg)
      (hD.condExp_ae_eq (hst.trans htT)).symm hE
    have hT := setIntegral_likelihoodMeasure F t hDme (hD.integrable T) (hD₀ T)
      hLme (hDprod T) (hD.condExp_ae_eq htT).symm (F.mono hst E hE)
    rw [hS, hT]
    have hi : Integrable (fun ω => D t ω * L ω) P := hDprod t
    simpa only [mul_neg_one] using integral_mono (hD.integrable s).neg.integrableOn
      hi.integrableOn hScalar
  · intro u hu
    let A := {ω | L ω < -u}
    let E := {ω | D t ω < Real.exp (-u) * D s ω}
    have hA : MeasurableSet A := measurableSet_lt (hLme.mono (F.le t)).measurable measurable_const
    have hE : MeasurableSet E := F.le t _ (measurableSet_lt (hD.adapted t).measurable
      (((hD.adapted s).mono (F.mono hst)).measurable.const_mul _))
    have hSub : A ⊆ E := by
      intro ω hw
      have hLog : Real.log (D t ω / D s ω) < -u := by
        change max (-B) (min K (Real.log (D t ω / D s ω))) < -u at hw
        rcases min_lt_iff.mp ((le_max_right _ _).trans_lt hw) with he | he
        · linarith
        · exact he
      have hRatio : 0 < D t ω / D s ω := by
        have hn := div_nonneg (hD₀ t ω) (hD₀ s ω)
        refine hn.lt_of_ne (Ne.symm fun hz => ?_)
        rw [hz, Real.log_zero] at hLog
        linarith
      have hsP : 0 < D s ω := by
        refine (hD₀ s ω).lt_of_ne (Ne.symm fun hz => ?_)
        rw [hz, div_zero] at hRatio
        exact (lt_irrefl _ hRatio)
      exact (div_lt_iff₀ hsP).mp ((Real.log_lt_iff_lt_exp hRatio).mp hLog)
    have hi := condExp_mono (μ := Q) (m := F s) ((integrable_const (1 : ℝ)).indicator hA)
      ((integrable_const (1 : ℝ)).indicator hE) (ae_of_all _ fun ω => by
        by_cases hw : ω ∈ A
        · simp [A, E, hw, hSub hw]
        · simp [indicator_of_notMem hw, indicator_nonneg])
    exact hi.trans (condExp_likelihoodMeasure_downcrossing_le F hD hst htT hD₀ hDT (Real.exp_pos _).le)


/-- Any observation density is positive almost surely under the
terminal likelihood of the same nonnegative martingale. -/
theorem likelihood_density_pos_ae
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s T : ι} (hst : s ≤ T)
    (hD₀ : ∀ r ω, 0 ≤ D r ω) (hDT : (∫ ω, D T ω ∂P) = 1) :
    ∀ᵐ ω ∂likelihoodMeasure P (D T), 0 < D s ω := by
  let Q := likelihoodMeasure P (D T)
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  let E := {ω | D s ω = 0}
  have hE : MeasurableSet[F s] E :=
    (hD.adapted s).measurable (measurableSet_singleton 0)
  have he := setIntegral_likelihoodMeasure F s ((hD.adapted T).mono (F.le T)).measurable
    (hD.integrable T) (hD₀ T) (Z := fun _ => (1 : ℝ)) stronglyMeasurable_const
    (by simpa only [Pi.mul_def, mul_one] using hD.integrable T) (hD.condExp_ae_eq hst).symm hE
  have hi : (∫ ω in E, D s ω ∂P) = 0 := by
    rw [integral_congr_ae ((ae_restrict_mem (F.le s E hE)).mono fun ω h => h), integral_zero]
  have hZ : Q E = 0 := (measureReal_eq_zero_iff (measure_ne_top Q E)).mp (by
    simpa only [setIntegral_const, smul_eq_mul, mul_one, hi] using he)
  have hne : ∀ᵐ ω ∂Q, D s ω ≠ 0 := ae_iff.mpr (by simpa only [not_not] using hZ)
  exact hne.mono fun ω h => (hD₀ s ω).lt_of_ne' h

end SBM

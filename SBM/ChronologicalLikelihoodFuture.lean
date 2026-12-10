import SBM.ChronologicalSourceDensity
import SBM.LikelihoodFuture
import SBM.LikelihoodL2

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped BigOperators ENNReal

namespace SBM

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A same-interval observation of the shifted noise keeps its law and
independence from the earlier sigma algebra under the full chronological
likelihood. Earlier factors are measurable in the interval's past.
Later factors preserve the measure at the interval's endpoint. -/
theorem chronologicalLikelihood_law_indep {F : Filtration ℝ (inferInstance : MeasurableSpace Ω)}
    (t : ℕ → ℝ) (ht : Monotone t) (D : ℕ → Ω → ℝ)
    (hD : ∀ i, Measurable[F (t (i + 1))] (D i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, D i ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hmean : ∀ i, P[D i | F (t i)] =ᵐ[P] 1)
    {i n : ℕ} (hin : i < n) {r : ℝ} (hir : t i ≤ r) (hri : r ≤ t (i + 1))
    {X : Ω → E} (hX : Measurable[F (t (i + 1))] X)
    (hI : Indep (MeasurableSpace.comap X inferInstance) (F r) (likelihoodMeasure P (D i))) :
    HasLaw X ((likelihoodMeasure P (D i)).map X) (likelihoodMeasure P (chronologicalDensity D n)) ∧
      Indep (MeasurableSpace.comap X inferInstance) (F r)
        (likelihoodMeasure P (chronologicalDensity D n)) := by
  let Q := likelihoodMeasure P (D i)
  let Qn := likelihoodMeasure P (chronologicalDensity D n)
  have hDm (j : ℕ) : Measurable (D j) := (hD j).mono (F.le _) le_rfl
  have hDi : Integrable (D i) P := by
    refine (integrable_const (3 / 2 : ℝ)).mono' (hDm i).aestronglyMeasurable ?_
    filter_upwards [hbound i] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hω.1)] using hω.2
  have hDpos : ∀ᵐ ω ∂P, 0 ≤ D i ω :=
    (hbound i).mono fun _ h => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans h.1
  have hi₁ : (∫ ω, D i ω ∂P) = 1 := by
    rw [← integral_condExp (F.le (t i)), integral_congr_ae (hmean i)]
    simp
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hDi hDpos hi₁
  let K (ω : Ω) := max 0 (chronologicalDensity D i ω)
  have hKm : Measurable[F r] K := by
    apply measurable_const.max
    unfold chronologicalDensity
    exact Finset.measurable_prod _ fun j hj =>
      (hD j).mono (F.mono ((ht (Finset.mem_range.mp hj)).trans hir)) le_rfl
  have hKm' : Measurable K := hKm.mono (F.le _) le_rfl
  have hK₀ (ω : Ω) : 0 ≤ K ω := le_max_left _ _
  have hK : K =ᵐ[P] chronologicalDensity D i := by
    filter_upwards [chronologicalDensity_mem_Icc D hbound i] with ω hω
    exact max_eq_right ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i).trans hω.1)
  have hRec (ω : Ω) : chronologicalDensity D (i + 1) ω =
      chronologicalDensity D i ω * D i ω :=
    Finset.prod_range_succ (fun j => D j ω) i
  have hKi : Integrable K Q := by
    refine (integrable_const ((3 / 2 : ℝ) ^ i)).mono' hKm'.aestronglyMeasurable ?_
    have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hK.filter_mono hQP.ae_le,
      (chronologicalDensity_mem_Icc D hbound i).filter_mono hQP.ae_le] with ω he hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ ω), he]
    exact hω.2
  have hKi₁ : (∫ ω, K ω ∂Q) = 1 := by
    unfold Q likelihoodMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (hDm i).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integral_congr_ae ?_).trans
      (chronologicalDensity_integral_eq_one F t ht D hD hbound hmean (i + 1))
    filter_upwards [hK, hDpos] with ω he hω
    rw [ENNReal.toReal_ofReal hω, smul_eq_mul, he, hRec, mul_comm]
  have hnext : likelihoodMeasure Q K = likelihoodMeasure P (chronologicalDensity D (i + 1)) := by
    unfold Q likelihoodMeasure
    rw [← withDensity_mul _ (hDm i).ennreal_ofReal hKm'.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [hK, hDpos] with ω he hω
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hω, he, hRec, mul_comm]
  have hform {A : Set Ω} (hA : MeasurableSet[F (t (i + 1))] A) :
      Qn A = likelihoodMeasure Q K A :=
    (chronologicalLikelihood_apply_past F t ht D hD hbound hmean hin hA).trans
      (congrArg (fun μ : Measure Ω => μ A) hnext.symm)
  have hX' : Measurable X := hX.mono (F.le _) le_rfl
  obtain ⟨hXQ, hIXQ⟩ := law_indep_likelihood_of_past (F.le r)
    hKm hKi hK₀ hKi₁ hX' hI
  constructor
  · refine ⟨hX'.aemeasurable, ?_⟩
    rw [← hXQ.map_eq]
    ext B hB
    rw [Measure.map_apply hX' hB, Measure.map_apply hX' hB]
    exact hform (hX hB)
  · rw [Indep_iff] at hIXQ ⊢
    intro A B hA hB
    have hA' : MeasurableSet[F (t (i + 1))] A := hX.comap_le _ hA
    have hB' : MeasurableSet[F (t (i + 1))] B := F.mono hri _ hB
    rw [hform (hA'.inter hB'), hform hA', hform hB']
    exact hIXQ A B hA hB

end SBM

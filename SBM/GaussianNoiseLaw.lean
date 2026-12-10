import SBM.FiniteGaussianNoise
import KolmogorovExtension4.KolmogorovExtension

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace SBM

/-- The cylinder laws of the Gaussian rectangle process. -/
noncomputable def gaussianRectangleFamily (J : Finset Rectangle) : Measure (J → ℝ) := by
  classical
  exact rectangleGaussianLaw (fun r : J => r.1)

instance (J : Finset Rectangle) : IsProbabilityMeasure (gaussianRectangleFamily J) := by
  classical
  unfold gaussianRectangleFamily
  infer_instance

theorem gaussianRectangleFamily_projective :
    IsProjectiveMeasureFamily (α := fun _ : Rectangle => ℝ) gaussianRectangleFamily := by
  classical
  intro I J hJI
  exact (map_rectangleGaussianLaw_reindex (fun r : I => r.1)
    (fun r : J => (⟨r.1, hJI r.2⟩ : I))).symm

/-- The probability law of all rectangle coordinates, obtained from the
consistent finite Gaussian distributions. -/
noncomputable def gaussianRectangleNoiseLaw : Measure (Rectangle → ℝ) :=
  projectiveLimit gaussianRectangleFamily gaussianRectangleFamily_projective

private instance : Nonempty Rectangle := ⟨{
  start := 0
  stop := 0
  nonneg_start := le_rfl
  start_le_stop := le_rfl
  spatial := ∅
  measurable_spatial := MeasurableSet.empty
  finite_spatial := by simp }⟩

instance : IsProbabilityMeasure gaussianRectangleNoiseLaw :=
  isProbabilityMeasure_projectiveLimit gaussianRectangleFamily_projective

theorem gaussianRectangleNoiseLaw_projectiveLimit :
    IsProjectiveLimit (α := fun _ : Rectangle => ℝ) gaussianRectangleNoiseLaw gaussianRectangleFamily :=
  isProjectiveLimit_projectiveLimit gaussianRectangleFamily_projective

/-- Reading a finite tuple of coordinates from the full law recovers its
finite Gaussian distribution, including tuples with repeated rectangles. -/
theorem map_gaussianRectangleNoiseLaw_tuple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Rectangle) :
    gaussianRectangleNoiseLaw.map (fun (ω : Rectangle → ℝ) i => ω (R i)) = rectangleGaussianLaw R := by
  classical
  let J := Finset.univ.image R
  let f (i : ι) : J := ⟨R i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hread : Measurable (fun (z : J → ℝ) i => z (f i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (f i))
  change gaussianRectangleNoiseLaw.map ((fun (z : J → ℝ) i => z (f i)) ∘ J.restrict) = _
  rw [← Measure.map_map hread J.measurable_restrict, gaussianRectangleNoiseLaw_projectiveLimit J]
  exact map_rectangleGaussianLaw_reindex (fun r : J => r.1) f

/-- The canonical rectangle coordinates have the covariance required by
the white-noise interface. This theorem concerns their joint law. -/
theorem map_gaussianRectangleNoiseLaw_sum (n : ℕ) (R : Fin n → Rectangle) (a : Fin n → ℝ) :
    gaussianRectangleNoiseLaw.map (fun ω => ∑ i, a i * ω (R i)) =
      gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j))) := by
  have htuple : Measurable (fun (ω : Rectangle → ℝ) (i : Fin n) => ω (R i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (R i))
  have hsum : Measurable (fun z : Fin n → ℝ => ∑ i, a i * z i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  change gaussianRectangleNoiseLaw.map
    ((fun z : Fin n → ℝ => ∑ i, a i * z i) ∘ (fun ω i => ω (R i))) = _
  rw [← Measure.map_map hsum htuple, map_gaussianRectangleNoiseLaw_tuple,
    map_rectangleGaussianLaw_sum, rectangleCovariance_quadratic_eq_integral]

end SBM

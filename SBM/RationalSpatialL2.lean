import SBM.RationalNoisePaths
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace SBM

private theorem rationalIoc_volume_ne_top (a b : ℚ) : volume (Ioc (a : ℝ) (b : ℝ)) ≠ ⊤ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

/-- The deterministic spatial weight of a rational interval. -/
noncomputable def rationalIocL2 (a b : ℚ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 measurableSet_Ioc (rationalIoc_volume_ne_top a b) 1

/-- Finite linear combinations of rational interval indicators are dense
in spatial L². A function orthogonal to them has zero integral primitive
on the rationals, hence a zero derivative almost everywhere. -/
theorem rationalIocL2_span_closure_eq_top :
    (Submodule.span ℝ (range fun p : ℚ × ℚ => rationalIocL2 p.1 p.2)).topologicalClosure = ⊤ := by
  let K := Submodule.span ℝ (range fun p : ℚ × ℚ => rationalIocL2 p.1 p.2)
  change K.topologicalClosure = ⊤
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  apply eq_bot_iff.mpr
  intro f hf
  have hZero (a b : ℚ) : ∫ x in Ioc (a : ℝ) (b : ℝ), f x = 0 := by
    have h := K.inner_right_of_mem_orthogonal
      (Submodule.subset_span (show rationalIocL2 a b ∈ range (fun p : ℚ × ℚ => rationalIocL2 p.1 p.2) from
        ⟨(a, b), rfl⟩)) hf
    rwa [rationalIocL2, L2.inner_indicatorConstLp_one] at h
  have hLocal : LocallyIntegrable (f : ℝ → ℝ) volume := by
    apply locallyIntegrable_iff.mpr
    intro s hs
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
    exact ((Lp.memLp f).restrict s).integrable (by norm_num)
  let F (x : ℝ) := ∫ r in (0 : ℝ)..x, f r
  have hF : Continuous F := intervalIntegral.continuous_primitive
    (fun a b => intervalIntegrable_iff.mpr
      ((hLocal.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0
  have hRat (q : ℚ) : F q = 0 := by
    obtain hq | hq := le_total (0 : ℝ) (q : ℝ)
    · simpa [F, intervalIntegral.integral_of_le hq] using hZero 0 q
    · simpa [F, intervalIntegral.integral_of_ge hq] using congrArg Neg.neg (hZero q 0)
  have hF₀ : F = 0 := by
    apply Rat.isDenseEmbedding_coe_real.dense.equalizer hF continuous_const
    funext q
    exact hRat q
  rw [Submodule.mem_bot]
  apply Lp.ext
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hLocal, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
    with x hx hz
  have hD : HasDerivAt F (f x) x := hx 0
  rw [hF₀] at hD
  exact (hD.unique (hasDerivAt_const x (0 : ℝ))).trans hz.symm

end SBM

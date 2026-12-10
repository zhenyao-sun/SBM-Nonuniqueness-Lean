import SBM.LikelihoodBasis
import SBM.L2MeasureDomination

open MeasureTheory Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem likelihoodMeasure_le_smul {L : Ω → ℝ} {C : ℝ} (h : ∀ᵐ ω ∂P, L ω ≤ C) :
    likelihoodMeasure P L ≤ ENNReal.ofReal C • P := by
  rw [likelihoodMeasure, ← withDensity_const]
  exact withDensity_mono (h.mono fun _ hω => ENNReal.ofReal_le_ofReal hω)

theorem le_smul_likelihoodMeasure {L : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ ω ∂P, c ≤ L ω) : P ≤ ENNReal.ofReal c⁻¹ • likelihoodMeasure P L := by
  have h' : ENNReal.ofReal c • P ≤ likelihoodMeasure P L := by
    rw [likelihoodMeasure, ← withDensity_const]
    exact withDensity_mono (h.mono fun _ hω => ENNReal.ofReal_le_ofReal hω)
  have hm : ENNReal.ofReal c⁻¹ • (ENNReal.ofReal c • P) ≤
      ENNReal.ofReal c⁻¹ • likelihoodMeasure P L := by
    intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_left' (h' A) _
  rwa [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_smul] at hm

theorem noiseProductMeasure_le_smul {Q : Measure Ω} [SFinite P] [SFinite Q]
    {C : ℝ≥0∞} (h : Q ≤ C • P) :
    noiseProductMeasure Q ≤ C • noiseProductMeasure P := by
  rw [noiseProductMeasure, noiseProductMeasure, ← Measure.prod_smul_left]
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.prod_apply hA, Measure.prod_apply hA]
  exact lintegral_mono' h le_rfl

/-- Predictable L² classes with the same representative are
transported by the canonical dominated-measure map. -/
theorem L2DominationCLM_toLp {A : Type*} [MeasurableSpace A] {μ ν : Measure A}
    {C : ℝ} (hC : 0 ≤ C) (h : ν ≤ ENNReal.ofReal C • μ)
    {f : A → ℝ} (hf : MemLp f 2 μ) (hf' : MemLp f 2 ν) :
    L2DominationCLM hC h (hf.toLp f) = hf'.toLp f := by
  apply Lp.ext
  have hAC : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul h
  exact (L2DominationCLM_ae_eq hC h (hf.toLp f)).trans
    ((hf.coeFn_toLp.filter_mono hAC.ae_le).trans hf'.coeFn_toLp.symm)

end SBM

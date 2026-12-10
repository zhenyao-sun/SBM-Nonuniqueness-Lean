import SBM.PhysicalHeatBridgeFiniteTransform

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SBM

/-- Continuous Brownian driving data in the form needed for backward
bridge reconstruction. The mesh law concerns only independent centered
Gaussian innovations, with no bridge or path-weight assumptions. -/
structure PhysicalBridgeDrivingLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  process : ℝ≥0 → Ω → ℝ
  measurable_process : Measurable (Function.uncurry process)
  continuous_path : ∀ ω, Continuous (process · ω)
  initial_zero_ae : ∀ᵐ ω ∂μ, process 0 ω = 0
  innovation_product : ∀ {n : ℕ} (t : Fin (n + 1) → ℝ≥0), Monotone t →
    (∀ i : Fin n, 0 < t i.succ) →
    μ.map (fun ω i => process (t i.castSucc) ω -
      ((t i.castSucc : ℝ) / (t i.succ : ℝ)) * process (t i.succ) ω) =
        physicalBridgeInnovationProduct (fun i => t i)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The affine pinned path on a physical time interval. -/
noncomputable def physicalBridgePath (W : PhysicalBridgeDrivingLaw μ) (a s y x : ℝ)
    (ω : Ω) (t : ℝ) : ℝ :=
  y + ((t - a) / (s - a)) * (x - y) + W.process (Real.toNNReal (t - a)) ω -
    ((t - a) / (s - a)) * W.process (Real.toNNReal (s - a)) ω

theorem measurable_physicalBridgePath (W : PhysicalBridgeDrivingLaw μ) (a s y x : ℝ) :
    Measurable (fun p : Ω × ℝ => physicalBridgePath W a s y x p.1 p.2) := by
  unfold physicalBridgePath
  have hB : Measurable (fun p : Ω × ℝ => W.process (Real.toNNReal (p.2 - a)) p.1) :=
    W.measurable_process.comp
      ((continuous_real_toNNReal.measurable.comp (measurable_snd.sub_const a)).prodMk measurable_fst)
  have hT : Measurable (fun p : Ω × ℝ => W.process (Real.toNNReal (s - a)) p.1) :=
    W.measurable_process.comp (measurable_const.prodMk measurable_fst)
  exact ((measurable_const.add (((measurable_snd.sub_const a).div_const _).mul_const _)).add hB).sub
    (((measurable_snd.sub_const a).div_const _).mul hT)

theorem continuous_physicalBridgePath (W : PhysicalBridgeDrivingLaw μ) (a s y x : ℝ) (ω : Ω) :
    Continuous (physicalBridgePath W a s y x ω) := by
  unfold physicalBridgePath
  have hB : Continuous (fun t : ℝ => W.process (Real.toNNReal (t - a)) ω) :=
    (W.continuous_path ω).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  fun_prop

theorem physicalBridgePath_terminal (W : PhysicalBridgeDrivingLaw μ) {a s : ℝ}
    (has : a < s) (y x : ℝ) (ω : Ω) : physicalBridgePath W a s y x ω s = x := by
  rw [physicalBridgePath, div_self (sub_ne_zero.mpr has.ne')]
  ring

theorem physicalBridgePath_initial_ae (W : PhysicalBridgeDrivingLaw μ) (a s y x : ℝ) :
    ∀ᵐ ω ∂μ, physicalBridgePath W a s y x ω a = y :=
  W.initial_zero_ae.mono fun ω hω => by simp [physicalBridgePath, hω]

theorem measurable_physicalBridgeDrivingLaw_process (W : PhysicalBridgeDrivingLaw μ) (t : ℝ≥0) :
    Measurable (W.process t) :=
  W.measurable_process.comp (measurable_const.prodMk measurable_id)

end SBM

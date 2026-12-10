import SBM.PhysicalBridgeDrivingLaw

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SBM

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable (W : PhysicalBridgeDrivingLaw μ)

/-- The affine bridge observations satisfy the backward Gaussian
transition formula at every positive pair of elapsed times. -/
theorem physicalBridgePath_backward {a s u v : ℝ} (has : a < s)
    (hv : 0 < v) (y x : ℝ) (ω : Ω) :
    physicalBridgePath W a s y x ω (a + u) =
      y + u / v * (physicalBridgePath W a s y x ω (a + v) - y) +
        (W.process u.toNNReal ω - (u / v) * W.process v.toNNReal ω) := by
  unfold physicalBridgePath
  simp only [add_sub_cancel_left]
  field_simp [hv.ne', (sub_pos.mpr has).ne']
  ring

/-- The joint law of any ordered finite bridge mesh is obtained by
the deterministic backward reconstruction of independent Gaussians. -/
theorem map_physicalBridgePath_mesh {n : ℕ} (a y x : ℝ) (t : Fin (n + 1) → ℝ)
    (ht : Monotone t) (ht₀ : ∀ i, 0 < t i) :
    μ.map (fun ω (i : Fin n) =>
        physicalBridgePath W a (a + t (Fin.last n)) y x ω (a + t i.castSucc)) =
      (physicalBridgeInnovationProduct t).map (physicalBridgePositions n t y x) := by
  let T := t (Fin.last n)
  let φ (e : Fin n → ℝ) := physicalBridgePositions n t y x e
  let tm (i : Fin (n + 1)) := (t i).toNNReal
  let ξ (ω : Ω) (i : Fin n) :=
    W.process (tm i.castSucc) ω -
      ((tm i.castSucc : ℝ) / (tm i.succ : ℝ)) * W.process (tm i.succ) ω
  have hT : a < a + T := lt_add_of_pos_right _ (ht₀ _)
  have hξ : Measurable ξ := measurable_pi_lambda _ fun i =>
    (measurable_physicalBridgeDrivingLaw_process W _).sub
      ((measurable_physicalBridgeDrivingLaw_process W _).const_mul _)
  have hφ : Measurable φ := (measurable_physicalBridgePositions t y).comp
    (measurable_const.prodMk measurable_id)
  have heq : (fun ω (i : Fin n) =>
      physicalBridgePath W a (a + T) y x ω (a + t i.castSucc)) = φ ∘ ξ := by
    funext ω
    let z (i : Fin (n + 1)) := physicalBridgePath W a (a + T) y x ω (a + t i)
    have hz : z (Fin.last n) = x := physicalBridgePath_terminal W hT y x ω
    have hstep (i : Fin n) : z i.castSucc = y + t i.castSucc / t i.succ * (z i.succ - y) + ξ ω i :=
      by simpa only [ξ, tm, Real.coe_toNNReal _ (ht₀ _).le] using
        physicalBridgePath_backward W hT (ht₀ i.succ) y x ω
    have hh := physicalBridgePositions_eq_of_recursion t y z (ξ ω) hstep
    rw [hz] at hh
    exact hh.symm
  change μ.map (fun ω (i : Fin n) => physicalBridgePath W a (a + T) y x ω (a + t i.castSucc)) = _
  rw [heq, ← Measure.map_map hφ hξ]
  have hν : μ.map ξ = physicalBridgeInnovationProduct t := by
    rw [show μ.map ξ = _ from W.innovation_product tm
      (fun _ _ h => Real.toNNReal_mono (ht h)) (fun i => Real.toNNReal_pos.mpr (ht₀ i.succ))]
    congr 1
    funext i
    simp only [tm, Real.coe_toNNReal _ (ht₀ _).le]
  rw [hν]

/-- Integrating a bounded test function of an ordered bridge mesh
reduces the final observation to its conditional heat marginal. -/
theorem integral_physicalBridgePath_mesh_succ {n : ℕ} (a y x : ℝ)
    (t : Fin (n + 2) → ℝ) (ht : Monotone t) (ht₀ : ∀ i, 0 < t i)
    (hT : t (Fin.last n).castSucc < t (Fin.last (n + 1)))
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ w, |f w| ≤ M) :
    (∫ ω, f (fun i => physicalBridgePath W a (a + t (Fin.last (n + 1))) y x ω (a + t i.castSucc))
        ∂μ) =
      ∫ z, (∫ ω, f (Fin.snoc (fun i => physicalBridgePath W a (a + t (Fin.last n).castSucc)
          y z ω (a + t i.castSucc.castSucc)) z) ∂μ)
        ∂heatPointMassBridgeMarginal (t (Fin.last (n + 1)) - t (Fin.last n).castSucc)
          (t (Fin.last n).castSucc) x y := by
  have hmeas (s : ℝ) {m : ℕ} (u : Fin m → ℝ) (z : ℝ) :
      Measurable (fun ω i => physicalBridgePath W a s y z ω (a + u i)) := by
    apply measurable_pi_lambda
    intro i
    have harg : Measurable (fun ω : Ω => (ω, a + u i)) := measurable_id.prodMk measurable_const
    change Measurable ((fun p : Ω × ℝ => physicalBridgePath W a s y z p.1 p.2) ∘
      (fun ω : Ω => (ω, a + u i)))
    exact (measurable_physicalBridgePath W a s y z).comp harg
  have he (m : ℕ) (u : Fin (m + 1) → ℝ) (h : Monotone u) (h₀ : ∀ i, 0 < u i)
      (z : ℝ) {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) :
      (∫ ω, g (fun i => physicalBridgePath W a (a + u (Fin.last m)) y z ω
        (a + u i.castSucc)) ∂μ) =
        ∫ e, g (physicalBridgePositions m u y z e) ∂physicalBridgeInnovationProduct u := by
    let Z (ω : Ω) (i : Fin m) :=
      physicalBridgePath W a (a + u (Fin.last m)) y z ω (a + u i.castSucc)
    have hZ : Measurable Z := hmeas _ (u ∘ Fin.castSucc) z
    have hP : Measurable (physicalBridgePositions m u y z) :=
      (measurable_physicalBridgePositions u y).comp (measurable_const.prodMk measurable_id)
    change (∫ ω, g (Z ω) ∂μ) = _
    rw [← integral_map hZ.aemeasurable hg.aestronglyMeasurable,
      show μ.map Z = _ from map_physicalBridgePath_mesh W a y z u h h₀,
      integral_map hP.aemeasurable hg.aestronglyMeasurable]
  rw [he (n + 1) t ht ht₀ x hf, integral_physicalBridgePositions_succ t y x (ht₀ _) hT hf hM]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    have hm : Measurable (fun w : Fin n → ℝ => f (Fin.snoc w z)) := by
      apply hf.comp
      apply measurable_pi_lambda
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact measurable_const
      · simp only [Fin.snoc_castSucc]; exact measurable_pi_apply j
    exact (he n (t ∘ Fin.castSucc) (ht.comp (fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr h)) (fun i => ht₀ i.castSucc) z hm).symm

end SBM

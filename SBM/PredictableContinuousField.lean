import SBM.PredictableContinuousControl

open MeasureTheory Set Filter Function
open scoped Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A jointly continuous adapted field is predictable on positive
time. All spatial evaluations can be assembled from the scalar
predictability theorem without changing the field at any point. -/
theorem StochasticBasis.predictable_continuousField (F : StochasticBasis Ω P) (U : Field Ω)
    (hAdapted : ∀ t ≥ 0, ∀ x, Measurable[F.filtration t] (fun ω => U ω t x))
    (hTime : ∀ ω x, ContinuousOn (fun t => U ω t x) (Ici (0 : ℝ)))
    (hSpace : ∀ ω t, Continuous (U ω t)) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => if 0 < z.2.1 then U z.1 z.2.1 z.2.2 else 0) := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  let X (z : Ω × SpaceTime) : ℝ := if 0 < z.2.1 then z.2.2 else 0
  have hX : Measurable X := by
    intro A hA
    let Q : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ (univ : Set SpaceTime)}
    have hQ : MeasurableSet Q := F.predictable_spaceTime MeasurableSet.univ
    have hPre : X ⁻¹' A = {z | 0 < z.2.1 ∧ z.2 ∈ Prod.snd ⁻¹' A} ∪
        (if (0 : ℝ) ∈ A then Qᶜ else ∅) := by
      ext z
      by_cases hz : 0 < z.2.1 <;> by_cases ha : (0 : ℝ) ∈ A <;> simp [X, Q, hz, ha]
    rw [hPre]
    exact (F.predictable_spaceTime (measurable_snd hA)).union
      (by split <;> [exact hQ.compl; exact MeasurableSet.empty])
  let V (N : ℕ) (x : ℝ) (z : Ω × SpaceTime) := if z.2.1 ∈ Ioc 0 (N : ℝ) then U z.1 z.2.1 x else 0
  have hScalar (N : ℕ) (x : ℝ) : Measurable (V N x) := by
    simpa only [V, mul_one] using F.predictable_continuousControl (s := 0) (T := (N : ℝ))
      le_rfl (fun t ω => U ω t x) (fun _ => (1 : ℝ))
      (fun t ht => hAdapted t ht.1 x)
      (fun ω => (hTime ω x).mono (fun _ ht => ht.1)) measurable_const
  have hSpatial (N : ℕ) (z : Ω × SpaceTime) : Continuous (fun x => V N x z) := by
    by_cases h : z.2.1 ∈ Ioc 0 (N : ℝ)
    · simpa only [V, h, if_true] using hSpace z.1 z.2.1
    · simpa only [V, h, if_false] using (continuous_const (y := (0 : ℝ)))
  have hN (N : ℕ) : Measurable (fun z : Ω × SpaceTime => V N (X z) z) :=
    (measurable_uncurry_of_continuous_of_measurable (hSpatial N) (hScalar N)).comp
      (hX.prodMk measurable_id)
  refine measurable_of_tendsto_metrizable hN (tendsto_pi_nhds.mpr fun z => ?_)
  by_cases ht : 0 < z.2.1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈z.2.1⌉₊] with N hN
    have hn : z.2.1 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    simp only [V, X, if_pos ht, if_pos (show z.2.1 ∈ Ioc 0 (N : ℝ) from ⟨ht, hn⟩)]
  · simp only [V, if_neg ht]
    have hno (N : ℕ) : z.2.1 ∉ Ioc 0 (N : ℝ) := fun h => ht h.1
    simpa only [hno, if_false] using (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (0 : ℝ)))

end SBM

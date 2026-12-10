import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.ContinuousOn

open MeasureTheory Set Filter Topology

namespace SBM

/-- Continuous modifications on a countable nested exhaustion
glue to a single continuous modification. Continuity and agreement
on dense countable observations make the good event measurable. -/
theorem continuousModification_of_exhaustion {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} (domain : Set X) (K : ℕ → Set X) (hK : Monotone K) (hSub : ∀ n, K n ⊆ domain)
    (hNear : ∀ x ∈ domain, ∃ n, K n ∈ 𝓝[domain] x)
    (d : ∀ n, ℕ → K n) (hd : ∀ n, DenseRange (d n))
    (original : X → Ω → ℝ) (part : ℕ → X → Ω → ℝ)
    (hMeas : ∀ n x, x ∈ K n → Measurable (part n x))
    (hCont : ∀ n ω, ContinuousOn (fun x => part n x ω) (K n))
    (hSame : ∀ n x, x ∈ K n → part n x =ᵐ[P] original x) :
    ∃ Y : X → Ω → ℝ, (∀ x ∈ domain, Measurable (Y x)) ∧
      (∀ ω, ContinuousOn (fun x => Y x ω) domain) ∧ ∀ x ∈ domain, Y x =ᵐ[P] original x := by
  classical
  let Good : Set Ω := {ω | ∀ n m j, n ≤ m → part n (d n j) ω = part m (d n j) ω}
  have hGoodMeas : MeasurableSet Good := by
    change MeasurableSet {ω | ∀ n m j, n ≤ m → part n (d n j) ω = part m (d n j) ω}
    simp_rw [setOf_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iInter fun j => ?_
    by_cases h : n ≤ m
    · exact MeasurableSet.iInter fun _ => measurableSet_eq_fun
        (hMeas n _ (d n j).property) (hMeas m _ (hK h (d n j).property))
    · simp [h]
  have hGood : ∀ᵐ ω ∂P, ω ∈ Good := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    apply ae_all_iff.mpr
    intro j
    by_cases h : n ≤ m
    · exact ((hSame n _ (d n j).property).trans (hSame m _ (hK h (d n j).property)).symm).mono
        (fun _ heq _ => heq)
    · exact ae_of_all _ fun _ hh => (h hh).elim
  have hAgree {ω : Ω} (hω : ω ∈ Good) {n m : ℕ} (hnm : n ≤ m) {x : X} (hx : x ∈ K n) :
      part n x ω = part m x ω := by
    have hCn : Continuous (fun p : K n => part n p ω) := continuousOn_iff_continuous_restrict.mp (hCont n ω)
    have hCm : Continuous (fun p : K n => part m p ω) :=
      continuousOn_iff_continuous_restrict.mp ((hCont m ω).mono (hK hnm))
    have hClosed : IsClosed {p : K n | part n p ω = part m p ω} := isClosed_eq hCn hCm
    have hRange : range (d n) ⊆ {p : K n | part n p ω = part m p ω} := by
      rintro _ ⟨j, rfl⟩
      exact hω n m j hnm
    exact closure_minimal hRange hClosed ((hd n) ⟨x, hx⟩)
  let idx (x : X) := if hx : x ∈ domain then (hNear x hx).choose else 0
  have hIdx (x : X) (hx : x ∈ domain) : x ∈ K (idx x) := by
    rw [show idx x = (hNear x hx).choose from dif_pos hx]
    exact mem_of_mem_nhdsWithin hx (hNear x hx).choose_spec
  let Y (x : X) (ω : Ω) := if ω ∈ Good then part (idx x) x ω else 0
  have hLocal {ω : Ω} (hω : ω ∈ Good) (n : ℕ) {x : X} (hx : x ∈ K n) : Y x ω = part n x ω := by
    have hxi := hIdx x (hSub n hx)
    rw [show Y x ω = part (idx x) x ω from if_pos hω]
    rcases le_total (idx x) n with h | h
    · exact hAgree hω h hxi
    · exact (hAgree hω h hx).symm
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro x hx
    exact Measurable.ite hGoodMeas (hMeas _ _ (hIdx x hx)) measurable_const
  · intro ω
    by_cases hω : ω ∈ Good
    · intro x hx
      obtain ⟨n, hn⟩ := hNear x hx
      have hk := mem_of_mem_nhdsWithin hx hn
      have hc := (hCont n ω x hk).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hn) : 𝓝[domain] x ≤ 𝓝[K n] x)
      have he : ∀ᶠ y in 𝓝[domain] x, y ∈ K n := hn
      exact ContinuousWithinAt.congr_of_eventuallyEq hc (he.mono fun _ h => hLocal hω n h) (hLocal hω n hk)
    · simpa only [Y, if_neg hω] using (continuousOn_const : ContinuousOn (fun _ : X => (0 : ℝ)) domain)
  · intro x hx
    filter_upwards [hGood, hSame (idx x) x (hIdx x hx)] with ω hω he
    exact (if_pos hω).trans he

end SBM

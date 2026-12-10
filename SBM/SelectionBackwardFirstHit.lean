import SBM.PredictableStopping
import Mathlib.Probability.Process.Stopping

open MeasureTheory Filter Set
open scoped Topology

namespace SBM.SelectionBackwardFirstHit

open SBM.SelectionSignedSourceMass

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {F : Filtration ℝ m₀}

private noncomputable def rightEnvelope (Y E : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  max (|Y t ω|) (E t ω)

/-- Stop at the first closed crossing of the common cap by either tested
coordinate or the adapted envelope for the bracket densities. -/
noncomputable def firstHit (T K : ℝ) (X Y E : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  clampedFirstHit T {r ∈ Icc 0 T | K ≤ |X r ω| ∨ K ≤ rightEnvelope Y E r ω}

omit m₀ in
theorem firstHit_mem_Icc {T K : ℝ} (hT : 0 ≤ T) (X Y E : ℝ → Ω → ℝ) (ω : Ω) :
    firstHit T K X Y E ω ∈ Icc 0 T :=
  (clampedFirstHit_spec hT (fun _ hr => hr.1)).1

theorem firstHit_isStoppingTime {T K : ℝ} (hT : 0 ≤ T) {X Y E : ℝ → Ω → ℝ}
    (hX : Adapted F X) (hY : Adapted F Y) (hE : Adapted F E)
    (hXc : ∀ ω, Continuous (fun r => X r ω))
    (hYc : ∀ ω, Continuous (fun r => Y r ω))
    (hEc : ∀ ω, Continuous (fun r => E r ω)) :
    IsStoppingTime F (firstHit T K X Y E) := by
  let q (ω : Ω) (r : ℝ) := max (|X r ω|) (rightEnvelope Y E r ω)-K
  have hqm (r : ℝ) (_ : r ∈ Icc 0 T) : Measurable[F r] (fun ω => q ω r) := by
    dsimp only [q,rightEnvelope]
    exact ((continuous_abs.measurable.comp (hX r).measurable).max
      ((continuous_abs.measurable.comp (hY r).measurable).max (hE r).measurable)).sub_const K
  have hqc (ω : Ω) : ContinuousOn (q ω) (Icc 0 T) :=
    (((hXc ω).abs.max ((hYc ω).abs.max (hEc ω))).sub continuous_const).continuousOn
  convert SBM.isStoppingTime_clampedFirstHit F hT hqm hqc using 1
  funext ω
  unfold firstHit
  congr 1
  ext r
  simp only [mem_setOf_eq,q,sub_nonneg,le_max_iff]

omit m₀ in
/-- The cap holds at the actual stopping time, including a hit that touches
the threshold and a stop at time zero. The initial values must meet the cap. -/
theorem firstHit_bounds {T K : ℝ} (hT : 0 ≤ T) {X Y E : ℝ → Ω → ℝ} {ω : Ω}
    (hXc : ContinuousOn (fun r => X r ω) (Icc 0 T))
    (hYc : ContinuousOn (fun r => Y r ω) (Icc 0 T))
    (hEc : ContinuousOn (fun r => E r ω) (Icc 0 T))
    (hX₀ : |X 0 ω| ≤ K) (hY₀ : |Y 0 ω| ≤ K) (hE₀ : E 0 ω ≤ K)
    {r : ℝ} (hr : r ∈ Icc 0 (firstHit T K X Y E ω)) :
    |X r ω| ≤ K ∧ |Y r ω| ≤ K ∧ E r ω ≤ K := by
  have hA : ContinuousOn (fun r => rightEnvelope Y E r ω) (Icc 0 T) :=
    hYc.abs.sup hEc
  have h := clampedFirstHit_caps hT hXc hA hX₀ (max_le hY₀ hE₀) r hr
  exact ⟨h.1,(le_max_left _ _).trans h.2,(le_max_right _ _).trans h.2⟩

omit m₀ in
theorem firstHit_stopped_bounds {T K : ℝ} (hT : 0 ≤ T) {X Y E : ℝ → Ω → ℝ} {ω : Ω}
    (hXc : ContinuousOn (fun r => X r ω) (Icc 0 T))
    (hYc : ContinuousOn (fun r => Y r ω) (Icc 0 T))
    (hEc : ContinuousOn (fun r => E r ω) (Icc 0 T))
    (hX₀ : |X 0 ω| ≤ K) (hY₀ : |Y 0 ω| ≤ K) (hE₀ : E 0 ω ≤ K)
    {r : ℝ} (hr : 0 ≤ r) :
    |stoppedProcess X (firstHit T K X Y E) r ω| ≤ K ∧
    |stoppedProcess Y (firstHit T K X Y E) r ω| ≤ K ∧
    stoppedProcess E (firstHit T K X Y E) r ω ≤ K :=
  firstHit_bounds hT hXc hYc hEc hX₀ hY₀ hE₀
    ⟨le_min hr (firstHit_mem_Icc hT X Y E ω).1,min_le_right _ _⟩

omit m₀ in
/-- Every continuous path on the compact time interval eventually has no
crossing as the caps increase. This gives eventual endpoint agreement. -/
theorem firstHit_eventually_eq_end {T : ℝ} (hT : 0 ≤ T) {K : ℕ → ℝ}
    (hK : Tendsto K atTop atTop) {X Y E : ℝ → Ω → ℝ} (ω : Ω)
    (hXc : ContinuousOn (fun r => X r ω) (Icc 0 T))
    (hYc : ContinuousOn (fun r => Y r ω) (Icc 0 T))
    (hEc : ContinuousOn (fun r => E r ω) (Icc 0 T)) :
    ∀ᶠ n in atTop, firstHit T (K n) X Y E ω = T := by
  let Z (r : ℝ) := max (|X r ω|) (rightEnvelope Y E r ω)
  have hz : ContinuousOn Z (Icc 0 T) := hXc.abs.sup (hYc.abs.sup hEc)
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hz
  filter_upwards [hK.eventually_gt_atTop (Z v)] with n hn
  have he : ¬ ({r ∈ Icc 0 T | K n ≤ |X r ω| ∨ K n ≤ rightEnvelope Y E r ω} : Set ℝ).Nonempty := by
    rintro ⟨r,hr,hs⟩
    exact (not_le_of_gt hn) ((le_max_iff.mpr hs).trans (hv hr))
  rw [firstHit,clampedFirstHit,if_neg he]

end SBM.SelectionBackwardFirstHit

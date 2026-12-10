import SBM.BackwardShiftedMartingales
import SBM.BackwardBoundedExponential

open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory.Measure

namespace SBM.SelectionBackwardLocalization

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ m₀} {T : ℝ}

/-- The past for a shifted backward test starts at the original
conditioning time, and is constant for negative new times. -/
def shiftTestTime (s t : ℝ) : ℝ := s + max 0 t

theorem monotone_shiftTestTime (s : ℝ) : Monotone (shiftTestTime s) :=
  fun _ _ h => add_le_add_left (max_le_max_left _ h) s

private theorem shiftTestTime_le (s t : ℝ) : s ≤ shiftTestTime s t :=
  le_add_of_nonneg_right (le_max_left _ _)

private theorem intervalIntegral_shiftTestTime {g : ℝ → ℝ} {s t : ℝ} (ht : 0 ≤ t) :
    (∫ r in 0..t, g (s + r)) = ∫ r in s..shiftTestTime s t, g r := by
  rw [intervalIntegral.integral_comp_add_left, add_zero, shiftTestTime, max_eq_right ht]

set_option maxHeartbeats 1500000 in
/-- Exact backward pair identities restrict to any deterministic
later starting time, using the compensators' increments on that slab. -/
noncomputable def BackwardPair.shift (p : BackwardPair P F T) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hLp : ∀ t, MemLp (p.M t) 2 P ∧ MemLp (p.N t) 2 P) :
    BackwardPair P (reindexFiltration F (shiftTestTime s) (monotone_shiftTestTime s)) (T - s) := by
  let r := shiftTestTime s
  have hMono := monotone_shiftTestTime s
  have hAfter (t : ℝ) := shiftTestTime_le s t
  have hRc : Continuous r := continuous_const.add (continuous_const.max continuous_id)
  have h₀ : r 0 = s := by simp [r, shiftTestTime]
  have hR (t : ℝ) (ht : t ∈ Icc 0 (T - s)) : r t ∈ Icc 0 T := by
    dsimp [r, shiftTestTime]
    rw [max_eq_right ht.1]
    exact ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
  have hInterval (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 T) (t : ℝ)
      (ht : t ∈ Icc 0 (T - s)) : IntervalIntegrable g volume s (r t) := by
    apply hg.mono_set
    rw [uIcc_of_le (hs.1.trans hs.2), uIcc_of_le (hAfter t)]
    exact fun _ h => ⟨hs.1.trans h.1, h.2.trans (hR t ht).2⟩
  have htEnd : T - s ∈ Icc 0 (T - s) := ⟨sub_nonneg.mpr hs.2, le_rfl⟩
  have hrEnd : r (T - s) = T := by
    dsimp [r, shiftTestTime]
    rw [max_eq_right htEnd.1]
    ring
  have hShiftI (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 T) :
      IntervalIntegrable (fun t => g (s + t)) volume 0 (T - s) := by
    have hi := hInterval g hg (T - s) htEnd
    rw [hrEnd] at hi
    have hcomp : IntervalIntegrable (fun t => g (s + t)) volume (s - s) (T - s) :=
      hi.comp_add_left s
    exact Eq.mp (congrArg (fun a : ℝ =>
      IntervalIntegrable (fun t => g (s + t)) volume a (T - s)) (sub_self s)) hcomp
  have hShiftA (q : Ω) (t : ℝ) (ht : t ∈ Icc 0 (T - s)) :
      p.A (r t) q - p.A s q = ∫ v in 0..t, p.a q (s + v) := by
    rw [intervalIntegral_shiftTestTime ht.1, p.A_primitive _ (hR t ht), p.A_primitive _ hs,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((p.a_integrable q).mono_set (by
          rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
          exact Icc_subset_Icc_right hs.2))
        (hInterval _ (p.a_integrable q) t ht)]
    ring
  have hShiftC (q : Ω) (t : ℝ) (ht : t ∈ Icc 0 (T - s)) :
      p.C (r t) q - p.C s q = ∫ v in 0..t, p.c q (s + v) := by
    rw [intervalIntegral_shiftTestTime ht.1, p.C_primitive _ (hR t ht), p.C_primitive _ hs,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((p.c_integrable q).mono_set (by
          rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
          exact Icc_subset_Icc_right hs.2))
        (hInterval _ (p.c_integrable q) t ht)]
    ring
  refine
    { X := fun t => p.X (r t)
      Y := fun t => p.Y (r t)
      E := fun t => p.E (r t)
      M := fun t q => p.M (r t) q - p.M s q
      N := fun t q => p.N (r t) q - p.N s q
      A := fun t q => p.A (r t) q - p.A s q
      C := fun t q => p.C (r t) q - p.C s q
      a := fun q t => p.a q (s + t)
      c := fun q t => p.c q (s + t)
      X_adapted := fun t => p.X_adapted (r t)
      Y_adapted := fun t => p.Y_adapted (r t)
      E_adapted := fun t => p.E_adapted (r t)
      X_continuous := fun q => (p.X_continuous q).comp hRc
      Y_continuous := fun q => (p.Y_continuous q).comp hRc
      E_continuous := fun q => (p.E_continuous q).comp hRc
      M_continuous := fun q => ((p.M_continuous q).comp hRc).sub continuous_const
      N_continuous := fun q => ((p.N_continuous q).comp hRc).sub continuous_const
      A_continuous := fun q => ((p.A_continuous q).comp hRc).sub continuous_const
      C_continuous := fun q => ((p.C_continuous q).comp hRc).sub continuous_const
      M_martingale := martingale_increment_reindex p.M_martingale hMono hAfter
      N_martingale := martingale_increment_reindex p.N_martingale hMono hAfter
      square_martingale := ?_
      cross_martingale := martingale_increment_cross_reindex p.M_martingale p.N_martingale
        (fun t => (hLp t).1) (fun t => (hLp t).2) p.cross_martingale hMono hAfter
      a_measurable := fun q => (p.a_measurable q).comp (measurable_const.add measurable_id)
      c_measurable := fun q => (p.c_measurable q).comp (measurable_const.add measurable_id)
      a_integrable := fun q => hShiftI _ (p.a_integrable q)
      c_integrable := fun q => hShiftI _ (p.c_integrable q)
      envelope := ?_
      A_primitive := fun t ht q => hShiftA q t ht
      C_primitive := fun t ht q => hShiftC q t ht
      X_decomposition := ?_
      Y_decomposition := ?_ }
  · have hSq : Martingale (fun t q => p.M t q * p.M t q - p.A t q) F P := by
      simpa only [pow_two] using p.square_martingale
    simpa only [pow_two] using martingale_increment_cross_reindex p.M_martingale p.M_martingale
      (fun t => (hLp t).1) (fun t => (hLp t).1) hSq hMono hAfter
  · intro q
    have hMaps : MapsTo (fun t : ℝ => s + t) (Ioc 0 (T - s)) (Ioc 0 T) := by
      intro t ht
      exact ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
    have hp := ((measurePreserving_add_left volume s).quasiMeasurePreserving.restrict hMaps).ae (p.envelope q)
    filter_upwards [hp, ae_restrict_mem (μ := volume) (s := Ioc 0 (T - s)) measurableSet_Ioc] with t he ht
    simpa only [r, shiftTestTime, max_eq_right ht.1.le] using he
  · intro t ht q
    rw [h₀, p.X_decomposition _ hs, p.X_decomposition _ (hR t ht)]
    ring
  · intro t ht q
    rw [h₀, p.Y_decomposition _ hs, p.Y_decomposition _ (hR t ht)]
    ring

set_option maxHeartbeats 1500000 in
/-- Bounded backward exponential products have the conditional
endpoint equality at every deterministic time in the test slab. -/
theorem BackwardPair.condExp_terminal_signed_product_eq (p : BackwardPair P F T)
    (hLp : ∀ t, MemLp (p.M t) 2 P ∧ MemLp (p.N t) 2 P)
    {s : ℝ} (hs : s ∈ Icc 0 T) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |Real.exp (-p.X t ω) * p.Y t ω| ≤ B) :
    P[(fun q => Real.exp (-p.X T q) * p.Y T q) | F s] =ᵐ[P]
      fun q => Real.exp (-p.X s q) * p.Y s q := by
  let Q := p.shift hs hLp
  let X (t : ℝ) (q : Ω) := Real.exp (-p.X t q) * p.Y t q
  have hr (t : ℝ) (ht : t ∈ Icc 0 (T - s)) : shiftTestTime s t ∈ Icc 0 T := by
    dsimp [shiftTestTime]
    rw [max_eq_right ht.1]
    exact ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
  have hQ : ∀ᵐ q ∂P, ∀ t ∈ Icc 0 (T - s), |Real.exp (-Q.X t q) * Q.Y t q| ≤ B :=
    hBound.mono fun q hq t ht => hq _ (hr t ht)
  have hXm (t : ℝ) : StronglyMeasurable[F t] (X t) :=
    ((((p.X_adapted t).measurable.neg).exp).mul (p.Y_adapted t).measurable).stronglyMeasurable
  have hXi (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (X t) P :=
    Integrable.of_bound ((hXm t).mono (F.le t)).aestronglyMeasurable B
      (hBound.mono fun q hq => (Real.norm_eq_abs _).trans_le (hq t ht))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hXi T ⟨hs.1.trans hs.2, le_rfl⟩)
    (fun _ _ _ => (hXi s hs).integrableOn) ?_ (hXm s).aestronglyMeasurable
  intro S hS _
  have hS' : MeasurableSet[reindexFiltration F (shiftTestTime s) (monotone_shiftTestTime s) 0] S := by
    change MeasurableSet[F (shiftTestTime s 0)] S
    simpa [shiftTestTime] using hS
  have he := Q.setIntegral_terminal_signed_product_eq (sub_nonneg.mpr hs.2) hB hQ hS'
  change (∫ q in S, X (shiftTestTime s (T - s)) q ∂P) = ∫ q in S, X (shiftTestTime s 0) q ∂P at he
  have hrEnd : shiftTestTime s (T - s) = T := by
    unfold shiftTestTime
    rw [max_eq_right (sub_nonneg.mpr hs.2)]
    ring
  rw [hrEnd, show shiftTestTime s 0 = s by simp [shiftTestTime]] at he
  exact he.symm

end SBM.SelectionBackwardLocalization

import SBM.PredictableHistory

open MeasureTheory Set
open scoped BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A deterministic space test of a predictable source restricted
to times through `t` is measurable in the history through `t`. -/
theorem StochasticBasis.measurable_history_testedSource (F : StochasticBasis Ω P)
    {t : ℝ} (ht : 0 ≤ t) (source : Field Ω)
    (hSource : Measurable[F.predictable] (fun z : Ω × SpaceTime => source z.1 z.2.1 z.2.2))
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable[(F.filtration t).prod inferInstance]
      (fun p : Ω × ℝ => ∫ x, φ x * (if p.2 ≤ t then source p.1 p.2 x else 0)) := by
  have hh := F.measurable_history ht source hSource
  letI : MeasurableSpace Ω := F.filtration t
  have hs : Measurable (fun z : (Ω × ℝ) × ℝ => if z.1.2 ≤ t then source z.1.1 z.1.2 z.2 else 0) :=
    hh.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact ((hφ.comp measurable_snd).mul hs).stronglyMeasurable.integral_prod_right'.measurable

/-- The tested source at a fixed time is adapted. -/
theorem StochasticBasis.measurable_testedSource (F : StochasticBasis Ω P)
    {r : ℝ} (hr : 0 ≤ r) (source : Field Ω)
    (hSource : Measurable[F.predictable] (fun z : Ω × SpaceTime => source z.1 z.2.1 z.2.2))
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable[F.filtration r] (fun ω => ∫ x, φ x * source ω r x) := by
  have hh := F.measurable_history_testedSource hr source hSource hφ
  letI : MeasurableSpace Ω := F.filtration r
  have h : Measurable (fun ω => ∫ x, φ x * (if r ≤ r then source ω r x else 0)) :=
    hh.comp (measurable_id.prodMk (measurable_const (a := r)))
  simpa only [if_pos (le_refl r)] using h

/-- A spatially tested source integrated up to the end of a slot
is measurable at that end. -/
theorem StochasticBasis.measurable_testedSourcePrimitive (F : StochasticBasis Ω P)
    {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ t) (source : Field Ω)
    (hSource : Measurable[F.predictable] (fun z : Ω × SpaceTime => source z.1 z.2.1 z.2.2))
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable[F.filtration t] (fun ω => ∫ r in s..t, ∫ x, φ x * source ω r x) := by
  have hh := F.measurable_history_testedSource ht source hSource hφ
  letI : MeasurableSpace Ω := F.filtration t
  have h := hh.stronglyMeasurable
    |>.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioc s t)) |>.measurable
  convert h using 1
  funext ω
  rw [intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [if_pos hr.2]

/-- A tested primitive splits into its completed slots and the last
partial slot whenever the rate is integrable on the full horizon. -/
theorem testedSourcePrimitive_eq_slotSum (clock : ℕ → ℝ) (hc : Monotone clock) (h₀ : clock 0 = 0)
    (f : ℝ → ℝ) {T t : ℝ} {i : ℕ} (hi : clock i ≤ t) (ht : t ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    (∫ r in 0..t, f r) =
      (∑ j ∈ Finset.range i, ∫ r in clock j..clock (j + 1), f r) + ∫ r in clock i..t, f r := by
  have hNonneg (j : ℕ) : 0 ≤ clock j := h₀ ▸ hc (Nat.zero_le j)
  have hT : 0 ≤ T := ((hNonneg i).trans hi).trans ht
  have hSub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable f volume a b := by
    apply hf.mono_set
    simpa only [uIcc_of_le hab, uIcc_of_le hT] using Icc_subset_Icc ha hb
  have hSum := intervalIntegral.sum_integral_adjacent_intervals (a := clock) (n := i) (f := f) (μ := volume)
    (fun j hj => hSub (hNonneg j) (hc (Nat.le_succ j)) ((hc hj).trans (hi.trans ht)))
  rw [hSum, h₀]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hSub le_rfl (hNonneg i) (hi.trans ht)) (hSub (hNonneg i) hi ht)).symm

/-- A point between the initial and final boundaries is in a closed
slot of the finite grid. -/
theorem exists_mem_chronologicalSlot (clock : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (h₀ : clock 0 ≤ t) (ht : t ≤ clock n) :
    ∃ i : Fin n, t ∈ Icc (clock i) (clock (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : clock n ≤ t
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, h, ht⟩
    · have hpos : 0 < n := by
        by_contra hneg
        have hz : n = 0 := by omega
        exact h (hz ▸ h₀)
      obtain ⟨i, hi⟩ := ih hpos (le_of_not_ge h)
      exact ⟨i.castSucc, hi⟩

/-- Once a rate is zero after its final boundary, the primitive at
any later time equals the primitive at that boundary. -/
theorem testedSourcePrimitive_eq_end {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t)
    (f : ℝ → ℝ) (hStop : ∀ r > T, f r = 0) :
    (∫ r in 0..t, f r) = ∫ r in 0..T, f r := by
  rw [intervalIntegral.integral_of_le (hT.trans ht), intervalIntegral.integral_of_le hT,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    by_cases hr : r ∈ Ioc (0 : ℝ) T
    · have hrt : r ∈ Ioc (0 : ℝ) t := ⟨hr.1, hr.2.trans ht⟩
      rw [indicator_of_mem hrt, indicator_of_mem hr]
    · rw [indicator_of_notMem hr]
      by_cases hrt : r ∈ Ioc (0 : ℝ) t
      · rw [indicator_of_mem hrt, hStop r (lt_of_not_ge fun h => hr ⟨hrt.1, h⟩)]
      · rw [indicator_of_notMem hrt]

end SBM

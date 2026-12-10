import SBM.SelectionGoodInitialEvent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Finset
open scoped BigOperators

namespace SBM.SelectionFiniteSeparationTest

open SBM.SelectionGoodInitialEvent

/-- A signed test with mean pairing of order `q` and squared norm of
order `q` forces a squared field difference of order `q`. -/
theorem separationTest_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {q c K : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (hK : 0 < K)
    (hpair : c * q ≤ ∫ p, f p * g p ∂μ)
    (hsize : (∫ p, f p ^ 2 ∂μ) ≤ K * q) :
    (c ^ 2 / K) * q ≤ ∫ p, g p ^ 2 ∂μ := by
  by_cases hq₀ : q = 0
  · rw [hq₀, mul_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq₀)
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have habsf : MemLp (fun p => |f p|) 2 μ := by simpa only [Real.norm_eq_abs] using hf.norm
  have habsg : MemLp (fun p => |g p|) 2 μ := by simpa only [Real.norm_eq_abs] using hg.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (ae_of_all _ fun p => abs_nonneg (f p)) (ae_of_all _ fun p => abs_nonneg (g p))
    (by simpa using habsf) (by simpa using habsg)
  have hp' : c * q ≤ ∫ p, |f p| * |g p| ∂μ := hpair.trans
    (integral_mono (hf.integrable_mul hg) (habsf.integrable_mul habsg) (fun p => by
      rw [← abs_mul]
      exact le_abs_self _))
  have hs : c * q ≤ Real.sqrt (∫ p, f p ^ 2 ∂μ) * Real.sqrt (∫ p, g p ^ 2 ∂μ) := by
    refine hp'.trans ?_
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using hcs
  have hroot := hs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsize) (Real.sqrt_nonneg _))
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le hq) hroot 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hK.le hq),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  have hcancel : c ^ 2 * q ≤ K * (∫ p, g p ^ 2 ∂μ) := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [hsq]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hK).2 (by simpa only [mul_comm K] using hcancel)

/-- Exact integration of the later response over the good selected
event. The signed projection identity is the finite-sign conditional
average, while the lower bound is only a conditional local response. -/
theorem response_test_lower {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {κ : Measure E} {g : MeasurableSpace Ω}
    (hg : g ≤ mΩ) {A B : Set Ω} (hAB : MeasurableSet[g] (A ∩ B))
    {R : Ω → ℝ} (hR : Integrable R μ) {f d : E → ℝ} {c p m : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hgood : p * μ.real A ≤ μ.real (A ∩ B))
    (hresponse : ∀ᵐ ω ∂μ.restrict (A ∩ B), c * m ≤ (μ[R | g]) ω)
    (hprojection : (∫ z, f z * d z ∂κ) = ∫ ω in A ∩ B, R ω ∂μ) :
    (c * p) * (m * μ.real A) ≤ ∫ z, f z * d z ∂κ := by
  rw [hprojection]
  have hr := selection_integral_ge_of_condExp hg hAB hR hresponse
  exact (le_of_eq (by ring : c * p * (m * μ.real A) = (c * m) * (p * μ.real A))).trans
    ((mul_le_mul_of_nonneg_left hgood (mul_nonneg hc hm)).trans hr)

/-- A response window can be translated into the deterministic time
slab without losing its length or the integrated lower bound. -/
theorem separation_time_window_le {s H a b k : ℝ} (hH : 0 < H)
    (ha : a ≤ s + H) (hb : s + 2 * H ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hf₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] f)
    (hpoint : ∀ᵐ t ∂volume.restrict (Ioc H (2 * H)), k ≤ f (s + t)) :
    H * k ≤ ∫ t in a..b, f t := by
  have htime : H ≤ 2 * H := by linarith
  have hst : s + H ≤ s + 2 * H := add_le_add_left htime s
  have hsub : IntervalIntegrable f volume (s + H) (s + 2 * H) :=
    hf.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le (ha.trans (hst.trans hb))]
      exact Icc_subset_Icc ha hb)
  have hshift : IntervalIntegrable (fun t => f (s + t)) volume H (2 * H) := by
    simpa using hsub.comp_add_left s
  calc
    _ = ∫ _t in H..2 * H, k := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ t in H..2 * H, f (s + t) := by
      rw [intervalIntegral.integral_of_le htime, intervalIntegral.integral_of_le htime]
      exact integral_mono_ae (integrable_const _) hshift.1 hpoint
    _ = ∫ t in s + H..s + 2 * H, f t := intervalIntegral.integral_comp_add_left f s
    _ ≤ _ := intervalIntegral.integral_mono_interval ha hst hb hf₀ hf

/-- Integrate one sign's quantitative conditional response over the
translated window. The projection hypothesis concerns just the
integrated test pairing after the finite-sign average. -/
theorem oneSign_responseEnergy {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {κ : Measure E} {g : MeasurableSpace Ω}
    (hg : g ≤ mΩ) {A B : Set Ω} (hAB : MeasurableSet[g] (A ∩ B))
    {m c p K s H a b : ℝ} (hm : 0 ≤ m) (hc : 0 < c) (hp : 0 < p) (hK : 0 < K)
    (hH : 0 < H) (ha : a ≤ s + H) (hb : s + 2 * H ≤ b)
    (hgood : p * μ.real A ≤ μ.real (A ∩ B))
    {R : ℝ → Ω → ℝ} {f d : ℝ → E → ℝ} {energy : ℝ → ℝ}
    (hfield : ∀ᵐ t ∂volume.restrict (Ioc H (2 * H)),
      MemLp (f t) 2 κ ∧ MemLp (d t) 2 κ ∧ Integrable (R t) μ ∧
      (∀ᵐ ω ∂μ.restrict (A ∩ B), c * m ≤ (μ[R t | g]) ω) ∧
      (∫ z, f t z * d t z ∂κ) = (∫ ω in A ∩ B, R t ω ∂μ) ∧
      (∫ z, f t z ^ 2 ∂κ) ≤ K * (m * μ.real A) ∧
      (∫ z, d t z ^ 2 ∂κ) = energy (s + t))
    (hEnergy : IntervalIntegrable energy volume a b)
    (hEnergy₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] energy) :
    H * (((c * p) ^ 2 / K) * (m * μ.real A)) ≤ ∫ t in a..b, energy t := by
  apply separation_time_window_le hH ha hb hEnergy hEnergy₀
  filter_upwards [hfield] with t ht
  obtain ⟨hf, hd, hR, hresp, hproj, hsize, hEq⟩ := ht
  rw [← hEq]
  exact separationTest_sq hf hd (mul_nonneg hm measureReal_nonneg) (mul_pos hc hp) hK
    (response_test_lower hg hAB hR hc.le hm hgood hresp hproj) hsize

/-- The finite-grid summation after orthogonality of sign increments.
All lower bounds are on individual test responses rather than on the
distance of the coupled pair. -/
theorem finite_grid_test_sum {n : ℕ} {energy probability : ℕ → ℝ}
    {D H c K m p : ℝ} (hH : 0 < H) (hK : 0 < K)
    (horthogonal : D = (1 / 2) * ∑ i ∈ range n, energy i)
    (hresponse : ∀ i < n, H * ((c ^ 2 / K) * (m * probability i)) ≤ energy i)
    (hfrequency : p ≤ m * ∑ i ∈ range n, probability i) :
    (1 / 2) * H * (c ^ 2 / K) * p ≤ D := by
  have hfactor : 0 ≤ H * (c ^ 2 / K) := by positivity
  have h := sum_le_sum (fun i hi => hresponse i (mem_range.mp hi))
  simp_rw [← mul_assoc] at h
  rw [← mul_sum] at h
  rw [horthogonal]
  calc
    _ = (1 / 2) * ((H * (c ^ 2 / K)) * p) := by ring
    _ ≤ (1 / 2) * ((H * (c ^ 2 / K)) * (m * ∑ i ∈ range n, probability i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrequency hfactor) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [← mul_assoc] using h) (by norm_num)

/-- The selected interval and response window lie inside the archived
observation time slab under the quarter-grid normalization. -/
theorem proposal_observation_window {i n : ℕ} {m H t : ℝ}
    (hm : 0 < m) (hi : i < n) (hn : (n : ℝ) * m ≤ 1 / 4)
    (hH : 2 * H ≤ 1) (ht₀ : 0 ≤ t) (ht : t ≤ 2 * H) :
    1 + 4 * (i : ℝ) * m + m + t ∈ Icc (1 : ℝ) 3 := by
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hgap := mul_le_mul_of_nonneg_right hi' hm.le
  exact ⟨by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hm.le],
    by nlinarith only [hgap, hn, hm, hH, ht]⟩

/-- A cutoff of radius at most one, centered at a selected point in
`[-1,1]`, vanishes outside the spatial observation slab. -/
theorem centered_cutoff_support {χ : ℝ → ℝ} {r x y : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hx : |x| ≤ 1) (hy : 3 < |y|)
    (hχ : ∀ z, 2 < |z| → χ z = 0) : χ ((y - x) / r) = 0 := by
  apply hχ
  rw [abs_div, abs_of_pos hr]
  apply (lt_div_iff₀ hr).2
  have ht := abs_add_le (y - x) x
  rw [sub_add_cancel] at ht
  linarith

/-- A gated cutoff bounded by one has expected squared norm at most
the observation width times the gate probability. -/
theorem gated_test_size {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} (hB : MeasurableSet B) {f : Ω × ℝ → ℝ}
    (hf : ∀ p, |f p| ≤ 1) (hzero : ∀ p, p.1 ∉ B → f p = 0) :
    (∫ p, f p ^ 2 ∂μ.prod (volume.restrict (Icc (-3 : ℝ) 3))) ≤ 6 * μ.real B := by
  let ν := volume.restrict (Icc (-3 : ℝ) 3)
  let S := B ×ˢ (univ : Set ℝ)
  have hS : MeasurableSet S := hB.prod MeasurableSet.univ
  have hdom (p : Ω × ℝ) : f p ^ 2 ≤ S.indicator (fun _ => (1 : ℝ)) p := by
    by_cases hp : p.1 ∈ B
    · rw [indicator_of_mem (show p ∈ S from ⟨hp, trivial⟩), ← sq_abs (f p)]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg (f p)) (hf p) 2
    · rw [indicator_of_notMem (fun h : p ∈ S => hp h.1), hzero p hp, zero_pow (by decide : 2 ≠ 0)]
  have hI : Integrable (S.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
    (integrable_const _).indicator hS
  change (∫ p, f p ^ 2 ∂μ.prod ν) ≤ _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hI (ae_of_all _ hdom)).trans_eq ?_
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    show S = B ×ˢ (univ : Set ℝ) from rfl, Measure.prod_prod, ENNReal.toReal_mul]
  have hv : ν univ = ENNReal.ofReal 6 := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  rw [hv, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6), mul_comm, measureReal_def]

/-- Integrate the later survival-probability estimate on the selected
good event. This supplies the cutoff norm scale in the response test. -/
theorem survival_gate_probability_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ mΩ)
    {S A G : Set Ω} (hS : MeasurableSet[mΩ] S) (hG : MeasurableSet[g] G) (hGA : G ⊆ A)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂μ.restrict G, (μ[S.indicator (fun _ => (1 : ℝ)) | g]) ω ≤ c) :
    μ.real (S ∩ G) ≤ c * μ.real A := by
  have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) μ := (integrable_const _).indicator hS
  have hu := selection_integral_le_of_condExp hg hG hi h
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply hS] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (measureReal_mono hGA) hc)

end SBM.SelectionFiniteSeparationTest

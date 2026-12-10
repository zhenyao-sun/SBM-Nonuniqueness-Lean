import SBM.SelectionSeparationProtocol

open MeasureTheory Filter Set ProbabilityTheory

namespace SBM.SelectionSeparationProtocol

open SBM.SelectionFiniteSeparationTest SBM.SelectionSignLaw SBM.SelectionSignProjection

/-- An integrated response lower bound and a gate of small probability
give a slice energy lower bound directly. Both estimates may be
proved by splitting a selected event into finitely many start cells. -/
theorem slice_energy_lower_of_integrated_response {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {m p c C : ℝ}
    (hm : 0 ≤ m) (hp : 0 ≤ p) (hc : 0 < c) (hC : 0 < C)
    (hGate : P.real E ≤ C * (m * p))
    {test project : Ω × ℝ → ℝ}
    (htest : MemLp test 2 (P.prod (volume.restrict (Icc (-3 : ℝ) 3))))
    (hproj : MemLp project 2 (P.prod (volume.restrict (Icc (-3 : ℝ) 3))))
    (hBound : ∀ z, |test z| ≤ 1) (hZero : ∀ z, z.1 ∉ E → test z = 0)
    (hPair : c * (m * p) ≤
      ∫ z, test z * project z ∂P.prod (volume.restrict (Icc (-3 : ℝ) 3))) :
    (c ^ 2 / (6 * C)) * (m * p) ≤
      ∫ z, project z ^ 2 ∂P.prod (volume.restrict (Icc (-3 : ℝ) 3)) := by
  have hnorm := gated_test_size (μ := P) hE hBound hZero
  have hsize := hnorm.trans (mul_le_mul_of_nonneg_left hGate (by norm_num : (0 : ℝ) ≤ 6))
  exact separationTest_sq htest hproj (q := m * p) (c := c) (K := 6 * C) (mul_nonneg hm hp)
    hc (by positivity) hPair (hsize.trans_eq (by ring))

/-- The orthogonal sign energies yield finite separation from
integrated slice lower bounds on observation intervals. The clock can
index the full sign array, including slots that have selection mass zero. -/
theorem finite_separation_of_integrated_slice_bounds
    {Ω Base E : Type*} [MeasurableSpace Ω] [MeasurableSpace Base]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {μ : Measure Base} [IsFiniteMeasure μ] {n : ℕ}
    {Z : Ω → Base} {S T : Ω → Signs n} {V : Base × Signs n → E}
    (hlaw : HasLaw (fun ω => (Z ω, S ω, T ω)) (μ.prod ((fairSigns n).prod (fairSigns n))) P)
    (hV : ∀ s, StronglyMeasurable (fun b => V (b, s)))
    (h₂ : ∀ s, MemLp (fun b => V (b, s)) 2 μ)
    {H m c f : ℝ} (hH : 0 < H) (hc : 0 ≤ c)
    (clock : Fin n → ℝ)
    (hClock : ∀ i, 1 ≤ clock i + H ∧ clock i + 2 * H ≤ 3)
    (p : Fin n → ℝ)
    (hFrequency : f ≤ m * ∑ i, p i)
    {energy : Fin n → ℝ → ℝ}
    (hEi : ∀ i, IntervalIntegrable (energy i) volume 1 3)
    (hE₀ : ∀ i, 0 ≤ᵐ[volume.restrict (Ioc (1 : ℝ) 3)] energy i)
    (hE : ∀ i, (∫ t in (1 : ℝ)..3, energy i t) =
      ∫ z, ‖branchDifference n i.val (fun s => V (z.1, s)) z.2‖ ^ 2 ∂μ.prod (fairSigns n))
    (hSlice : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc H (2 * H)),
      c * (m * p i) ≤ energy i (clock i + t)) :
    (1 / 2) * H * c * f ≤ ∫ ω, ‖V (Z ω, S ω) - V (Z ω, T ω)‖ ^ 2 ∂P := by
  have hEach (i : Fin n) : H * (c * (m * p i)) ≤ ∫ t in (1 : ℝ)..3, energy i t :=
    separation_time_window_le (s := clock i) hH (hClock i).1 (hClock i).2
      (hEi i) (hE₀ i) (hSlice i)
  rw [distance_of_base_and_signs_law hlaw hV h₂]
  simp_rw [← hE]
  have hSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hEach i)
  simp_rw [← mul_assoc] at hSum
  rw [← Finset.mul_sum] at hSum
  have hFrequency' := mul_le_mul_of_nonneg_left hFrequency (mul_nonneg hH.le hc)
  have hBound : H * c * f ≤ ∑ i, ∫ t in (1 : ℝ)..3, energy i t :=
    hFrequency'.trans (by simpa only [mul_assoc] using hSum)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBound (by norm_num : 0 ≤ (1 / 2 : ℝ))

end SBM.SelectionSeparationProtocol

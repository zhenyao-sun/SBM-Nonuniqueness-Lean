import SBM.PhysicalProposalKernelEstimates
import SBM.PhysicalBridgeCanonicalNoise
import SBM.SelectionFinitePointStrength

open MeasureTheory Set Filter
open scoped BigOperators NNReal

namespace SBM

open SelectionFinitePointMild

private theorem finiteHeat_single_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (z : ι → ℝ) (q t x : ℝ) :
    finiteHeat (fun j => if j = i then q else 0) z t x = q * heatKernel t (x - z i) := by
  simp only [finiteHeat, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Retaining a single atom from a nonnegative finite initial measure
gives an actual point-source potential dominated by the full finite flow. -/
theorem SelectionFinitePointMild.IsFinitePointLimit.exists_dominated_pointSource
    {ι : Type*} [Fintype ι] {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {U : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U) (i : ι) :
    ∃ v, IsPointSourceLimit (m i) (z i) v ∧ ∀ r > 0, ∀ y, v (r, y) ≤ U (r, y) := by
  classical
  let n (j : ι) := if j = i then m i else 0
  have hn (j : ι) : 0 ≤ n j := by by_cases h : j = i <;> simp [n, h, hm]
  have hnm (j : ι) : n j ≤ m j := by
    by_cases h : j = i
    · simp [n, h]
    · simp [n, h, hm]
  obtain ⟨v, hv⟩ := exists_isFinitePointLimit (z := z) hn
  have hfree (r y : ℝ) : finiteHeat n z r y = m i * heatKernel r (y - z i) :=
    finiteHeat_single_atom i z (m i) r y
  have hregularized {ε : ℝ} {u : ℝ × ℝ → ℝ} (hu : IsRegularizedPointSource (m i) ε (z i) u) :
      IsRegularizedFinitePoints n z ε u := by
    refine ⟨hu.1, fun r hr y => ?_⟩
    rw [show finiteHeat n z ε = (fun x => m i * heatKernel ε (x - z i)) from funext (hfree ε), hfree]
    exact hu.2 r hr y
  refine ⟨v, ⟨hv.1, ?_, ?_⟩, fun _ hr y => hv.mono_mass hn hnm hU hr y⟩
  · intro r hr y
    obtain ⟨h₀, hB, _⟩ := hv.2.1 r hr y
    exact ⟨h₀, hB.trans_eq (hfree r y)⟩
  · intro r hr e he
    obtain ⟨η, hη, h⟩ := hv.2.2 r hr e he
    exact ⟨η, hη, fun hε hlt hu => h hε hlt (hregularized hu)⟩

/-- The proposal estimates at a selected atom. Each bound applies to
the kernel of the full finite measure, with constants uniform in all
strengths and centers. -/
structure FiniteAtomicProposalKernelUpper (ell C q c : ℝ) (U : ℝ × ℝ → ℝ) : Prop where
  offDiagonal : ∀ {a s : ℝ}, 0 < s → 0 ≤ a → a ≤ s / 2 → ∀ y x,
    0 ≤ finitePointSourceKilledHeatKernel U a s y x ∧
      finitePointSourceKilledHeatKernel U a s y x ≤
        C * s ^ (-(1 / 2 : ℝ)) * min 1 (((a + (q⁻¹) ^ 2 + (y - c) ^ 2) / s) ^ ell)
  centered : ∀ {s : ℝ}, 0 < s → ∀ x,
    0 ≤ finitePointSourceKilledHeatKernel U 0 s c x ∧
      finitePointSourceKilledHeatKernel U 0 s c x ≤
        C * s ^ (-(1 / 2 : ℝ)) * min 1 ((q ^ 2 * s) ^ (-ell)) *
          Real.exp (-((1 / 3) * (x - c) ^ 2 / s))
  gaussian : ∀ {s : ℝ}, 0 < s → ∀ x,
    q ^ (2 * ell) * finitePointSourceKilledHeatKernel U 0 s c x ≤
      (C * Real.sqrt (3 * Real.pi)) * s ^ (-ell) * heatKernel (3 / 2 * s) (x - c)

/-- One exact principal exponent and one constant give the proposal
bounds at every positive-strength atom of every finite absorption flow. -/
theorem exists_finiteAtomicProposalKernel_upper {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∃ C > (0 : ℝ), ∀ {ι : Type*} [Fintype ι], ∀ {m z : ι → ℝ}, (∀ i, 0 ≤ m i) →
        ∀ {U : ℝ × ℝ → ℝ}, IsFinitePointLimit m z U →
        ∀ i, 0 < m i → FiniteAtomicProposalKernelUpper ell C (m i) (z i) U := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hN, C, hC, h⟩ :=
    exists_physicalProposalKernel_upper_of_drivingLaw canonicalPhysicalBridgeDrivingLaw hd hd'
  refine ⟨B, hB, F, hF, hFB, ell, hell, hN, C, hC, ?_⟩
  intro ι _ m z hm U hU i hi
  obtain ⟨v, hv, hvU⟩ := hU.exists_dominated_pointSource hm i
  let M := (∑ j, m j) * (Real.sqrt (2 * Real.pi))⁻¹
  have hdom (r : ℝ) (hr : 0 < r) (x : ℝ) :
      v (r, x) ≤ U (0 + r, x) ∧ U (0 + r, x) ≤ M / Real.sqrt r := by
    rw [zero_add]
    refine ⟨hvU r hr x, ?_⟩
    calc
      _ ≤ finiteHeat m z r x := (hU.2.1 r hr x).2.1
      _ ≤ (∑ j, m j) * heatKernel r 0 := finiteHeat_le_zero hm hr x
      _ = _ := by rw [finiteHeat_kernel_zero_invSqrt hr, div_eq_mul_inv, mul_assoc]
  obtain ⟨hoff, hcent⟩ := h hi hv hU.1 hdom
  have hoff' : ∀ {a s : ℝ}, 0 < s → 0 ≤ a → a ≤ s / 2 → ∀ y x,
      0 ≤ finitePointSourceKilledHeatKernel U a s y x ∧
        finitePointSourceKilledHeatKernel U a s y x ≤
          C * s ^ (-(1 / 2 : ℝ)) * min 1 (((a + ((m i)⁻¹) ^ 2 + (y - z i) ^ 2) / s) ^ ell) :=
    fun hs ha ha' y x => by simpa only [zero_add] using hoff hs ha ha' y x
  refine ⟨hoff', fun hs x => by simpa only [zero_add] using hcent hs x, ?_⟩
  intro s hs x
  apply normalized_physicalProposalKernel_le_gaussian hi hs hC.le
  simpa only [zero_add] using (hcent hs x).2

/-- The same estimates bound the actual terminal `L¹` strength
derivative. The differentiated atom can have strength zero. The
pole of the off-diagonal bound is the selected positive-strength atom. -/
theorem FiniteAtomicProposalKernelUpper.strength_derivative_offDiagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (i j : ι) {ell C s : ℝ} (hs : 0 < s)
    {U : ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ Q ≥ 0, IsFinitePointLimit (Function.update m j Q) z (U Q))
    {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hP : ∀ Q ≥ 0, ((P Q : ℝ → ℝ) =ᵐ[volume] fun x => U Q (s, x)))
    (hK : FiniteAtomicProposalKernelUpper ell C (m i) (z i) (U (m j))) :
    ∃ D : ℝ →₁[(volume : Measure ℝ)] ℝ, HasDerivWithinAt P D (Ici 0) (m j) ∧
      ((D : ℝ → ℝ) =ᵐ[volume] fun x => finitePointSourceKilledHeatKernel (U (m j)) 0 s (z j) x) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ D x ∧
        D x ≤ C * s ^ (-(1 / 2 : ℝ)) *
          min 1 (((((m i)⁻¹) ^ 2 + (z j - z i) ^ 2) / s) ^ ell) := by
  obtain ⟨D, hD, hEq⟩ := SelectionFinitePointStrength.finitePointLimit_hasDerivWithinAt_strength
    hm j (hm j) hs hU hP
  refine ⟨D, hD, hEq, hEq.mono fun x hx => ?_⟩
  rw [hx]
  simpa only [zero_add] using
    hK.offDiagonal hs (le_refl 0) (show 0 ≤ s / 2 by positivity) (z j) x

/-- At the selected atom the actual strength derivative inherits both the
centered cutoff and the normalized Gaussian envelope. -/
theorem FiniteAtomicProposalKernelUpper.strength_derivative_centered
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (i : ι) {ell C s : ℝ} (hs : 0 < s)
    {U : ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ Q ≥ 0, IsFinitePointLimit (Function.update m i Q) z (U Q))
    {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hP : ∀ Q ≥ 0, ((P Q : ℝ → ℝ) =ᵐ[volume] fun x => U Q (s, x)))
    (hK : FiniteAtomicProposalKernelUpper ell C (m i) (z i) (U (m i))) :
    ∃ D : ℝ →₁[(volume : Measure ℝ)] ℝ, HasDerivWithinAt P D (Ici 0) (m i) ∧
      ((D : ℝ → ℝ) =ᵐ[volume] fun x => finitePointSourceKilledHeatKernel (U (m i)) 0 s (z i) x) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ D x ∧
        D x ≤ C * s ^ (-(1 / 2 : ℝ)) * min 1 (((m i) ^ 2 * s) ^ (-ell)) *
          Real.exp (-((1 / 3) * (x - z i) ^ 2 / s)) ∧
        (m i) ^ (2 * ell) * D x ≤
          (C * Real.sqrt (3 * Real.pi)) * s ^ (-ell) * heatKernel (3 / 2 * s) (x - z i) := by
  obtain ⟨D, hD, hEq⟩ := SelectionFinitePointStrength.finitePointLimit_hasDerivWithinAt_strength
    hm i (hm i) hs hU hP
  refine ⟨D, hD, hEq, hEq.mono fun x hx => ?_⟩
  rw [hx]
  exact ⟨(hK.centered hs x).1, (hK.centered hs x).2, hK.gaussian hs x⟩

end SBM

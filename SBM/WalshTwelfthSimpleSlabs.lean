import SBM.WalshTwelfthPartitionEnergy
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : StochasticBasis Ω P} {W : WhiteNoise F}

private noncomputable def finitePredictableCombination {ι : Type*} (K : Finset ι)
    (a : ι → ℝ) (f : ι → PredictableL2 F) : PredictableL2 F where
  val z := ∑ i ∈ K, a i * (f i).val z
  predictable := Finset.measurable_sum _ fun i _ ↦ (f i).predictable.const_mul (a i)
  squareIntegrable := memLp_finset_sum _ fun i _ ↦ (f i).squareIntegrable.const_mul (a i)

omit [IsProbabilityMeasure P] in
private theorem walshIntegral_finitePredictableCombination {ι : Type*}
    (I : WalshIntegral W) (K : Finset ι) (a : ι → ℝ) (f : ι → PredictableL2 F)
    (Y : ι → Ω → ℝ) (hY : ∀ i ∈ K, (I.integral (f i) : Ω → ℝ) =ᵐ[P] Y i) :
    (I.integral (finitePredictableCombination K a f) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ∑ i ∈ K, a i * Y i ω := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    let Z := finitePredictableCombination ∅ a f
    have he : I.integral Z = 0 := by
      simpa using I.linear 0 0 Z Z Z (ae_of_all _ fun p ↦ by simp [Z, finitePredictableCombination])
    change (I.integral Z : Ω → ℝ) =ᵐ[P] _
    rw [he]
    simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℝ 2 P)
  | insert i K hi ih =>
    let Z := finitePredictableCombination K a f
    have he : I.integral (finitePredictableCombination (insert i K) a f) =
        a i • I.integral (f i) + I.integral Z := by
      simpa only [one_smul] using I.linear (a i) 1 (f i) Z
        (finitePredictableCombination (insert i K) a f)
        (ae_of_all _ fun z ↦ by simp [finitePredictableCombination, Z, hi])
    rw [he]
    filter_upwards [Lp.coeFn_add (a i • I.integral (f i)) (I.integral Z),
      Lp.coeFn_smul (a i) (I.integral (f i)), hY i (Finset.mem_insert_self _ _),
      ih (fun j hj ↦ hY j (Finset.mem_insert_of_mem hj))] with ω h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄, Finset.sum_insert hi]

private noncomputable def predictableSimpleCell {s : ℝ} (R : Rectangle) (hs : s ≤ R.start)
    (c : SimpleFunc Ω ℝ)
    (hc : Measurable[F.filtration s] c) : PredictableL2 F :=
  finitePredictableCombination c.range id fun a ↦ PredictableL2.elementary R (c ⁻¹' {a})
    ((F.filtration.mono hs) _ (hc (measurableSet_singleton a)))

private theorem predictableSimpleCell_val {s : ℝ} (R : Rectangle) (hs : s ≤ R.start)
    (c : SimpleFunc Ω ℝ)
    (hc : Measurable[F.filtration s] c) (z : Ω × SpaceTime) :
    (predictableSimpleCell R hs c hc).val z = R.region.indicator (fun _ ↦ c z.1) z.2 := by
  classical
  change (∑ a ∈ c.range, a * ((c ⁻¹' {a}) ×ˢ R.region).indicator (fun _ ↦ (1 : ℝ)) z) = _
  by_cases hz : z.2 ∈ R.region
  · rw [indicator_of_mem hz, Finset.sum_eq_single_of_mem (c z.1) (c.mem_range_self z.1)]
    · simp [Set.indicator, hz]
    · intro a _ ha
      have hne : c z.1 ≠ a := Ne.symm ha
      simp [Set.indicator, hne]
  · rw [indicator_of_notMem hz]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [Set.indicator, hz]

private theorem walshIntegral_predictableSimpleCell {s : ℝ} (I : WalshIntegral W)
    (R : Rectangle) (hs : s ≤ R.start) (c : SimpleFunc Ω ℝ)
    (hc : Measurable[F.filtration s] c) :
    (I.integral (predictableSimpleCell R hs c hc) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ c ω * W.value R ω := by
  classical
  refine (walshIntegral_finitePredictableCombination I c.range id
    (fun a ↦ PredictableL2.elementary R (c ⁻¹' {a}) ((F.filtration.mono hs) _ (hc (measurableSet_singleton a))))
    (fun a ↦ (c ⁻¹' {a}).indicator (W.value R))
    (fun a _ ↦ I.integral_elementary R (c ⁻¹' {a}) ((F.filtration.mono hs) _ (hc (measurableSet_singleton a))))).trans ?_
  refine ae_of_all P fun ω ↦ ?_
  change (∑ a ∈ c.range, a * (c ⁻¹' {a}).indicator (W.value R) ω) = _
  rw [Finset.sum_eq_single_of_mem (c ω) (c.mem_range_self ω)]
  · simp [Set.indicator]
  · intro a _ ha
    have hne : c ω ≠ a := Ne.symm ha
    simp [Set.indicator, hne]

/-- Finite chronological rectangles with simple coefficients measurable at
the start of each slab. The time-order condition is supplied separately
when estimating the resulting Walsh integral. -/
noncomputable def PredictableL2.fromTwelfthSimpleSlabs {n : ℕ} (time : ℕ → ℝ)
    (R : ℕ → Fin n → Rectangle) (hStart : ∀ j i, time j ≤ (R j i).start)
    (c : ℕ → Fin n → SimpleFunc Ω ℝ)
    (hc : ∀ j i, Measurable[F.filtration (time j)] (c j i)) (k : ℕ) :
    PredictableL2 F :=
  finitePredictableCombination (Finset.range k ×ˢ Finset.univ) (fun _ ↦ 1) fun i ↦
    predictableSimpleCell (R i.1 i.2) (hStart i.1 i.2) (c i.1 i.2) (hc i.1 i.2)

theorem PredictableL2.val_fromTwelfthSimpleSlabs {n : ℕ} (time : ℕ → ℝ)
    (R : ℕ → Fin n → Rectangle) (hStart : ∀ j i, time j ≤ (R j i).start)
    (c : ℕ → Fin n → SimpleFunc Ω ℝ)
    (hc : ∀ j i, Measurable[F.filtration (time j)] (c j i)) (k : ℕ) :
    (PredictableL2.fromTwelfthSimpleSlabs time R hStart c hc k).val =
      walshFiniteCellFunction (Finset.range k ×ˢ Finset.univ)
        (fun i ↦ R i.1 i.2) (fun i ω ↦ c i.1 i.2 ω) := by
  funext z
  simp [PredictableL2.fromTwelfthSimpleSlabs, finitePredictableCombination,
    walshFiniteCellFunction, predictableSimpleCell_val]

theorem WalshIntegral.integral_fromTwelfthSimpleSlabs (I : WalshIntegral W)
    {n : ℕ} (time : ℕ → ℝ) (R : ℕ → Fin n → Rectangle)
    (hStart : ∀ j i, time j ≤ (R j i).start)
    (c : ℕ → Fin n → SimpleFunc Ω ℝ)
    (hc : ∀ j i, Measurable[F.filtration (time j)] (c j i)) (k : ℕ) :
    (I.integral (PredictableL2.fromTwelfthSimpleSlabs time R hStart c hc k) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.range k, ∑ i, c j i ω * W.value (R j i) ω := by
  have h := walshIntegral_finitePredictableCombination I (Finset.range k ×ˢ Finset.univ)
    (fun _ ↦ 1) (fun i ↦ predictableSimpleCell (R i.1 i.2) (hStart i.1 i.2) (c i.1 i.2) (hc i.1 i.2))
    (fun i ω ↦ c i.1 i.2 ω * W.value (R i.1 i.2) ω)
    (fun i _ ↦ walshIntegral_predictableSimpleCell I (R i.1 i.2) (hStart i.1 i.2) (c i.1 i.2) (hc i.1 i.2))
  simpa only [PredictableL2.fromTwelfthSimpleSlabs, one_mul, Finset.sum_product] using h

/-- The twelfth-moment bound on an actual Walsh integral of simple
chronological disjoint cells. The right-hand side is its exact mixed energy. -/
theorem WalshIntegral.eLpNorm_twelve_sq_fromTwelfthSimpleSlabs_le (I : WalshIntegral W)
    {n : ℕ} (time : ℕ → ℝ) (htime : Monotone time) (ht₀ : 0 ≤ time 0)
    (R : ℕ → Fin n → Rectangle) (hStart : ∀ j i, time j ≤ (R j i).start)
    (hStop : ∀ j i, (R j i).stop ≤ time (j + 1))
    (hd : ∀ j i l, i ≠ l → Disjoint (R j i).region (R j l).region)
    (c : ℕ → Fin n → SimpleFunc Ω ℝ)
    (hc : ∀ j i, Measurable[F.filtration (time j)] (c j i)) (k : ℕ) :
    let g := PredictableL2.fromTwelfthSimpleSlabs time R hStart c hc k
    eLpNorm (I.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val := by
  let C (j : ℕ) (ω : Ω) (i : Fin n) := c j i ω
  have hC (j : ℕ) : Measurable[F.filtration (time j)] (C j) := by
    letI : MeasurableSpace Ω := F.filtration (time j)
    exact measurable_pi_lambda _ fun i ↦ hc j i
  have hCi (j : ℕ) (i : Fin n) : MemLp (fun ω ↦ C j ω i) 12 P := by
    obtain ⟨b, hb⟩ := (c j i).exists_forall_norm_le
    have hm : AEStronglyMeasurable (fun ω ↦ C j ω i) P := (c j i).measurable.aestronglyMeasurable
    exact MemLp.of_bound hm b (ae_of_all _ hb)
  have hsep (j l : ℕ) (i m : Fin n) (hjl : j < l) : Disjoint (R j i).region (R l m).region := by
    rw [Set.disjoint_left]
    intro z hzj hzl
    have h := (hStop j i).trans ((htime (Nat.succ_le_of_lt hjl)).trans (hStart l m))
    exact (not_lt_of_ge (hzj.1.2.trans h)) hzl.1.1
  have hall (i j : ℕ × Fin n) (hij : i ≠ j) :
      Disjoint (R i.1 i.2).region (R j.1 j.2).region := by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact hsep i.1 j.1 i.2 j.2 h
    · have hs : i.2 ≠ j.2 := fun e ↦ hij (Prod.ext h e)
      exact h ▸ hd i.1 i.2 j.2 hs
    · exact (hsep j.1 i.1 j.2 i.2 h).symm
  obtain ⟨_, hS, hbound⟩ := W.sixthRoot_twelfth_rectangleSlabs_le time htime ht₀ R C hStart hStop hC hCi k
  dsimp only
  rw [eLpNorm_congr_ae (I.integral_fromTwelfthSimpleSlabs time R hStart c hc k),
    eLpNorm_twelve_sq_eq_ofReal_sixthRoot hS,
    PredictableL2.val_fromTwelfthSimpleSlabs,
    walshMixedEnergy12_finiteCells _ _ (fun i _ j _ h ↦ hall i j h), Finset.sum_product]
  refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
    Real.rpow_nonneg (integral_nonneg fun ω ↦ pow_nonneg
      (finiteSlabVariance_nonneg (R j) (C j ω)) 6) _)]
  norm_num only [ENNReal.ofReal_ofNat]
  refine mul_le_mul_left' (Finset.sum_le_sum fun j _ ↦ ?_) 11
  rw [← eLpNorm_six_eq_ofReal_sixthRoot (memLp_finiteSlabVariance_six (R j) (C j) (hCi j))]
  exact eLpNorm_six_finiteSlabVariance_le (R j) (fun i ω ↦ C j ω i) (hCi j) (hd j)

/-- Data for one finite approximation. Each row is disjoint in space-time
and each coefficient is a measurable simple function of the slab past. -/
structure TwelfthChronologicalApproximation (F : StochasticBasis Ω P) where
  cells : ℕ
  slabs : ℕ
  time : ℕ → ℝ
  time_mono : Monotone time
  initial_nonneg : 0 ≤ time 0
  rectangle : ℕ → Fin cells → Rectangle
  starts_after : ∀ j i, time j ≤ (rectangle j i).start
  stops_before : ∀ j i, (rectangle j i).stop ≤ time (j + 1)
  row_disjoint : ∀ j i l, i ≠ l → Disjoint (rectangle j i).region (rectangle j l).region
  coefficient : ℕ → Fin cells → SimpleFunc Ω ℝ
  coefficient_past : ∀ j i, Measurable[F.filtration (time j)] (coefficient j i)

noncomputable def TwelfthChronologicalApproximation.toPredictableL2
    (A : TwelfthChronologicalApproximation F) : PredictableL2 F :=
  PredictableL2.fromTwelfthSimpleSlabs A.time A.rectangle A.starts_after A.coefficient A.coefficient_past A.slabs

/-- Mixed-norm convergence of explicit chronological simple slabs suffices
for the full twelfth-moment inequality on the limiting Walsh integral.
Neither convergence in $L^{12}$ of the integrals nor an assumed uniform
bound on their twelfth moments is required. -/
theorem WalshIntegral.memLp_twelve_of_chronological_approximation (I : WalshIntegral W)
    (g : PredictableL2 F) (A : ℕ → TwelfthChronologicalApproximation F)
    (hfin : walshMixedEnergy12 P g.val ≠ ∞)
    (hconv : Tendsto (fun n ↦ walshMixedEnergy12 P ((A n).toPredictableL2.val - g.val))
      atTop (𝓝 0)) :
    MemLp (I.integral g : Ω → ℝ) 12 P ∧
      eLpNorm (I.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val := by
  apply I.memLp_twelve_of_mixed_approximation g (fun n ↦ (A n).toPredictableL2) hfin hconv
  intro n
  exact I.eLpNorm_twelve_sq_fromTwelfthSimpleSlabs_le (A n).time (A n).time_mono
    (A n).initial_nonneg (A n).rectangle (A n).starts_after (A n).stops_before
    (A n).row_disjoint (A n).coefficient (A n).coefficient_past (A n).slabs

end SBM

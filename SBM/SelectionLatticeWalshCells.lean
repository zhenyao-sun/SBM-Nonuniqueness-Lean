import SBM.SelectionLatticeHeatSemigroup
import SBM.SelectionLatticeHeatConvergence
import SBM.WhiteNoiseCoordinateContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

namespace SBM.SelectionLatticeWalshCells

open Filter MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal Topology

open SBM.SelectionLatticeHeatEnergy SBM.SelectionLatticeHeatSemigroup
open SBM.SelectionLatticeHeatConvergence

/-- The spatial cell containing a point in the mesh of width (h). -/
noncomputable def cellIndex (h y : ℝ) : ℤ := ⌊y / h + 1 / 2⌋

/-- The half-open cell centered at the lattice point (hj). -/
def cell (h : ℝ) (j : ℤ) : Set ℝ :=
  Ico (((j : ℝ) - 1 / 2) * h) (((j : ℝ) + 1 / 2) * h)

theorem mem_cell_iff_index {h : ℝ} (hh : 0 < h) (j : ℤ) (y : ℝ) :
    y ∈ cell h j ↔ cellIndex h y = j := by
  rw [cellIndex, Int.floor_eq_iff]
  change (((j : ℝ) - 1 / 2) * h ≤ y ∧ y < ((j : ℝ) + 1 / 2) * h) ↔ _
  rw [← le_div_iff₀ hh, ← div_lt_iff₀ hh]
  constructor <;> intro h' <;> constructor <;> linarith only [h'.1, h'.2]

theorem volume_cell {h : ℝ} (j : ℤ) : volume (cell h j) = ENNReal.ofReal h := by
  rw [cell, Real.volume_Ico]
  congr 1
  ring

theorem cell_disjoint {h : ℝ} (hh : 0 < h) {i j : ℤ} (hij : i ≠ j) :
    Disjoint (cell h i) (cell h j) := by
  rw [Set.disjoint_left]
  intro y hi hj
  exact hij (((mem_cell_iff_index hh i y).mp hi).symm.trans ((mem_cell_iff_index hh j y).mp hj))

private theorem cellIndex_sub_center {h : ℝ} (hh : 0 < h) (i : ℤ) (y : ℝ) :
    cellIndex h (y - h * i) = cellIndex h y - i := by
  rw [cellIndex, cellIndex, ← Int.floor_sub_intCast]
  congr 1
  rw [sub_div]
  have hi : h * (i : ℝ) / h = i := by field_simp [hh.ne']
  rw [hi]
  ring

/-- The continuum cell extension at a lattice point is the transition mass of the
corresponding displacement divided by the cell width. -/
theorem latticeConvolutionKernel_on_cell {h t s y : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hst : s < t) (i j : ℤ) (hy : y ∈ cell h j) :
    latticeConvolutionKernel h t (h * i) (s, y) = poissonRow h (t - s) (j - i) / h := by
  rw [latticeConvolutionKernel, if_pos ⟨hs, hst⟩, realCellRow_eq_poissonRow_div (sub_nonneg.mpr hst.le)]
  change poissonRow h (t - s) (cellIndex h (y - h * i)) / h = _
  rw [cellIndex_sub_center hh, (mem_cell_iff_index hh j y).mp hy]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

private def cellRectangle (h : ℝ) (j : ℤ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Rectangle where
  start := s
  stop := t
  nonneg_start := hs
  start_le_stop := hst
  spatial := cell h j
  measurable_spatial := measurableSet_Ico
  finite_spatial := by rw [volume_cell]; exact ENNReal.ofReal_lt_top

/-- Positive-time sample and space-time points in a fixed spatial cell. -/
def cellSlice (Ω : Type) (h : ℝ) (j : ℤ) : Set (Ω × SpaceTime) :=
  univ ×ˢ (Ioi 0 ×ˢ cell h j)

omit [MeasurableSpace Ω] in
private theorem cellSlice_eq_iUnion (h : ℝ) (j : ℤ) :
    cellSlice Ω h j =
      ⋃ n : ℕ, univ ×ˢ (cellRectangle h j 0 n le_rfl (Nat.cast_nonneg n)).region := by
  ext z
  simp only [cellSlice, mem_prod, mem_univ, true_and, mem_iUnion, Rectangle.region,
    cellRectangle, mem_Ioi, mem_Ioc]
  constructor
  · rintro ⟨hz, hc⟩
    obtain ⟨n, hn⟩ := exists_nat_ge z.2.1
    exact ⟨n, ⟨hz, hn⟩, hc⟩
  · rintro ⟨n, ⟨hz, _⟩, hc⟩
    exact ⟨hz, hc⟩

theorem predictable_cellSlice (F : StochasticBasis Ω P) (h : ℝ) (j : ℤ) :
    MeasurableSet[F.predictable] (cellSlice Ω h j) := by
  rw [cellSlice_eq_iUnion]
  exact @MeasurableSet.iUnion _ _ F.predictable _ _ fun n =>
    MeasurableSpace.measurableSet_generateFrom
      (Or.inl ⟨cellRectangle h j 0 n le_rfl (Nat.cast_nonneg n), univ, MeasurableSet.univ, rfl⟩)

/-- Restriction of any predictable square-integrable integrand to one spatial cell. -/
noncomputable def restrictCell (g : PredictableL2 F) (h : ℝ) (j : ℤ) : PredictableL2 F :=
  g.restrict (cellSlice Ω h j) (predictable_cellSlice F h j)

private theorem ae_positive_time [IsProbabilityMeasure P] :
    ∀ᵐ z : Ω × SpaceTime ∂noiseProductMeasure P, 0 < z.2.1 := by
  have hp : ∀ᵐ z : SpaceTime ∂intensity, 0 < z.1 :=
    (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun _ hz => hz.1
  exact Measure.quasiMeasurePreserving_snd.ae hp

private theorem restrictCell_of_mem (g : PredictableL2 F) {h : ℝ} {j : ℤ}
    {z : Ω × SpaceTime} (hs : 0 < z.2.1) (hy : z.2.2 ∈ cell h j) :
    (restrictCell g h j).val z = g.val z :=
  indicator_of_mem (show z ∈ cellSlice Ω h j from ⟨mem_univ _, hs, hy⟩) _

private theorem restrictCell_of_notMem (g : PredictableL2 F) {h : ℝ} {j : ℤ}
    {z : Ω × SpaceTime} (hn : z ∉ cellSlice Ω h j) :
    (restrictCell g h j).val z = 0 :=
  indicator_of_notMem hn _

/-- The normalized spatial indicator has squared Lebesgue mass one. -/
theorem integral_sq_normalizedCell {h : ℝ} (hh : 0 < h) (j : ℤ) :
    (∫ y, ((cell h j).indicator (fun _ => (Real.sqrt h)⁻¹) y) ^ 2) = 1 := by
  have hm : MeasurableSet (cell h j) := measurableSet_Ico
  have he (y : ℝ) : ((cell h j).indicator (fun _ => (Real.sqrt h)⁻¹) y) ^ 2 =
      (cell h j).indicator (fun _ => ((Real.sqrt h)⁻¹) ^ 2) y := by
    by_cases hy : y ∈ cell h j <;> simp [hy]
  simp_rw [he]
  rw [integral_indicator hm, setIntegral_const, measureReal_def, volume_cell,
    ENNReal.toReal_ofReal hh.le, smul_eq_mul, inv_pow, Real.sq_sqrt hh.le, mul_inv_cancel₀ hh.ne']

private noncomputable def sumIntegrand {ι : Type*} (S : Finset ι) (G : ι → PredictableL2 F) :
    PredictableL2 F where
  val z := ∑ j ∈ S, (G j).val z
  predictable := Finset.measurable_sum S (fun j _ => (G j).predictable)
  squareIntegrable := memLp_finset_sum S (fun j _ => (G j).squareIntegrable)

private theorem walsh_sumIntegrand {ι : Type*} {W : WhiteNoise F} (I : WalshIntegral W)
    (S : Finset ι) (G : ι → PredictableL2 F) :
    I.integral (sumIntegrand S G) = ∑ j ∈ S, I.integral (G j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hi := I.linear 0 0 (sumIntegrand ∅ G) (sumIntegrand ∅ G) (sumIntegrand ∅ G)
      (Filter.Eventually.of_forall fun z => by simp [sumIntegrand])
    simpa only [zero_smul, add_zero] using hi
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj, ← ih]
    have hi := I.linear 1 1 (G j) (sumIntegrand S G) (sumIntegrand (insert j S) G)
      (Filter.Eventually.of_forall fun z => by simp [sumIntegrand, Finset.sum_insert hj])
    simpa only [one_smul] using hi

private noncomputable def cellTail (g : PredictableL2 F) (h : ℝ) (S : Finset ℤ) :
    PredictableL2 F where
  val z := (sumIntegrand S (restrictCell g h)).val z - g.val z
  predictable := (sumIntegrand S (restrictCell g h)).predictable.sub g.predictable
  squareIntegrable := (sumIntegrand S (restrictCell g h)).squareIntegrable.sub g.squareIntegrable

private theorem cellTail_eval {h : ℝ} (hh : 0 < h) (g : PredictableL2 F) (S : Finset ℤ)
    (z : Ω × SpaceTime) (hs : 0 < z.2.1) :
    (cellTail g h S).val z = if cellIndex h z.2.2 ∈ S then 0 else -g.val z := by
  let k := cellIndex h z.2.2
  have hk : z.2.2 ∈ cell h k := (mem_cell_iff_index hh k z.2.2).mpr rfl
  have hzero (j : ℤ) (hj : j ≠ k) : (restrictCell g h j).val z = 0 :=
    restrictCell_of_notMem g fun hm => hj ((mem_cell_iff_index hh j z.2.2).mp hm.2.2).symm
  change (∑ j ∈ S, (restrictCell g h j).val z) - g.val z = if k ∈ S then 0 else -g.val z
  by_cases hmem : k ∈ S
  · rw [if_pos hmem, Finset.sum_eq_single k (fun j _ hj => hzero j hj)
      (fun hn => False.elim (hn hmem)), restrictCell_of_mem g hs hk, sub_self]
  · rw [if_neg hmem, Finset.sum_eq_zero (fun j hj => hzero j (by
      rintro rfl
      exact hmem hj)), zero_sub]

/-- Walsh integrals supported on distinct cells have zero cross second moment,
including when their predictable weights are random. -/
theorem integral_mul_walsh_restrictCell [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h : ℝ} (hh : 0 < h) {i j : ℤ} (hij : i ≠ j) (g k : PredictableL2 F) :
    (∫ ω, W.walshIntegral.integral (restrictCell g h i) ω *
      W.walshIntegral.integral (restrictCell k h j) ω ∂P) = 0 := by
  rw [W.integral_mul_walshIntegral]
  have he (z : Ω × SpaceTime) :
      (restrictCell g h i).val z * (restrictCell k h j).val z = 0 := by
    by_cases hz : z ∈ cellSlice Ω h i
    · have hj : z ∉ cellSlice Ω h j := fun hm =>
        Set.disjoint_left.mp (cell_disjoint hh hij) hz.2.2 hm.2.2
      rw [restrictCell_of_notMem k hj, mul_zero]
    · rw [restrictCell_of_notMem g hz, zero_mul]
  simp only [he, integral_zero]

private theorem norm_sq_walsh (W : WhiteNoise F) [IsProbabilityMeasure P] (g : PredictableL2 F) :
    ‖W.walshIntegral.integral g‖ ^ 2 = ∫ z, g.val z ^ 2 ∂noiseProductMeasure P := by
  rw [← W.integral_sq_walshIntegral, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two, RCLike.inner_apply]

/-- The cell restrictions of a predictable (L^2) integrand sum unconditionally
in (L^2(P)) to its Walsh integral. -/
theorem hasSum_walsh_restrictCell [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h : ℝ} (hh : 0 < h) (g : PredictableL2 F) :
    HasSum (fun j => W.walshIntegral.integral (restrictCell g h j))
      (W.walshIntegral.integral g) := by
  have hl : Tendsto (fun S : Finset ℤ => ∫ z, (cellTail g h S).val z ^ 2 ∂noiseProductMeasure P)
      atTop (𝓝 0) := by
    have H := tendsto_integral_filter_of_dominated_convergence
      (F := fun S : Finset ℤ => fun z => (cellTail g h S).val z ^ 2)
      (f := fun _ => 0) (fun z => g.val z ^ 2)
      (Filter.Eventually.of_forall fun S => (cellTail g h S).squareIntegrable.integrable_sq.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun S => ae_positive_time.mono fun z hz => by
        change ‖(cellTail g h S).val z ^ 2‖ ≤ g.val z ^ 2
        rw [cellTail_eval hh g S z hz]
        split_ifs <;> simp [sq_nonneg])
      g.squareIntegrable.integrable_sq
      (ae_positive_time.mono fun z hz => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop ({cellIndex h z.2.2} : Finset ℤ)] with S hS
        have ha : cellIndex h z.2.2 ∈ S := hS (Finset.mem_singleton_self _)
        change 0 = (cellTail g h S).val z ^ 2
        rw [cellTail_eval hh g S z hz, if_pos ha]
        norm_num)
    simpa only [integral_zero] using H
  have he (S : Finset ℤ) :
      W.walshIntegral.integral (cellTail g h S) =
        (∑ j ∈ S, W.walshIntegral.integral (restrictCell g h j)) - W.walshIntegral.integral g := by
    have H := W.walshIntegral.linear 1 (-1) (sumIntegrand S (restrictCell g h)) g
      (cellTail g h S) (Filter.Eventually.of_forall fun z => by simp [cellTail, sub_eq_add_neg])
    simpa only [one_smul, neg_smul, sub_eq_add_neg, walsh_sumIntegrand] using H
  simp only [HasSum, SummationFilter.unconditional_filter]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hl
  simp only [Function.comp_def, Real.sqrt_zero] at hn
  convert hn using 1
  ext S
  rw [← norm_sq_walsh W (cellTail g h S), Real.sqrt_sq (norm_nonneg _), he]

/-- Spatial white-noise weight for one unit-variance Brownian coordinate. -/
noncomputable def normalizedCellWeight (h : ℝ) (j : ℤ) : ℝ → ℝ :=
  (cell h j).indicator (fun _ => (Real.sqrt h)⁻¹)

/-- The integrand in the cell's normalized noise channel. The coefficient of the
channel is the lattice mass divided by (\sqrt h). -/
noncomputable def poissonCellIntegrand (h t : ℝ) (i j : ℤ) (a : Ω → ℝ → ℤ → ℝ)
    (z : Ω × SpaceTime) : ℝ :=
  if 0 < z.2.1 ∧ z.2.1 < t then
    (poissonRow h (t - z.2.1) (j - i) / Real.sqrt h) * a z.1 z.2.1 j *
      normalizedCellWeight h j z.2.2
  else 0

/-- The Poisson kernel stochastic convolution is the (L^2(P)) sum of its
normalized cell-channel integrals against the original white noise. -/
theorem poissonWalsh_cell_sum [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ) (a : Ω → ℝ → ℤ → ℝ) (g : PredictableL2 F)
    (hg : ∀ z, g.val z = latticeConvolutionKernel h t (h * i) z.2 *
      a z.1 z.2.1 (cellIndex h z.2.2)) :
    ∃ G : ℤ → PredictableL2 F,
      (∀ j, (G j).val = poissonCellIntegrand h t i j a) ∧
      HasSum (fun j => W.walshIntegral.integral (G j)) (W.walshIntegral.integral g) := by
  refine ⟨restrictCell g h, ?_, hasSum_walsh_restrictCell W hh g⟩
  intro j
  funext z
  by_cases hs : 0 < z.2.1 ∧ z.2.1 < t
  · rw [poissonCellIntegrand, if_pos hs]
    by_cases hy : z.2.2 ∈ cell h j
    · rw [restrictCell_of_mem g hs.1 hy, hg,
        latticeConvolutionKernel_on_cell hh hs.1 hs.2 i j hy,
        (mem_cell_iff_index hh j z.2.2).mp hy, normalizedCellWeight, indicator_of_mem hy]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc
        _ = (poissonRow h (t - z.2.1) (j - i) * a z.1 z.2.1 j) * h⁻¹ := by ring
        _ = _ := by
          have hinv : ((Real.sqrt h)⁻¹) ^ 2 = h⁻¹ := by rw [inv_pow, Real.sq_sqrt hh.le]
          rw [← hinv]
          ring
    · rw [restrictCell_of_notMem g (fun hm : z ∈ cellSlice Ω h j => hy hm.2.2),
        normalizedCellWeight, indicator_of_notMem hy, mul_zero]
  · rw [poissonCellIntegrand, if_neg hs]
    by_cases hz : z ∈ cellSlice Ω h j
    · rw [restrictCell_of_mem g hz.2.1 hz.2.2, hg, latticeConvolutionKernel, if_neg hs, zero_mul]
    · exact restrictCell_of_notMem g hz

/-- A normalized white-noise increment in a lattice cell. -/
noncomputable def cellIncrement (W : WhiteNoise F) (h : ℝ) (j : ℤ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : Ω → ℝ :=
  fun ω => (Real.sqrt h)⁻¹ * W.value (cellRectangle h j s t hs hst) ω

theorem measurable_cellIncrement (W : WhiteNoise F) (h : ℝ) (j : ℤ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Measurable[F.filtration t] (cellIncrement W h j s t hs hst) :=
  (W.adapted (cellRectangle h j s t hs hst)).const_mul _

/-- The normalized rectangle indicator is a predictable Walsh integrand for the
cell increment on the given time interval. -/
noncomputable def cellIncrementIntegrand [IsProbabilityMeasure P] (F : StochasticBasis Ω P)
    (h : ℝ) (j : ℤ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : PredictableL2 F := by
  let r := cellRectangle h j s t hs hst
  let g : PredictableL2 F := PredictableL2.elementary r univ MeasurableSet.univ
  exact ⟨fun z => (Real.sqrt h)⁻¹ * g.val z, g.predictable.const_mul _,
    g.squareIntegrable.const_mul _⟩

theorem cellIncrementIntegrand_val [IsProbabilityMeasure P] (F : StochasticBasis Ω P)
    (h : ℝ) (j : ℤ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (z : Ω × SpaceTime) :
    (cellIncrementIntegrand F h j s t hs hst).val z =
      (Ioc s t).indicator (fun _ => normalizedCellWeight h j z.2.2) z.2.1 := by
  change (Real.sqrt h)⁻¹ * (univ ×ˢ (Ioc s t ×ˢ cell h j)).indicator (fun _ => 1) z = _
  by_cases hs' : z.2.1 ∈ Ioc s t <;> by_cases hj' : z.2.2 ∈ cell h j <;>
    simp [hs', hj', normalizedCellWeight]

/-- Interval increments of the projected cell noise are precisely Walsh integrals
of the normalized indicators. -/
theorem walsh_cellIncrement [IsProbabilityMeasure P] (W : WhiteNoise F)
    (h : ℝ) (j : ℤ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (W.walshIntegral.integral (cellIncrementIntegrand F h j s t hs hst) : Ω → ℝ) =ᵐ[P]
      cellIncrement W h j s t hs hst := by
  let r := cellRectangle h j s t hs hst
  let g : PredictableL2 F := PredictableL2.elementary r univ MeasurableSet.univ
  have H := W.walshIntegral.linear (Real.sqrt h)⁻¹ 0 g g
    (cellIncrementIntegrand F h j s t hs hst)
    (Filter.Eventually.of_forall fun z => by change _ = _ + 0 * _; rw [zero_mul, add_zero]; rfl)
  rw [zero_smul, add_zero] at H
  rw [H]
  filter_upwards [Lp.coeFn_smul (Real.sqrt h)⁻¹ (W.walshIntegral.integral g),
    W.walshIntegral.integral_elementary r univ MeasurableSet.univ] with ω hω hval
  simp only [indicator_univ] at hval
  change _ = (Real.sqrt h)⁻¹ * W.value r ω
  rw [hω, Pi.smul_apply, smul_eq_mul, hval]

private theorem cellRectangle_cov_self {h : ℝ} (hh : 0 < h) (j : ℤ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    rectangleCovariance (cellRectangle h j s t hs hst) (cellRectangle h j s t hs hst) =
      (t - s) * h := by
  rw [rectangleCovariance, inter_self, Rectangle.intensity_region, ENNReal.toReal_mul]
  change (ENNReal.ofReal (t - s)).toReal * (volume (cell h j)).toReal = _
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hst), volume_cell, ENNReal.toReal_ofReal hh.le]

/-- Each projected increment has the centered Gaussian law with variance equal to elapsed time. -/
theorem map_cellIncrement (W : WhiteNoise F) {h : ℝ} (hh : 0 < h) (j : ℤ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Measure.map (cellIncrement W h j s t hs hst) P = gaussianReal 0 (t - s).toNNReal := by
  let r := cellRectangle h j s t hs hst
  let c := (Real.sqrt h)⁻¹
  change Measure.map ((c * ·) ∘ W.value r) P = _
  have hc : Measurable (c * ·) := measurable_const.mul measurable_id
  rw [← Measure.map_map hc (W.measurable_value r),
    W.map_value, gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  change c ^ 2 * ((rectangleCovariance r r).toNNReal : ℝ) = _
  rw [cellRectangle_cov_self hh j s t hs hst,
    Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hst) hh.le)]
  dsimp [c]
  rw [inv_pow, Real.sq_sqrt hh.le]
  field_simp [hh.ne']

/-- Linear combinations across disjoint cells have diagonal Gaussian variance.
Each cell may have its own interval. -/
theorem map_sum_cellIncrement (W : WhiteNoise F) {h : ℝ} (hh : 0 < h) (n : ℕ)
    (j : Fin n → ℤ) (hj : Function.Injective j) (s t : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (b : Fin n → ℝ) :
    Measure.map (fun ω => ∑ i, b i * cellIncrement W h (j i) (s i) (t i) (hs i) (hst i) ω) P =
      gaussianReal 0 (∑ i, b i ^ 2 * (t i - s i)).toNNReal := by
  let r := fun i => cellRectangle h (j i) (s i) (t i) (hs i) (hst i)
  let c := (Real.sqrt h)⁻¹
  let v := fun i => b i * c
  have hv (i : Fin n) :
      (∑ k, v i * v k * rectangleCovariance (r i) (r k)) =
        b i ^ 2 * (t i - s i) := by
    rw [Finset.sum_eq_single i]
    · rw [cellRectangle_cov_self hh (j i) (s i) (t i) (hs i) (hst i)]
      have hc : c ^ 2 * h = 1 := by
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt hh.le, inv_mul_cancel₀ hh.ne']
      calc
        _ = b i ^ 2 * (t i - s i) * (c ^ 2 * h) := by dsimp [v]; ring
        _ = _ := by rw [hc, mul_one]
    · intro k _ hk
      have hd := cell_disjoint hh (fun h' => hk (hj h').symm : j i ≠ j k)
      rw [rectangleCovariance_eq]
      change v i * v k * (_ * (volume (cell h (j i) ∩ cell h (j k))).toReal) = _
      rw [hd.inter_eq, measure_empty, ENNReal.toReal_zero, mul_zero, mul_zero]
    · simp
  have H := W.gaussian n r v
  simp only [hv] at H
  convert H using 2
  funext ω
  apply Finset.sum_congr rfl
  intro k _
  change b k * (c * W.value (r k) ω) = (b k * c) * W.value (r k) ω
  ring

/-- Any finite set of distinct cells gives independent normalized white-noise
increments, also when the cells' time intervals overlap. -/
theorem iIndepFun_cellIncrement [IsProbabilityMeasure P] (W : WhiteNoise F) {h : ℝ}
    (hh : 0 < h) (n : ℕ) (j : Fin n → ℤ) (hj : Function.Injective j)
    (s t : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) :
    iIndepFun (fun i => cellIncrement W h (j i) (s i) (t i) (hs i) (hst i)) P := by
  let X := fun i => cellIncrement W h (j i) (s i) (t i) (hs i) (hst i)
  have hX (i : Fin n) : Measurable (X i) :=
    (measurable_cellIncrement W h (j i) (s i) (t i) (hs i) (hst i)).mono (F.filtration.le _) le_rfl
  change iIndepFun X P
  apply (iIndepFun_iff_charFun_pi (fun i => (hX i).aemeasurable)).2
  intro ξ
  have hlaw : P.map (fun ω => ∑ i, ξ i * X i ω) =
      gaussianReal 0 (∑ i, ξ i ^ 2 * (t i - s i)).toNNReal :=
    map_sum_cellIncrement W hh n j hj s t hs hst (fun i => ξ i)
  have hscalar (i : Fin n) : P.map (X i) = gaussianReal 0 (t i - s i).toNNReal :=
    map_cellIncrement W hh (j i) (s i) (t i) (hs i) (hst i)
  have hm : Measurable (fun ω => WithLp.toLp 2 (X · ω)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (measurable_pi_lambda _ hX)
  have hm' : Measurable (fun ω => ∑ i, ξ i * X i ω) :=
    Finset.measurable_sum _ fun i _ => (hX i).const_mul _
  calc
    _ = charFun (P.map (fun ω => ∑ i, ξ i * X i ω)) (1 : ℝ) := by
      unfold charFun
      rw [integral_map hm.aemeasurable (by fun_prop), integral_map hm'.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with ω
      have hi : inner ℝ (WithLp.toLp 2 (X · ω)) ξ = ∑ i, ξ i * X i ω := by
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i _
        change inner ℝ (X i ω) (ξ i) = _
        simp [RCLike.inner_apply]
      change Complex.exp ((inner ℝ (WithLp.toLp 2 (X · ω)) ξ : ℂ) * Complex.I) =
        Complex.exp ((inner ℝ (∑ i, ξ i * X i ω) (1 : ℝ) : ℂ) * Complex.I)
      rw [hi]
      simp [RCLike.inner_apply]
    _ = _ := by
      rw [hlaw]
      simp only [hscalar, charFun_gaussianReal, Complex.ofReal_zero, mul_zero,
        Complex.ofReal_one, one_pow, mul_one]
      rw [← Complex.exp_sum]
      have hpos (i : Fin n) : 0 ≤ t i - s i := sub_nonneg.mpr (hst i)
      have hv : 0 ≤ ∑ i, ξ i ^ 2 * (t i - s i) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hpos i)
      rw [show ((∑ i, ξ i ^ 2 * (t i - s i)).toNNReal : ℂ) =
        ((∑ i, ξ i ^ 2 * (t i - s i) : ℝ) : ℂ) by exact_mod_cast Real.coe_toNNReal _ hv]
      congr 1
      push_cast
      simp only [zero_mul, zero_sub]
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [show ((t i - s i).toNNReal : ℂ) = ((t i - s i : ℝ) : ℂ) by
        exact_mod_cast Real.coe_toNNReal _ (hpos i)]
      push_cast
      ring

/-- Every normalized cell increment is independent of the given filtration at
its left endpoint. -/
theorem cellIncrement_indepPast (W : WhiteNoise F) (h : ℝ) (j : ℤ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Indep (F.filtration s) ((borel ℝ).comap (cellIncrement W h j s t hs hst)) P := by
  let r := cellRectangle h j s t hs hst
  let G := fun (ω : Ω) (_ : Fin 1) => W.value r ω
  have hi : Indep (F.filtration s) (MeasurableSpace.comap G inferInstance) P :=
    W.independentFuture s hs 1 (fun _ => r) (fun _ => le_rfl)
  have hm : Measurable[MeasurableSpace.comap G inferInstance] (cellIncrement W h j s t hs hst) := by
    have h := ((measurable_pi_apply (0 : Fin 1)).comp (comap_measurable G)).const_mul
      ((Real.sqrt h)⁻¹)
    exact h
  exact indep_of_indep_of_le_right hi hm.comap_le

/-- A continuous adapted version of the normalized cell coordinate, tied to
the original white noise at every fixed time and to its Walsh interval integrals. -/
theorem exists_continuous_cellCoordinate [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h : ℝ} (hh : 0 < h) (j : ℤ) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      (∀ t : ℝ≥0, Measurable[F.filtration (t : ℝ)] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Y 0 =ᵐ[P] 0 ∧
      ∀ (s t : ℝ≥0) (hst : s ≤ t),
        (fun ω => Y t ω - Y s ω) =ᵐ[P] cellIncrement W h j s t s.property hst ∧
        Measure.map (fun ω => Y t ω - Y s ω) P = gaussianReal 0 ((t : ℝ) - s).toNNReal ∧
        Indep (F.filtration (s : ℝ)) ((borel ℝ).comap (fun ω => Y t ω - Y s ω)) P := by
  have hfin : volume (cell h j) < ∞ := by rw [volume_cell]; exact ENNReal.ofReal_lt_top
  obtain ⟨Z, hZm, hZ, hZcont⟩ := W.exists_continuous_coordinate (cell h j) measurableSet_Ico hfin
  let Y := fun (t : ℝ≥0) ω => (Real.sqrt h)⁻¹ * Z t ω
  refine ⟨Y, fun t => (hZm t).const_mul _, fun ω => continuous_const.mul (hZcont ω), ?_, ?_⟩
  · have hnull : intensity (cellRectangle h j 0 0 le_rfl le_rfl).region = 0 := by
      rw [Rectangle.intensity_region]
      simp [cellRectangle]
    have hzero := W.value_eq_zero_ae_of_null_region _ hnull
    filter_upwards [hZ 0, hzero] with ω hw hz
    change (Real.sqrt h)⁻¹ * Z 0 ω = 0
    rw [hw]
    change (Real.sqrt h)⁻¹ * W.value (cellRectangle h j 0 0 le_rfl le_rfl) ω = 0
    exact mul_eq_zero_of_right _ hz
  · intro s t hst
    have hinc : (fun ω => Y t ω - Y s ω) =ᵐ[P]
        cellIncrement W h j s t s.property hst := by
      have hsplit := W.value_split_time_ae (cellRectangle h j 0 t le_rfl t.property) s s.property hst
      filter_upwards [hZ s, hZ t, hsplit] with ω hw₁ hw₂ hw
      change (Real.sqrt h)⁻¹ * Z t ω - (Real.sqrt h)⁻¹ * Z s ω = _
      rw [hw₁, hw₂, ← mul_sub]
      change (Real.sqrt h)⁻¹ * (W.value (cellRectangle h j 0 t le_rfl t.property) ω -
        W.value (cellRectangle h j 0 s le_rfl s.property) ω) =
          (Real.sqrt h)⁻¹ * W.value (cellRectangle h j s t s.property hst) ω
      congr 1
      change W.value (cellRectangle h j 0 t le_rfl t.property) ω =
        W.value (cellRectangle h j 0 s le_rfl s.property) ω +
          W.value (cellRectangle h j s t s.property hst) ω at hw
      rw [hw, add_sub_cancel_left]
    refine ⟨hinc, (Measure.map_congr hinc).trans (map_cellIncrement W hh j s t s.property hst), ?_⟩
    have hraw := cellIncrement_indepPast W h j s t s.property hst
    rw [Indep_iff]
    intro A B hA hB
    obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp hB
    have hpre := hinc.preimage D
    calc
      _ = P (A ∩ cellIncrement W h j s t s.property hst ⁻¹' D) :=
        measure_congr ((Filter.EventuallyEq.refl _ A).inter hpre)
      _ = _ := by
        rw [(Indep_iff _ _ _).mp hraw _ _ hA (measurableSet_comap.mpr ⟨D, hD, rfl⟩),
          measure_congr hpre]

end SBM.SelectionLatticeWalshCells

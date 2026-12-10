import SBM.ShiftedWalshProcess
import SBM.WhiteNoiseSpatialBrownian
import SBM.TiltCoordinate

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 700000 in
/-- The cross-energy correction for a unit spatial bump is exactly the
stopped clipped drift of its scalar coordinate. -/
theorem PredictableL2.crossRate_selectedWeight_source_feedback
    {s T a : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet A) (w : Ω → ℝ → ℝ) (hunit : ∀ ω, (∫ y, w ω y ^ 2) = 1)
    (g : PredictableL2 F)
    (hg : g.val = fun z => spatialWeightIntegrand (w z.1) s T z.2)
    (k : PredictableL2 F) (Y : ℝ → Ω → ℝ)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYm : ∀ t ≥ 0, Measurable[F.filtration t] (Y t))
    (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτs : ∀ ω, s ≤ τ ω)
    (hk : ∀ r ∈ Ioc s T, ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = if ω ∈ A ∧ r ≤ τ ω then
        clippedTiltDrift a (Y r ω) * w ω y else 0) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc s T,
      (∫ r in (0 : ℝ)..t, k.crossRate g ω r) =
        if ω ∈ A then ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω) else 0 := by
  let q (z : Ω × ℝ) : ℝ :=
    if z.1 ∈ A ∧ z.2 ∈ Ioc s T ∧ z.2 ≤ τ z.1 then clippedTiltDrift a (Y (max 0 z.2) z.1) else 0
  have hYj : Measurable (Function.uncurry fun (r : ℝ) ω => Y (max 0 r) ω) := by
    exact measurable_uncurry_of_continuous_of_measurable
      (fun ω => (hYc ω).comp (continuous_const.max continuous_id))
      (fun r => (hYm _ (le_max_left _ _)).mono (F.filtration.le _) le_rfl)
  have hτm : Measurable τ := measurable_of_Iic fun r => F.filtration.le r _ (hτ r)
  have hqm : Measurable q := by
    exact Measurable.ite ((measurable_fst hA).inter ((measurable_snd measurableSet_Ioc).inter
      (measurableSet_le measurable_snd (hτm.comp measurable_fst))))
      ((lipschitz_clippedTiltDrift a).continuous.measurable.comp (hYj.comp measurable_swap))
      measurable_const
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hMeas : MeasurableSet {z : Ω × ℝ | k.crossRate g z.1 z.2 = q z} :=
    measurableSet_eq_fun (k.measurable_crossRate g) hqm
  have hsec : ∀ᵐ r ∂μ, ∀ᵐ ω ∂P, k.crossRate g ω r = q (ω, r) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    by_cases hs' : r ∈ Ioc s T
    · filter_upwards [hk r hs'] with ω hω
      by_cases H : ω ∈ A ∧ r ≤ τ ω
      · have hpoint (y : ℝ) : k.val (ω, r, y) * g.val (ω, r, y) =
            clippedTiltDrift a (Y r ω) * w ω y ^ 2 := by
          rw [hω y, if_pos H, hg]
          change _ * spatialWeightIntegrand (w ω) s T (r, y) = _
          rw [spatialWeightIntegrand, indicator_of_mem hs']
          ring
        have hq : ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω := ⟨H.1, hs', H.2⟩
        unfold PredictableL2.crossRate
        simp_rw [hpoint, integral_const_mul, hunit ω, mul_one]
        simp only [q, if_pos hq, max_eq_right hr.1.le]
      · have hpoint (y : ℝ) : k.val (ω, r, y) = 0 := by rw [hω y, if_neg H]
        have hq : ¬(ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω) := fun h => H ⟨h.1, h.2.2⟩
        simp only [PredictableL2.crossRate, hpoint, zero_mul, integral_zero, q, if_neg hq]
    · refine ae_of_all _ fun ω => ?_
      have hpoint (y : ℝ) : g.val (ω, r, y) = 0 := by
        rw [hg]
        exact indicator_of_notMem hs' _
      have hq : ¬(ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω) := fun h => hs' h.2.1
      simp only [PredictableL2.crossRate, hpoint, mul_zero, integral_zero, q, if_neg hq]
  have hrate : ∀ᵐ ω ∂P, ∀ᵐ r ∂μ, k.crossRate g ω r = q (ω, r) :=
    (Measure.ae_ae_comm hMeas).mpr hsec
  filter_upwards [hrate] with ω hω t ht
  have hmin : s ≤ min t (τ ω) := le_min ht.1 (hτs ω)
  rw [intervalIntegral.integral_of_le (hs.trans ht.1)]
  calc
    _ = ∫ r in Ioc 0 t, q (ω, r) := by
      apply integral_congr_ae
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hω
    _ = _ := by
      by_cases hsel : ω ∈ A
      · rw [if_pos hsel, intervalIntegral.integral_of_le hmin]
        let J := Ioc s (min t (τ ω))
        have hset : J ⊆ Ioc 0 t := fun _ hr => ⟨hs.trans_lt hr.1, hr.2.trans (min_le_left _ _)⟩
        have hAm : MeasurableSet J := measurableSet_Ioc
        have hres : ((volume : Measure ℝ).restrict (Ioc 0 t)).restrict J = volume.restrict J := by
          rw [Measure.restrict_restrict hAm, inter_eq_left.mpr hset]
        change (∫ r in Ioc 0 t, q (ω, r)) = ∫ r in J, clippedTiltDrift a (Y r ω)
        rw [← hres, ← integral_indicator hAm]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
        have h : r ∈ J ↔ r ∈ Ioc s T ∧ r ≤ τ ω := by
          change (s < r ∧ r ≤ min t (τ ω)) ↔ (s < r ∧ r ≤ T) ∧ r ≤ τ ω
          rw [le_min_iff]
          exact ⟨fun ⟨hrs, hrt, hrτ⟩ => ⟨⟨hrs, hrt.trans ht.2⟩, hrτ⟩,
            fun ⟨⟨hrs, _⟩, hrτ⟩ => ⟨hrs, hr.2, hrτ⟩⟩
        by_cases H : r ∈ J
        · simp only [q, if_pos (show ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω from ⟨hsel, h.mp H⟩), indicator_of_mem H, max_eq_right hr.1.le]
        · simp only [q, if_neg (show ¬(ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω) from fun hbad => H (h.mpr hbad.2)), indicator_of_notMem H]
      · rw [if_neg hsel]
        have he : (fun r => q (ω, r)) = 0 := by
          funext r
          simp only [q, if_neg (show ¬(ω ∈ A ∧ r ∈ Ioc s T ∧ r ≤ τ ω) from fun h => hsel h.1), Pi.zero_apply]
        rw [he, integral_zero']


set_option maxHeartbeats 700000 in
/-- The cross-energy correction for a unit spatial bump is exactly the
stopped clipped drift of its scalar coordinate. -/
theorem PredictableL2.crossRate_randomWeight_source_feedback
    {s T a : ℝ} (hs : 0 ≤ s) (w : Ω → ℝ → ℝ) (hunit : ∀ ω, (∫ y, w ω y ^ 2) = 1)
    (g : PredictableL2 F)
    (hg : g.val = fun z => spatialWeightIntegrand (w z.1) s T z.2)
    (k : PredictableL2 F) (Y : ℝ → Ω → ℝ)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYm : ∀ t ≥ 0, Measurable[F.filtration t] (Y t))
    (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτs : ∀ ω, s ≤ τ ω)
    (hk : ∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = clippedTiltDrift a (Y (min r (τ ω)) ω) *
        (if r ∈ Ioc s T ∧ r ≤ τ ω then w ω y else 0)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc s T,
      (∫ r in (0 : ℝ)..t, k.crossRate g ω r) =
        ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω) := by
  have h := PredictableL2.crossRate_selectedWeight_source_feedback hs (A := univ) MeasurableSet.univ
    w hunit g hg k Y hYc hYm τ hτ hτs (fun r hr => by
      filter_upwards [hk r ⟨hs.trans_lt hr.1, hr.2⟩] with ω hω y
      rw [hω y]
      by_cases h : r ≤ τ ω
      · rw [if_pos ⟨hr, h⟩, if_pos ⟨mem_univ _, h⟩, min_eq_left h]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h h'.2), mul_zero])
  simpa only [mem_univ, if_true] using h

set_option maxHeartbeats 700000 in
/-- The cross-energy correction for a unit spatial bump is exactly the
stopped clipped drift of its scalar coordinate. -/
theorem PredictableL2.crossRate_source_feedback
    {s T a : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) {w : ℝ → ℝ}
    (hw : Measurable w) (hL : MemLp w 2 volume) (hunit : (∫ y, w y ^ 2) = 1)
    (k : PredictableL2 F) (Y : ℝ → Ω → ℝ)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYm : ∀ t ≥ 0, Measurable[F.filtration t] (Y t))
    (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτs : ∀ ω, s ≤ τ ω)
    (hk : ∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = clippedTiltDrift a (Y (min r (τ ω)) ω) *
        (if r ∈ Ioc s T ∧ r ≤ τ ω then w y else 0)) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc s T,
      (∫ r in (0 : ℝ)..t, k.crossRate (PredictableL2.ofSpatialWeight hs hsT hw hL) ω r) =
        ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω) :=
  PredictableL2.crossRate_randomWeight_source_feedback hs (fun _ => w) (fun _ => hunit)
    (PredictableL2.ofSpatialWeight hs hsT hw hL) rfl k Y hYc hYm τ hτ hτs hk

theorem ae_eqOn_Icc_of_continuousOn {Q : Measure Ω} {s T : ℝ}
    {X Z : Ω → ℝ → ℝ}
    (hX : ∀ᵐ ω ∂Q, ContinuousOn (X ω) (Icc s T))
    (hZ : ∀ᵐ ω ∂Q, ContinuousOn (Z ω) (Icc s T))
    (he : ∀ t ∈ Icc s T, ∀ᵐ ω ∂Q, X ω t = Z ω t) :
    ∀ᵐ ω ∂Q, EqOn (X ω) (Z ω) (Icc s T) := by
  by_cases hsT : s < T
  · let S := Ioo s T ∩ Set.range (fun q : ℚ => (q : ℝ))
    have hclose : closure S = Icc s T := by
      apply le_antisymm
      · exact closure_minimal (fun _ h => ⟨h.1.1.le, h.1.2.le⟩) isClosed_Icc
      · rw [← closure_Ioo hsT.ne]
        exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    have hrat (q : ℚ) : ∀ᵐ ω ∂Q, (q : ℝ) ∈ Ioo s T → X ω q = Z ω q := by
      by_cases hq : (q : ℝ) ∈ Ioo s T
      · exact (he q ⟨hq.1.le, hq.2.le⟩).mono fun _ hw _ => hw
      · exact ae_of_all _ fun _ h => (hq h).elim
    filter_upwards [hX, hZ, ae_all_iff.mpr hrat] with ω hXω hZω hω
    have hS : EqOn (X ω) (Z ω) S := by
      rintro _ ⟨hr, ⟨q, rfl⟩⟩
      exact hω q hr
    rw [← hclose] at hXω hZω ⊢
    intro r hr
    exact le_antisymm (le_on_closure (fun t ht => (hS ht).le) hXω hZω hr)
      (le_on_closure (fun t ht => (hS ht).ge) hZω hXω hr)
  · by_cases hs : s ≤ T
    · have h : s = T := le_antisymm hs (le_of_not_gt hsT)
      subst T
      simpa only [Icc_self, eqOn_singleton] using he s (by simp)
    · rw [Icc_eq_empty hs]
      exact ae_of_all _ fun _ => eqOn_empty _ _

set_option maxHeartbeats 650000 in
/-- Under the likelihood, the original source coordinate solves the
stopped feedback equation driven by the source bump of the shifted noise.
The equation holds simultaneously on the entire local interval. -/
theorem WhiteNoise.exists_shiftedSelectedWeight_coordinate (W : WhiteNoise F)
    {L : Ω → ℝ} (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    [IsProbabilityMeasure (likelihoodMeasure P L)]
    {M : ℝ} (hM : 0 ≤ M) (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    (k : PredictableL2 F) {C : ℝ} (hC : 0 ≤ C)
    (hkE : ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2)
    (W' : WhiteNoise (F.ofLikelihood hLm hLpos))
    (hW : ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator)
    {s T a : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) {A : Set Ω} (hA : MeasurableSet A) (w : Ω → ℝ → ℝ) (hunit : ∀ ω, (∫ y, w ω y ^ 2) = 1)
    (g : PredictableL2 F) (g' : PredictableL2 (F.ofLikelihood hLm hLpos))
    (hg : g.val = fun z => spatialWeightIntegrand (w z.1) s T z.2) (heq : g.val = g'.val)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYm : ∀ t ≥ 0, Measurable[F.filtration t] (Y t))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτs : ∀ ω, s ≤ τ ω)
    (hk : ∀ r ∈ Ioc s T, ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = if ω ∈ A ∧ r ≤ τ ω then
        clippedTiltDrift a (Y r ω) * w ω y else 0) :
    ∃ B : ℝ → Ω → ℝ,
      (∀ t ≥ 0, Measurable[F.filtration t] (B t)) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ t, B t =ᵐ[likelihoodMeasure P L]
        W'.walshProcess g' t) ∧
      ∀ᵐ ω ∂likelihoodMeasure P L, ∀ t ∈ Icc s T,
        Y t ω = B t ω + (if ω ∈ A then ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω) else 0) := by
  let Q := likelihoodMeasure P L
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  let J (ω : Ω) (t : ℝ) := if ω ∈ A then ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω) else 0
  have hCross := PredictableL2.crossRate_selectedWeight_source_feedback hs hA w hunit g hg k Y hYc hYm τ hτ hτs hk
  obtain ⟨B, hBm, hBe, hBc⟩ := W'.exists_continuous_walshProcess g'
  refine ⟨B, hBm, hBc, hBe, ?_⟩
  apply ae_eqOn_Icc_of_continuousOn (X := fun ω t => Y t ω)
    (Z := fun ω t => B t ω + J ω t)
  · exact ae_of_all _ fun ω => (hYc ω).continuousOn
  · apply ae_of_all
    intro ω
    apply (hBc ω).continuousOn.add
    by_cases hsel : ω ∈ A
    · simp only [J, if_pos hsel]
      let d (r : ℝ) := clippedTiltDrift a (Y r ω)
      have hd : Continuous d := (lipschitz_clippedTiltDrift a).continuous.comp (hYc ω)
      have hi : IntervalIntegrable d volume s T := hd.intervalIntegrable _ _
      have hp : ContinuousOn (fun v => ∫ r in s..v, d r) (Icc s T) := by
        rw [← uIcc_of_le hsT]
        exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
      exact hp.comp (continuous_id.min continuous_const).continuousOn
        (fun t ht => ⟨le_min ht.1 (hτs ω), (min_le_left _ _).trans ht.2⟩)
    · simp only [J, if_neg hsel]
      exact continuousOn_const
  · intro t ht
    have hShift := W.walshProcess_likelihood_ae_eq hLm hLpos hM hLb k hC hkE W' hW g g' heq.symm
      (hs.trans ht.1)
    filter_upwards [hShift, hBe t, (hYe t).filter_mono hQP.ae_le,
      hCross.filter_mono hQP.ae_le] with ω hShiftω hBω hYω hCrossω
    rw [hBω, hShiftω, ← hYω, hCrossω t ht]
    exact (sub_add_cancel _ _).symm


set_option maxHeartbeats 650000 in
/-- Under the likelihood, the original source coordinate solves the
stopped feedback equation driven by the source bump of the shifted noise.
The equation holds simultaneously on the entire local interval. -/
theorem WhiteNoise.exists_shiftedRandomWeight_coordinate (W : WhiteNoise F)
    {L : Ω → ℝ} (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    [IsProbabilityMeasure (likelihoodMeasure P L)]
    {M : ℝ} (hM : 0 ≤ M) (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    (k : PredictableL2 F) {C : ℝ} (hC : 0 ≤ C)
    (hkE : ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2)
    (W' : WhiteNoise (F.ofLikelihood hLm hLpos))
    (hW : ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator)
    {s T a : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (w : Ω → ℝ → ℝ) (hunit : ∀ ω, (∫ y, w ω y ^ 2) = 1)
    (g : PredictableL2 F) (g' : PredictableL2 (F.ofLikelihood hLm hLpos))
    (hg : g.val = fun z => spatialWeightIntegrand (w z.1) s T z.2) (heq : g.val = g'.val)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYm : ∀ t ≥ 0, Measurable[F.filtration t] (Y t))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτs : ∀ ω, s ≤ τ ω)
    (hk : ∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = clippedTiltDrift a (Y (min r (τ ω)) ω) *
        (if r ∈ Ioc s T ∧ r ≤ τ ω then w ω y else 0)) :
    ∃ B : ℝ → Ω → ℝ,
      (∀ t ≥ 0, Measurable[F.filtration t] (B t)) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ t, B t =ᵐ[likelihoodMeasure P L]
        W'.walshProcess g' t) ∧
      ∀ᵐ ω ∂likelihoodMeasure P L, ∀ t ∈ Icc s T,
        Y t ω = B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω) := by
  have h := W.exists_shiftedSelectedWeight_coordinate hLm hLpos hM hLb k hC hkE W' hW hs hsT
    (A := univ) MeasurableSet.univ w hunit g g' hg heq Y hYc hYm hYe τ hτ hτs (fun r hr => by
      filter_upwards [hk r ⟨hs.trans_lt hr.1, hr.2⟩] with ω hω y
      rw [hω y]
      by_cases h : r ≤ τ ω
      · rw [if_pos ⟨hr, h⟩, if_pos ⟨mem_univ _, h⟩, min_eq_left h]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h h'.2), mul_zero])
  simpa only [mem_univ, if_true] using h

set_option maxHeartbeats 650000 in
/-- Under the likelihood, the original source coordinate solves the
stopped feedback equation driven by the source bump of the shifted noise.
The equation holds simultaneously on the entire local interval. -/
theorem WhiteNoise.exists_shiftedSource_coordinate (W : WhiteNoise F)
    {L : Ω → ℝ} (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    [IsProbabilityMeasure (likelihoodMeasure P L)]
    {M : ℝ} (hM : 0 ≤ M) (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    (k : PredictableL2 F) {C : ℝ} (hC : 0 ≤ C)
    (hkE : ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2)
    (W' : WhiteNoise (F.ofLikelihood hLm hLpos))
    (hW : ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator)
    {s T a : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) {w : ℝ → ℝ}
    (hw : Measurable w) (hL : MemLp w 2 volume) (hunit : (∫ y, w y ^ 2) = 1)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYm : ∀ t ≥ 0, Measurable[F.filtration t] (Y t))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess (PredictableL2.ofSpatialWeight hs hsT hw hL) t)
    (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτs : ∀ ω, s ≤ τ ω)
    (hk : ∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = clippedTiltDrift a (Y (min r (τ ω)) ω) *
        (if r ∈ Ioc s T ∧ r ≤ τ ω then w y else 0)) :
    ∃ B : ℝ → Ω → ℝ,
      (∀ t ≥ 0, Measurable[F.filtration t] (B t)) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ t, B t =ᵐ[likelihoodMeasure P L]
        W'.walshProcess (PredictableL2.ofSpatialWeight hs hsT hw hL) t) ∧
      ∀ᵐ ω ∂likelihoodMeasure P L, ∀ t ∈ Icc s T,
        Y t ω = B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω) :=
  W.exists_shiftedRandomWeight_coordinate hLm hLpos hM hLb k hC hkE W' hW hs hsT
    (fun _ => w) (fun _ => hunit) (PredictableL2.ofSpatialWeight hs hsT hw hL)
    (PredictableL2.ofSpatialWeight hs hsT hw hL) rfl rfl Y hYc hYm hYe τ hτ hτs hk

end SBM

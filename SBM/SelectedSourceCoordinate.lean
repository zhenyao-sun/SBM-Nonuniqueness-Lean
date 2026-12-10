import SBM.StoppedSignWhiteNoise
import SBM.WalshStoppedProcess
import SBM.WalshRowEnergy
import SBM.AffineLikelihoodHorizon
import SBM.TiltCoordinate

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem predictable_eq_of_val_eq (f g : PredictableL2 F) (h : f.val = g.val) : f = g := by
  cases f
  cases g
  cases h
  rfl

set_option maxHeartbeats 650000 in
/-- Keeping a source only on a start-measurable event gates its
continuous coordinate and predictable Walsh integrand together. -/
theorem WhiteNoise.walshProcess_selected_source (W : WhiteNoise F)
    (g : PredictableL2 F) {s : ℝ} (hs : 0 ≤ s) {A : Set Ω}
    (hA : MeasurableSet[F.filtration s] A) (hpre : ∀ z, z.2.1 ≤ s → g.val z = 0)
    (Y : ℝ → Ω → ℝ) (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t) :
    ∀ t, A.indicator (Y t) =ᵐ[P]
      W.walshProcess (g.restrict (futureEvent A s) (F.predictable_futureEvent A s hs hA)) t := by
  intro t
  let S := futureEvent A s
  let hS := F.predictable_futureEvent A s hs hA
  let f := (g.restrictTime t).restrict S hS
  let f' := (g.restrict S hS).restrictTime t
  have he : f = f' := by
    apply predictable_eq_of_val_eq
    funext z
    change S.indicator ((timeCut Ω t).indicator g.val) z =
      (timeCut Ω t).indicator (S.indicator g.val) z
    by_cases h₁ : z ∈ S <;> by_cases h₂ : z ∈ timeCut Ω t <;>
      simp [h₁, h₂]
  have hz : ((g.restrictTime t).restrictTime s).val = 0 := by
    funext z
    change (timeCut Ω s).indicator ((timeCut Ω t).indicator g.val) z = 0
    by_cases h₁ : z ∈ timeCut Ω s
    · rw [indicator_of_mem h₁]
      by_cases h₂ : z ∈ timeCut Ω t
      · rw [indicator_of_mem h₂, hpre z h₁.2.1.2]
      · exact indicator_of_notMem h₂ _
    · exact indicator_of_notMem h₁ _
  have hzero : W.walshIntegral.integral ((g.restrictTime t).restrictTime s) = 0 := by
    simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 g g
      ((g.restrictTime t).restrictTime s) (ae_of_all _ fun z => by simp [hz])
  have hI := W.integral_futureEvent (g.restrictTime t) A s hs hA
  change (W.walshIntegral.integral f : Ω → ℝ) =ᵐ[P] _ at hI
  rw [he, hzero] at hI
  filter_upwards [hYe t, W.walshProcess_ae_eq g t,
    W.walshProcess_ae_eq (g.restrict S hS) t, hI, Lp.coeFn_zero ℝ 2 P] with ω hω hg hg' hf h0
  rw [hg', hf]
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, hω, hg, h0]
    exact (sub_zero _).symm
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- The stopped coordinate is zero on rejected proposals. Hence both
affine signs have density one there, while accepted proposals have the
original stopped affine terminal densities. -/
theorem WhiteNoise.selected_source_likelihood (W : WhiteNoise F)
    (g : PredictableL2 F) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) {A : Set Ω}
    (hA : MeasurableSet[F.filtration s] A) (hpre : ∀ z, z.2.1 ≤ s → g.val z = 0)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ)
    (hτs : ∀ ω, s ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hY₀ : Y s =ᵐ[P] 0) (a : ℝ)
    (hcap : ∀ᵐ ω ∂P, |a * Y (τ ω) ω| ≤ 1 / 2) :
    ∃ L : Ω → ℝ, Measurable[F.filtration T] L ∧ Integrable L P ∧
      (∀ ω, 0 ≤ L ω) ∧ (∫ ω, L ω ∂P) = 1 ∧
      (L =ᵐ[P] fun ω => if ω ∈ A then 1 + a * Y (τ ω) ω else 1) ∧
      ∀ t ≤ T, P[L | F.filtration t] =ᵐ[P]
        fun ω => if ω ∈ A then 1 + a * Y (min t (τ ω)) ω else 1 := by
  classical
  let g' := g.restrict (futureEvent A s) (F.predictable_futureEvent A s hs hA)
  let Y' (t : ℝ) := A.indicator (Y t)
  have hY'c (ω : Ω) : Continuous (fun t => Y' t ω) := by
    by_cases h : ω ∈ A
    · simpa only [Y', indicator_of_mem h] using hYc ω
    · simpa only [Y', indicator_of_notMem h] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  have hY'₀ : Y' s =ᵐ[P] 0 := by
    filter_upwards [hY₀] with ω hω
    change A.indicator (Y s) ω = 0
    by_cases h : ω ∈ A <;> simp [h, hω]
  have hpos : ∀ᵐ ω ∂P, 0 ≤ 1 + a * Y' (τ ω) ω := by
    filter_upwards [hcap] with ω hω
    by_cases h : ω ∈ A
    · simp only [Y', indicator_of_mem h]
      linarith [(abs_le.mp hω).1]
    · simp only [Y', indicator_of_notMem h, mul_zero, add_zero, zero_le_one]
  obtain ⟨L, hL, hLi, hL₀, hL₁, hTerm, hTimes⟩ := W.exists_stopped_affine_likelihood_at_end g' Y'
    hY'c (W.walshProcess_selected_source g hs hA hpre Y hYe) hτ hs hsT hτs hτT hY'₀ a hpos
  have he (w : Ω) (r : ℝ) : 1 + a * Y' r w = if w ∈ A then 1 + a * Y r w else 1 := by
    by_cases h : w ∈ A <;> simp [Y', h]
  exact ⟨L, hL, hLi, hL₀, hL₁, hTerm.trans (ae_of_all _ fun ω => he ω (τ ω)),
    fun t ht => (hTimes t ht).trans (ae_of_all _ fun ω => he ω (min t (τ ω)))⟩

open SelectionSignedSourceMass

set_option maxHeartbeats 900000 in
/-- A selected slot supplies both signs' chronological likelihood
factors and local shifted noises. Rejected slots contribute density
one and zero drift. The drifts are supported on the stated slot. -/
theorem WhiteNoise.exists_selectedSource_shifted_whiteNoise (W : WhiteNoise F)
    (g : PredictableL2 F) {s T m D : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) {A : Set Ω}
    (hA : MeasurableSet[F.filtration s] A) (hpre : ∀ z, z.2.1 ≤ s → g.val z = 0)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ)
    (hτs : ∀ ω, s ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hY₀ : Y s =ᵐ[P] 0) (hcap : ∀ᵐ ω ∂P, |(tilt D / Real.sqrt m) * Y (τ ω) ω| ≤ 1 / 2)
    {E : ℝ → ℝ} (hEm : Measurable E) (hE : MemLp E 2 volume)
    (henv : ∀ ω r, r ∈ Ioc (0 : ℝ) T → ∀ y, |g.val (ω, r, y)| ≤ |E y|) :
    ∃ (L : Bool → Ω → ℝ) (k : Bool → PredictableL2 F)
      (hLm : ∀ e, Measurable[F.filtration T] (L e))
      (hLb : ∀ e, ∀ᵐ ω ∂P, L e ω ∈ Icc (1 / 2 : ℝ) (3 / 2)),
      (∀ e, P[L e | F.filtration s] =ᵐ[P] 1) ∧
      (∀ᵐ ω ∂P, L true ω + L false ω = 2) ∧
      (∀ e z, z.2.1 ∉ Ioc s T → (k e).val z = 0) ∧
      (∀ e, ∀ᵐ ω ∂P, ω ∉ A → ∀ᵐ p ∂intensity, (k e).val (ω, p) = 0) ∧
      (∀ e, L e =ᵐ[P] fun ω => if ω ∈ A then denominator (if e then 1 else -1)
        (tilt D) (Real.sqrt m) (Y (τ ω) ω) else 1) ∧
      (∀ e r, r ≤ T → P[L e | F.filtration r] =ᵐ[P] fun ω => if ω ∈ A then
        denominator (if e then 1 else -1) (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω) else 1) ∧
      (∀ e r, r ∈ Ioc s T → ∀ᵐ ω ∂P, ∀ y, (k e).val (ω, r, y) =
        if ω ∈ A ∧ r ≤ τ ω then
          clippedTiltDrift ((if e then 1 else -1) * tilt D / Real.sqrt m) (Y r ω) *
            g.val (ω, r, y) else 0) ∧
      ∀ e, ∃ C ≥ 0, (∀ᵐ ω ∂P, (∫ p, (k e).val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2) ∧
        ∃ W' : WhiteNoise (F.ofLikelihood ((hLm e).mono (F.filtration.le _) le_rfl)
          ((hLb e).mono fun _ h => (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1)),
          ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue (k e) r.predictableIndicator := by
  classical
  let a := tilt D / Real.sqrt m
  let g' := g.restrict (futureEvent A s) (F.predictable_futureEvent A s hs hA)
  let Y' (t : ℝ) := A.indicator (Y t)
  have hY'c (ω : Ω) : Continuous (fun t => Y' t ω) := by
    by_cases h : ω ∈ A
    · simpa only [Y', indicator_of_mem h] using hYc ω
    · simpa only [Y', indicator_of_notMem h] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  have hY'₀ : Y' s =ᵐ[P] 0 := by
    filter_upwards [hY₀] with ω hω
    change A.indicator (Y s) ω = 0
    by_cases h : ω ∈ A <;> simp [h, hω]
  have hcap' : ∀ᵐ ω ∂P, |a * Y' (τ ω) ω| ≤ 1 / 2 := by
    filter_upwards [hcap] with ω hω
    by_cases h : ω ∈ A
    · simpa only [Y', indicator_of_mem h] using hω
    · simp only [Y', indicator_of_notMem h, mul_zero, abs_zero]
      norm_num
  have henv' (ω : Ω) (r : ℝ) (hr : r ∈ Ioc 0 T) (y : ℝ) : |g'.val (ω, r, y)| ≤ |E y| := by
    change |(futureEvent A s).indicator g.val (ω, r, y)| ≤ _
    by_cases h : (ω, r, y) ∈ futureEvent A s
    · rw [indicator_of_mem h]
      exact henv ω r hr y
    · rw [indicator_of_notMem h, abs_zero]
      exact abs_nonneg _
  obtain ⟨L₁, L₂, hm₁, hm₂, hp₁, hp₂, _, _, k₁, k₂, W₁, W₂, hdata, hW₁, hW₂, hCond₁, hCond₂, _⟩ :=
    W.exists_stoppedSign_whiteNoise g' Y' hY'c (W.walshProcess_selected_source g hs hA hpre Y hYe)
      hτ hs hsT hτs hτT hY'₀ hcap' hE henv'
  let L (e : Bool) := if e then L₁ else L₂
  let K (e : Bool) := if e then k₁ else k₂
  let S : Set (Ω × SpaceTime) := {z | z.2.1 ∈ Ioc s T}
  have hS : MeasurableSet[F.predictable] S := by
    convert F.predictable_spaceTime (measurableSet_Ioc.prod MeasurableSet.univ :
      MeasurableSet (Ioc s T ×ˢ (univ : Set ℝ))) using 1
    ext z
    change (z.2.1 ∈ Ioc s T) ↔ (0 < z.2.1 ∧ z.2 ∈ Ioc s T ×ˢ univ)
    exact ⟨fun h => ⟨hs.trans_lt h.1, h, mem_univ _⟩, fun h => h.2.1⟩
  let k (e : Bool) := (K e).restrict S hS
  have hk (e : Bool) (z : Ω × SpaceTime) (hz : z.2.1 ∉ Ioc s T) : (k e).val z = 0 :=
    indicator_of_notMem (show z ∉ S from hz) _
  have hLm (e : Bool) : Measurable[F.filtration T] (L e) := (hdata e).1
  have hLb (e : Bool) : ∀ᵐ ω ∂P, L e ω ∈ Icc (1 / 2 : ℝ) (3 / 2) := (hdata e).2.2.1
  have hTerm (e : Bool) : L e =ᵐ[P] fun ω => if ω ∈ A then
      denominator (if e then 1 else -1) (tilt D) (Real.sqrt m) (Y (τ ω) ω) else 1 := by
    filter_upwards [(hdata e).2.2.2.1] with ω hω
    change (if e then L₁ else L₂) ω = _
    rw [hω]
    by_cases h : ω ∈ A
    · simp only [Y', indicator_of_mem h, if_pos h]
    · simp only [Y', indicator_of_notMem h, if_neg h, denominator, mul_zero, zero_div, add_zero]
  have hcancel : ∀ᵐ ω ∂P, L true ω + L false ω = 2 := by
    filter_upwards [hTerm true, hTerm false] with ω h₁ h₂
    rw [h₁, h₂]
    by_cases h : ω ∈ A <;> simp [h, denominator] <;> ring
  have hCond (e : Bool) (r : ℝ) (hr : r ≤ T) : P[L e | F.filtration r] =ᵐ[P] fun ω => if ω ∈ A then
      denominator (if e then 1 else -1) (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω) else 1 := by
    have h : P[L e | F.filtration r] =ᵐ[P] fun ω =>
        denominator (if e then 1 else -1) (tilt D) (Real.sqrt m) (Y' (min r (τ ω)) ω) := by
      cases e
      · exact hCond₂ r hr
      · exact hCond₁ r hr
    filter_upwards [h] with ω hω
    rw [hω]
    by_cases hωA : ω ∈ A
    · simp only [Y', indicator_of_mem hωA, if_pos hωA]
    · simp only [Y', indicator_of_notMem hωA, if_neg hωA, denominator, mul_zero, zero_div, add_zero]
  have hKprod (e : Bool) : ∀ᵐ ω ∂P, ∀ᵐ p ∂intensity,
      (K e).val (ω, p) = (k e).val (ω, p) ∧ (ω ∉ A → (k e).val (ω, p) = 0) := by
    have hAux : ({z : Ω × SpaceTime | z.1 ∉ A → (k e).val z = 0} : Set (Ω × SpaceTime)) =
        Prod.fst ⁻¹' A ∪ {z | (k e).val z = 0} := by
      ext z
      change (z.1 ∉ A → (k e).val z = 0) ↔ z.1 ∈ A ∨ (k e).val z = 0
      by_cases h : z.1 ∈ A <;> simp [h]
    have hmeas : MeasurableSet {z : Ω × SpaceTime |
        (K e).val z = (k e).val z ∧ (z.1 ∉ A → (k e).val z = 0)} :=
      (measurableSet_eq_fun ((K e).predictable.mono F.predictable_le le_rfl)
        ((k e).predictable.mono F.predictable_le le_rfl)).inter
        (by
          refine (congrArg (fun S : Set (Ω × SpaceTime) => MeasurableSet S) hAux).mpr ?_
          exact (measurable_fst (F.filtration.le s _ hA)).union
            (measurableSet_eq_fun ((k e).predictable.mono F.predictable_le le_rfl)
              (measurable_const (a := (0 : ℝ)))))
    apply (Measure.ae_ae_comm hmeas).mpr
    apply ae_of_all
    intro p
    by_cases hp : p.1 ∈ Ioc 0 T
    · filter_upwards [(hdata e).2.2.2.2.1 p.1 hp] with ω he
      by_cases hslot : p.1 ∈ Ioc s T
      · have hEq : (k e).val (ω, p) = (K e).val (ω, p) :=
          indicator_of_mem (show (ω, p) ∈ S from hslot) _
        refine ⟨hEq.symm, fun hω => ?_⟩
        rw [hEq, he p.2]
        have hz : g'.val (ω, p) = 0 := indicator_of_notMem (fun h => hω h.1) _
        simp only [hz, ite_self, mul_zero]
      · have htime : p.1 ≤ s := le_of_not_gt (fun h => hslot ⟨h, hp.2⟩)
        have hz : g'.val (ω, p) = 0 := indicator_of_notMem (fun h => htime.not_gt h.2.1) _
        exact ⟨(he p.2).trans (by rw [hz, ite_self, mul_zero, hk e _ hslot]), fun _ => hk e _ hslot⟩
    · apply ae_of_all
      intro ω
      have hslot : p.1 ∉ Ioc s T := fun h => hp ⟨hs.trans_lt h.1, h.2⟩
      exact ⟨((hdata e).2.2.2.2.2 (ω, p) hp).trans (hk e _ hslot).symm, fun _ => hk e _ hslot⟩
  refine ⟨L, k, hLm, hLb, fun e => (hdata e).2.1, hcancel, hk,
    fun e => (hKprod e).mono fun _ h he => h.mono fun _ hp => hp.2 he, hTerm, hCond, ?_, ?_⟩
  · intro e r hr
    filter_upwards [(hdata e).2.2.2.2.1 r ⟨hs.trans_lt hr.1, hr.2⟩] with ω he y
    have hEq : (k e).val (ω, r, y) = (K e).val (ω, r, y) :=
      indicator_of_mem (show (ω, r, y) ∈ S from hr) _
    rw [hEq, he y]
    by_cases h : ω ∈ A ∧ r ≤ τ ω
    · have hg' : g'.val (ω, r, y) = g.val (ω, r, y) :=
        indicator_of_mem (show (ω, r, y) ∈ futureEvent A s from ⟨h.1, hr.1, mem_univ _⟩) _
      rw [if_pos h, if_pos h.2, hg', min_eq_left h.2]
      simp only [Y', indicator_of_mem h.1, clippedTiltDrift]
      have heq (z : ℝ) : denominator (if e then 1 else -1) (tilt D) (Real.sqrt m) z =
          1 + ((if e then 1 else -1) * tilt D / Real.sqrt m) * z := by
        unfold denominator
        ring
      rw [heq]
    · rw [if_neg h]
      by_cases hτr : r ≤ τ ω
      · have hg' : g'.val (ω, r, y) = 0 := indicator_of_notMem
          (show (ω, r, y) ∉ futureEvent A s from fun ht => h ⟨ht.1, hτr⟩) _
        rw [if_pos hτr, hg', mul_zero]
      · rw [if_neg hτr, mul_zero]
  intro e
  let a' := (if e then 1 else -1) * tilt D / Real.sqrt m
  let β (y : ℝ) := (2 * |a'|) * E y
  have hβm : Measurable β := hEm.const_mul _
  have hβ : MemLp β 2 volume := hE.const_mul _
  have hkb (r : ℝ) (hr : r ∈ Ioc 0 T) : ∀ᵐ ω ∂P, ∀ y, |(k e).val (ω, r, y)| ≤ |β y| := by
    filter_upwards [(hdata e).2.2.2.2.1 r hr] with ω he y
    by_cases h : r ∈ Ioc s T
    · have hEq : (k e).val (ω, r, y) = (K e).val (ω, r, y) :=
        indicator_of_mem (show (ω, r, y) ∈ S from h) _
      rw [hEq, he y]
      have hden (z : ℝ) : denominator (if e then 1 else -1) (tilt D) (Real.sqrt m) z = 1 + a' * z := by
        unfold denominator a'
        ring
      rw [hden, ← clippedTiltDrift]
      by_cases hτr : r ≤ τ ω
      · rw [if_pos hτr, abs_mul, show |β y| = (2 * |a'|) * |E y| by
          change |(2 * |a'|) * E y| = _
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |a'|)]]
        exact mul_le_mul (abs_clippedTiltDrift_le a' _) (henv' ω r hr y) (abs_nonneg _) (by positivity)
      · rw [if_neg hτr, mul_zero, abs_zero]
        exact abs_nonneg _
    · rw [hk e _ h, abs_zero]
      exact abs_nonneg _
  have hT := hs.trans hsT
  let C := Real.sqrt (T * ∫ y, β y ^ 2)
  have hrow : ∀ᵐ ω ∂P, (∫ p, (k e).val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2 := by
    unfold C
    rw [Real.sq_sqrt (mul_nonneg hT (integral_nonneg fun _ => sq_nonneg _))]
    exact (k e).rowEnergy_le_of_spatialEnvelope hT (fun z hz => hk e z
      (fun h => hz ⟨hs.trans_lt h.1, h.2⟩)) hβm hβ hkb
  have hfit : (K e).val =ᵐ[noiseProductMeasure P] (k e).val := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((K e).predictable.mono F.predictable_le le_rfl)
      ((k e).predictable.mono F.predictable_le le_rfl))).mpr
    exact (hKprod e).mono fun _ h => h.mono fun _ he => he.1
  refine ⟨C, Real.sqrt_nonneg _, hrow, ?_⟩
  have hshift (r : Rectangle) := W.shiftedWalshValue_congr_drift hfit r.predictableIndicator
  cases e
  · exact ⟨W₂, fun r => (hW₂ r).trans (hshift r)⟩
  · exact ⟨W₁, fun r => (hW₁ r).trans (hshift r)⟩

end SBM

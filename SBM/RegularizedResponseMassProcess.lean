import SBM.PrescribedRegularizedMassProcess
import SBM.FrozenWalshIncrement
import SBM.FrozenWalshCombination

open Filter Function MeasureTheory Set

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2450000 in
/-- The upper-envelope comparison error has the unweighted forced
mass equation on the original noise, starting at the freeze time. -/
theorem PrescribedRegularizedMildOn.exists_response_mass_process
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c d e u v w y : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (X : PrescribedRegularizedMildOn W η T f d w) (Y : PrescribedRegularizedMildOn W η T f e y)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2))
    (he : Measurable[F.predictable] (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hdi : Integrable (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2) (P.prod intensity))
    (hei : Integrable (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2) (P.prod intensity))
    (hPosU : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x)
    (hPosV : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ v ω t x)
    (hPosX : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ w ω t x)
    (hPosY : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ y ω t x) :
    let D (ω : Ω) (s x : ℝ) := (u ω s x - v ω s x) + (w ω s x - y ω s x)
    let S (ω : Ω) (s x : ℝ) := (b ω s x - c ω s x) + (d ω s x - e ω s x)
    let σ (ω : Ω) (s x : ℝ) :=
      (regularizedCoeff η (u ω s x) - regularizedCoeff η (v ω s x)) +
      (regularizedCoeff η (w ω s x) - regularizedCoeff η (y ω s x))
    let J (s : ℝ) (ω : Ω) := ∫ x, D ω s x
    let R (ω : Ω) (s : ℝ) := ∫ x, S ω s x
    ∃ g : PredictableL2 F,
      g.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator
        (fun p => σ p.1 p.2.1 p.2.2)) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (R ω) volume a T) ∧
      ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, J t ω = J a ω + W.walshProcess g t ω + ∫ r in a..t, R ω r := by
  intro D S σ J R
  have hT := ha.le.trans haT
  obtain ⟨kU, hU, _, hUeq⟩ := U.exists_forced_mass_process hη hT hf hfI hb hbi hPosU
  obtain ⟨kV, hV, _, hVeq⟩ := V.exists_forced_mass_process hη hT hf hfI hc hci hPosV
  obtain ⟨kX, hX, _, hXeq⟩ := X.exists_forced_mass_process hη hT hf hfI hd hdi hPosX
  obtain ⟨kY, hY, _, hYeq⟩ := Y.exists_forced_mass_process hη hT hf hfI he hei hPosY
  let g₀ := (kU.addScaled kV (-1)).addScaled (kX.addScaled kY (-1)) 1
  let g := g₀.afterTime a
  have hG₀ : g₀.val = (timeCut Ω T).indicator (fun p => σ p.1 p.2.1 p.2.2) := by
    funext p
    change kU.val p + (-1) * kV.val p + 1 * (kX.val p + (-1) * kY.val p) = _
    rw [hU, hV, hX, hY]
    by_cases hp : p ∈ timeCut Ω T
    · simp only [indicator_of_mem hp, one_mul]
      dsimp only [σ]
      ring
    · simp [hp]
  have hG : g.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p => σ p.1 p.2.1 p.2.2)) := by
    change (timeCut Ω a)ᶜ.indicator g₀.val = _
    rw [hG₀]
  have hSInt : Integrable (fun p : Ω × SpaceTime => S p.1 p.2.1 p.2.2) (P.prod intensity) :=
    (hbi.sub hci).add (hdi.sub hei)
  have hμ : intensity.restrict (Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Ioc (0 : ℝ) T)).prod volume := intensity_restrict_interval le_rfl
  have hS (ω : Ω) (hω : Integrable (fun p : SpaceTime => S ω p.1 p.2) intensity) :
      IntervalIntegrable (R ω) volume 0 T := by
    have hi := hω.integrableOn (s := Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ))
    rw [IntegrableOn, hμ] at hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hi.integral_prod_left
  have hR₀ := hSInt.prod_right_ae.mono hS
  have hSource (ω : Ω) (hω : Integrable (fun p : SpaceTime => S ω p.1 p.2) intensity) {t : ℝ}
      (ht : t ∈ Icc (0 : ℝ) T) : IntervalIntegrable (R ω) volume 0 t :=
    (hS ω hω).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2)
  have hPair (t : ℝ) (ht : t ∈ Ioc 0 T) : ∀ᵐ ω ∂P, J t ω =
      ((∫ x, u ω t x) - ∫ x, v ω t x) + ((∫ x, w ω t x) - ∫ x, y ω t x) := by
    have hU := (U.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI hb hbi (hPosU t ht)).1
    have hV := (V.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI hc hci (hPosV t ht)).1
    have hX := (X.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI hd hdi (hPosX t ht)).1
    have hY := (Y.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI he hei (hPosY t ht)).1
    filter_upwards [hU.prod_right_ae, hV.prod_right_ae, hX.prod_right_ae, hY.prod_right_ae]
      with ω hu hv hw hy
    exact (integral_add (hu.sub hv) (hw.sub hy)).trans (congrArg₂ (· + ·) (integral_sub hu hv) (integral_sub hw hy))
  have hDrift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ᵐ ω ∂P, (∫ r in 0..t, R ω r) =
        ((∫ r in 0..t, ∫ x, b ω r x) - ∫ r in 0..t, ∫ x, c ω r x) +
          ((∫ r in 0..t, ∫ x, d ω r x) - ∫ r in 0..t, ∫ x, e ω r x) := by
    filter_upwards [hbi.prod_right_ae, hci.prod_right_ae, hdi.prod_right_ae, hei.prod_right_ae]
      with ω hu hv hw hy
    let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) t)
    have hμ : intensity.restrict (Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ)) = ν.prod volume :=
      intensity_restrict_interval le_rfl
    have hI {b' : Field Ω} (hi : Integrable (fun p : SpaceTime => b' ω p.1 p.2) intensity) :
        Integrable (fun p : SpaceTime => b' ω p.1 p.2) (ν.prod volume) :=
      hμ ▸ hi.integrableOn
    have hα := hI hu
    have hβ := hI hv
    have hγ := hI hw
    have hδ := hI hy
    simp only [intervalIntegral.integral_of_le ht.1]
    calc
      _ = ∫ r, ((∫ x, b ω r x) - ∫ x, c ω r x) +
              ((∫ x, d ω r x) - ∫ x, e ω r x) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hα.prod_right_ae, hβ.prod_right_ae, hγ.prod_right_ae, hδ.prod_right_ae]
          with r hr₁ hr₂ hr₃ hr₄
        exact (integral_add (hr₁.sub hr₂) (hr₃.sub hr₄)).trans
          (congrArg₂ (· + ·) (integral_sub hr₁ hr₂) (integral_sub hr₃ hr₄))
      _ = _ := (integral_add (hα.integral_prod_left.sub hβ.integral_prod_left)
          (hγ.integral_prod_left.sub hδ.integral_prod_left)).trans
          (congrArg₂ (· + ·) (integral_sub hα.integral_prod_left hβ.integral_prod_left)
            (integral_sub hγ.integral_prod_left hδ.integral_prod_left))
  have hAt₀ (t : ℝ) (ht : t ∈ Ioc 0 T) : ∀ᵐ ω ∂P,
      J t ω = W.walshProcess g₀ t ω + ∫ r in 0..t, R ω r := by
    filter_upwards [hPair t ht, hUeq t ht, hVeq t ht, hXeq t ht, hYeq t ht,
      W.walshProcess_add_scaled kU kV (-1) t, W.walshProcess_add_scaled kX kY (-1) t,
      W.walshProcess_add_scaled (kU.addScaled kV (-1)) (kX.addScaled kY (-1)) 1 t,
      hDrift t ⟨ht.1.le, ht.2⟩] with ω hp hu hv hw hy hg₁ hg₂ hg₃ hd
    change W.walshProcess g₀ t ω = _ at hg₃
    rw [hp, hg₃, hg₁, hg₂, hd]
    linarith only [hu, hv, hw, hy]
  refine ⟨g, hG, hR₀.mono (fun _ hi => hi.mono_set (by
    rw [uIcc_of_le haT, uIcc_of_le hT]
    exact Icc_subset_Icc_left ha.le)), ?_⟩
  intro t ht
  filter_upwards [hAt₀ a ⟨ha, haT⟩, hAt₀ t ⟨ha.trans_le ht.1, ht.2⟩,
    W.walshProcess_afterTime g₀ ht.1, hSInt.prod_right_ae] with ω hA hT hg hω
  have hInt := hSource ω hω ⟨ha.le.trans ht.1, ht.2⟩
  have h₁ := hSource ω hω ⟨ha.le, haT⟩
  have h₂ : IntervalIntegrable (R ω) volume a t := hInt.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le (ha.le.trans ht.1)]
    exact Icc_subset_Icc_left ha.le)
  have hSplit := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [hT, hA, hg]
  linarith

end SBM

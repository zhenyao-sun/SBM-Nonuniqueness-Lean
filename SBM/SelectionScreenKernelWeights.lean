import SBM.SelectionScreenKernelEnvelope
import SBM.SelectionScreenKernelIntegrals

open MeasureTheory Set
open scoped ENNReal

namespace SBM.SelectionScreenKernelWeights

open SBM SBM.SelectionTerminalScreenPairing SBM.SelectionScreenKernelEnvelope
open SBM.SelectionScreenKernelIntegrals

/-- The two estimates used from the physical semigroup at the screen
pole, expressed in coordinates centered at that pole. -/
structure ScreenKernelBounds (K : ℝ → ℝ → ℝ → ℝ → ℝ) (q ell C : ℝ) : Prop where
  free : ∀ {v s : ℝ}, 0 ≤ v → v < s → ∀ y x,
    0 ≤ K v s y x ∧ K v s y x ≤ heatKernel (s-v) (x-y)
  early : ∀ {v s : ℝ}, 0 < s → 0 ≤ v → v ≤ s/2 → ∀ y x,
    K v s y x ≤ C * s^(-(1/2 : ℝ)) * min 1 (((v+(q⁻¹)^2+y^2)/s)^ell)

private theorem negative_power_compare {A D p : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hp : 0 ≤ p) (h : D ≤ 2*A) :
    A^(-p) ≤ 2^p * D^(-p) := by
  have hi := Real.rpow_le_rpow_of_nonpos hD h (neg_nonpos.mpr hp)
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hA.le,
    Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))] at hi
  have h₂ : 0 < (2 : ℝ)^p := by positivity
  exact (div_le_iff₀ h₂).mp (by simpa only [div_eq_mul_inv, mul_comm] using hi) |>.trans_eq (by ring)

private theorem weight_compare {a s v ζ : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hζ : 0 ≤ ζ) (x : ℝ) (h : a+s+x^2 ≤ 2*(a+v+x^2)) :
    screenWeight a v ζ 0 x ≤ 2^(1+ζ) * screenWeight a s ζ 0 x := by
  simp only [screenWeight, sub_zero]
  calc
    _ ≤ a^ζ * (2^(1+ζ) * (a+s+x^2)^(-(1+ζ))) :=
      mul_le_mul_of_nonneg_left (negative_power_compare (by positivity) (by positivity)
        (by positivity) h) (Real.rpow_nonneg ha.le _)
    _ = _ := by ring

private theorem weight_nonneg (a s ζ x : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    0 ≤ screenWeight a s ζ 0 x := by
  dsimp [screenWeight]
  exact mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg (by positivity) _)

private theorem screenWeight_le_inv {a v ζ : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hζ : 0 ≤ ζ) (y : ℝ) : screenWeight a v ζ 0 y ≤ (a+v+y^2)⁻¹ := by
  let D := a+v+y^2
  have hd : 0 < D := by dsimp [D]; positivity
  have hda : a ≤ D := by dsimp [D]; linarith [sq_nonneg y]
  have he : screenWeight a v ζ 0 y = (a^ζ / D^ζ) * D⁻¹ := by
    unfold screenWeight
    rw [sub_zero]
    change a^ζ * D^(-(1+ζ)) = _
    rw [Real.rpow_neg hd.le, Real.rpow_add hd, Real.rpow_one, mul_inv_rev, div_eq_mul_inv]
    ring
  rw [he]
  apply mul_le_of_le_one_left (by positivity)
  exact (div_le_one (Real.rpow_pos_of_pos hd _)).mpr (Real.rpow_le_rpow ha.le hda hζ)

private theorem free_weight_bound {a s v ζ L : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hvs : v < s)
    (hHeat : ∀ {A t : ℝ}, 0 < A → 0 < t → t ≤ A → ∀ x y : ℝ,
      heatKernel t (x-y) * ((A+y^2)^(1+ζ))⁻¹ ≤
        (L * ((A+x^2)^(1+ζ))⁻¹) * heatKernel (2*t) (x-y)) (x y : ℝ) :
    heatKernel (s-v) (x-y) * screenWeight a s ζ 0 y ≤
      (L * screenWeight a s ζ 0 x) * heatKernel (2*(s-v)) (x-y) := by
  have hs : 0 < s := hv.trans_lt hvs
  have h := mul_le_mul_of_nonneg_left
    (hHeat (A := a+s) (t := s-v) (by positivity) (by linarith) (by linarith) x y)
    (Real.rpow_nonneg ha.le ζ)
  simp only [screenWeight, sub_zero, Real.rpow_neg
    (show 0 ≤ a+s+y^2 by positivity), Real.rpow_neg (show 0 ≤ a+s+x^2 by positivity)]
  convert h using 1 <;> ring

private theorem lintegral_const_heat {t P : ℝ} (ht : 0 < t) (hP : 0 ≤ P) (x : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (P*heatKernel t (x-y))) = ENNReal.ofReal P := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatKernel_sub ht x).const_mul P)
    (ae_of_all _ (fun y => mul_nonneg hP (heatKernel_nonneg _ _))),
    integral_const_mul, integral_heatKernel_sub ht x, mul_one]

private theorem exterior_geometry {s a v y : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (h : s ≤ a ∨ s/2 ≤ v ∨ s ≤ y^2) :
    a+s+y^2 ≤ 2*(a+v+y^2) ∧ s/2 ≤ a+v+y^2 := by
  rcases h with h | h | h <;> constructor <;> nlinarith only [h, ha, hv, sq_nonneg y]

private theorem central_constant_nonneg {C ell η : ℝ} (hC : 0 < C) :
    0 ≤ C^(η/ell) * (Real.pi^(-(1/2 : ℝ)))^(1-η/ell) *
      Real.exp ((1-η/ell)/2) * (2+4/(((1-η/ell)/2)/2)^2) := by positivity

/-- The linear screened estimate, from the free heat bound and the
global short-start spectral bound. The constants are independent of
the killing strength, screen scale, time and terminal center. -/
theorem linear_screen_weight {ell ζ C : ℝ} (hζ : 0 ≤ ζ) (hell : ell < 1)
    (hgap : 1/2+ζ < ell) (hC : 0 < C) :
    ∃ L > (0 : ℝ), ∀ {K q a s}, ScreenKernelBounds K q ell C →
      0 < a → (q⁻¹)^2 ≤ a → 0 < s → ∀ x : ℝ,
      (∫⁻ y : ℝ, ENNReal.ofReal (K 0 s y x * screenWeight a 0 ζ 0 y)) ≤
        ENNReal.ofReal (L*screenWeight a s ζ 0 x) := by
  let p := 1+ζ
  let η := (1/2+ζ+ell)/2
  let b := (1-η/ell)/2
  let B := C^(η/ell) * (Real.pi^(-(1/2 : ℝ)))^(1-η/ell) *
    Real.exp b * (2+4/(b/2)^2)
  let r := η-p
  have hη : 0 < η := by dsimp [η]; linarith
  have hηell : η < ell := by dsimp [η]; linarith
  have hζ' : ζ ≤ 1 := by linarith
  have hr : -(1/2 : ℝ) < r := by dsimp [r,p,η]; linarith
  have hr₀ : r ≤ 0 := by dsimp [r,p,η]; linarith
  have hB : 0 ≤ B := central_constant_nonneg hC
  obtain ⟨F,hF,hHeat⟩ := heatKernel_mul_inversePolynomial_le (p := 1+ζ) (by positivity)
  have hrpos : 0 < 2*r+1 := by linarith
  refine ⟨1+2^p*F+2^p*B*(2/(2*r+1)), by positivity, ?_⟩
  intro K q a s hK ha hqa hs x
  let U := screenWeight a s ζ 0 x
  let J := Icc (-Real.sqrt s) (Real.sqrt s)
  let E := 2^p*F*U
  let G := 2^p*B*U*s^(-(r+1/2))
  have hU : 0 ≤ U := weight_nonneg _ _ _ _ ha.le hs.le
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hmono (y : ℝ) :
      ENNReal.ofReal (K 0 s y x * screenWeight a 0 ζ 0 y) ≤
        ENNReal.ofReal (E*heatKernel (2*s) (x-y)) +
        J.indicator (fun y => ENNReal.ofReal (G*(a+y^2)^r)) y := by
    have hg := hK.free le_rfl hs y x
    by_cases he : s ≤ a ∨ s ≤ y^2
    · have hb := weight_compare ha le_rfl hs.le hζ y
        (by rcases he with h | h <;> nlinarith only [h, ha, sq_nonneg y])
      have hfree := free_weight_bound ha le_rfl hs hHeat x y
      have hfin : K 0 s y x * screenWeight a 0 ζ 0 y ≤ E*heatKernel (2*s) (x-y) := by
        rw [sub_zero] at hg hfree
        calc
          _ ≤ heatKernel s (x-y) * (2^p * screenWeight a s ζ 0 y) :=
            mul_le_mul hg.2 hb (weight_nonneg _ _ _ _ ha.le le_rfl) (heatKernel_nonneg _ _)
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left hfree (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) p)
            convert h using 1 <;> (dsimp [E,U,p]; ring)
      exact (ENNReal.ofReal_le_ofReal hfin).trans le_self_add
    · have hsa : a ≤ s := le_of_lt (lt_of_not_ge (fun h => he (Or.inl h)))
      have hy : y^2 ≤ s := le_of_lt (lt_of_not_ge (fun h => he (Or.inr h)))
      have hyJ : y ∈ J := abs_le.mp (Real.abs_le_sqrt hy)
      have hcent := early_central_kernel_le hs le_rfl (by positivity : 0 ≤ s/2) ha hqa hy
        hη hηell hζ' hC hg.1 hg.2 (hK.early hs le_rfl (by positivity) y x)
      have hbase := negative_power_compare (A := s+x^2) (D := a+s+x^2) (p := p)
        (by positivity) (by positivity) (by positivity) (by nlinarith only [hsa,sq_nonneg x])
      have hf : K 0 s y x * screenWeight a 0 ζ 0 y ≤ G*(a+y^2)^r := by
        have hpC : ζ+1/2-η = -(r+1/2) := by dsimp [r,p]; ring
        have hcentral : K 0 s y x ≤ B * s^(-(r+1/2)) * (s+x^2)^(-p) * (a+y^2)^η := by
          simpa only [B,b,p,hpC,add_zero] using hcent
        have h := mul_le_mul_of_nonneg_right hcentral (weight_nonneg a 0 ζ y ha.le le_rfl)
        calc
          _ ≤ (2^p*B* s^(-(r+1/2)) * (a+s+x^2)^(-p) * (a+y^2)^η) *
              screenWeight a 0 ζ 0 y := by
            apply h.trans
            apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _ _ _ ha.le le_rfl)
            have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase
              (show 0 ≤ B*s^(-(r+1/2)) by positivity)) (Real.rpow_nonneg (show 0 ≤ a+y^2 by positivity) η)
            convert h' using 1; ring
          _ = _ := by
            simp only [G,U,screenWeight,sub_zero,add_zero]
            rw [show r = η+(-p) by dsimp [r]; ring, Real.rpow_add (by positivity : 0 < a+y^2)]
            dsimp [p]
            ring
      rw [indicator_of_mem hyJ]
      exact (ENNReal.ofReal_le_ofReal hf).trans le_add_self
  have hJ : MeasurableSet J := measurableSet_Icc
  calc
    _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (E*heatKernel (2*s) (x-y)) +
        J.indicator (fun y => ENNReal.ofReal (G*(a+y^2)^r)) y := lintegral_mono hmono
    _ ≤ ENNReal.ofReal E + ENNReal.ofReal (G*(2/(2*r+1)*s^(r+1/2))) := by
      rw [lintegral_add_left (by exact (measurable_const.mul ((continuous_heatKernel (by positivity)).measurable.comp
        (measurable_const.sub measurable_id))).ennreal_ofReal), lintegral_const_heat (by positivity) hE x,
        lintegral_indicator hJ]
      apply add_le_add_left
      simp_rw [ENNReal.ofReal_mul hG]
      rw [lintegral_const_mul _ (by exact ((measurable_const.add (measurable_id.pow_const 2)).pow_const r).ennreal_ofReal)]
      exact mul_le_mul' le_rfl (central_linear_mass hs ha hr hr₀)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add hE (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hc : s^(-(r+1/2))*s^(r+1/2) = 1 := by
        rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
      have hval : G*(2/(2*r+1)*s^(r+1/2)) = (2^p*B*(2/(2*r+1)))*U := by
        calc
          _ = (2^p*B*(2/(2*r+1)))*U * (s^(-(r+1/2))*s^(r+1/2)) := by dsimp [G]; ring
          _ = _ := by rw [hc, mul_one]
      rw [hval]
      dsimp [E]
      linarith


/-- The quadratic screen estimate uses early-time spectral gain and
unit-mass free heat on the complement. It holds with one constant
at all strengths, admissible scales, times and terminal centers. -/
theorem quadratic_screen_weight {ell ζ C : ℝ} (hζ : 0 ≤ ζ) (hell : ell < 1)
    (hgap : 1/2+ζ < ell) (hC : 0 < C) :
    ∃ L > (0 : ℝ), ∀ {K q a s}, ScreenKernelBounds K q ell C →
      0 < a → (q⁻¹)^2 ≤ a → 0 < s → ∀ x : ℝ,
      (∫⁻ v in Ioo 0 s, ∫⁻ y, ENNReal.ofReal (K v s y x * screenWeight a v ζ 0 y^2)) ≤
        ENNReal.ofReal (L*screenWeight a s ζ 0 x) := by
  let p := 1+ζ
  let η := (1/2+ζ+ell)/2
  let b := (1-η/ell)/2
  let B := C^(η/ell) * (Real.pi^(-(1/2 : ℝ)))^(1-η/ell) *
    Real.exp b * (2+4/(b/2)^2)
  let r := η-p
  have hη : 0 < η := by dsimp [η]; linarith
  have hηell : η < ell := by dsimp [η]; linarith
  have hζ' : ζ ≤ 1 := by linarith
  have hr : -(1/2 : ℝ) < r := by dsimp [r,p,η]; linarith
  have hr₀ : r ≤ 0 := by dsimp [r,p,η]; linarith
  have hB : 0 ≤ B := central_constant_nonneg hC
  obtain ⟨F,hF,hHeat⟩ := heatKernel_mul_inversePolynomial_le (p := 1+ζ) (by positivity)
  have hrpos : 0 < r+1/2 := by linarith
  refine ⟨1+2*(2^p*F)+2^p*B*Real.pi/(r+1/2), by positivity, ?_⟩
  intro K q a s hK ha hqa hs x
  let U := screenWeight a s ζ 0 x
  let J := Ioo 0 (s/2)
  let E := (2/s)*(2^p*F)*U
  let G := 2^p*B*U*s^(-(r+1/2))
  have hU : 0 ≤ U := weight_nonneg _ _ _ _ ha.le hs.le
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hpoint (v : ℝ) (hv : v ∈ Ioo 0 s) (y : ℝ) :
      ENNReal.ofReal (K v s y x * screenWeight a v ζ 0 y^2) ≤
        ENNReal.ofReal (E*heatKernel (2*(s-v)) (x-y)) +
        J.indicator (fun v => ENNReal.ofReal (G*(a+v+y^2)^(r-1))) v := by
    have hW := weight_nonneg a v ζ y ha.le hv.1.le
    have hg := hK.free hv.1.le hv.2 y x
    by_cases he : s ≤ a ∨ s/2 ≤ v ∨ s ≤ y^2
    · obtain ⟨hgeom,hsize⟩ := exterior_geometry ha hv.1.le he
      have hW' := weight_compare ha hv.1.le hs.le hζ y hgeom
      have hrec : (a+v+y^2)⁻¹ ≤ 2/s := by
        have h := (inv_le_inv₀ (by linarith [hv.1,sq_nonneg y] : 0 < a+v+y^2) (by positivity : 0 < s/2)).mpr hsize
        rwa [inv_div] at h
      have hW2 : screenWeight a v ζ 0 y ^ 2 ≤ (2/s)*(2^p*screenWeight a s ζ 0 y) := by
        rw [sq]
        exact mul_le_mul ((screenWeight_le_inv ha hv.1.le hζ y).trans hrec) hW' hW (by positivity)
      have hfin : K v s y x * screenWeight a v ζ 0 y^2 ≤ E*heatKernel (2*(s-v)) (x-y) := by
        calc
          _ ≤ heatKernel (s-v) (x-y) * ((2/s)*(2^p*screenWeight a s ζ 0 y)) :=
            mul_le_mul hg.2 hW2 (sq_nonneg _) (heatKernel_nonneg _ _)
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left (free_weight_bound ha hv.1.le hv.2 hHeat x y)
              (show 0 ≤ (2/s)*2^p by positivity)
            convert h using 1 <;> (dsimp [E,U]; ring)
      exact (ENNReal.ofReal_le_ofReal hfin).trans le_self_add
    · have hsa : a ≤ s := le_of_lt (lt_of_not_ge (fun h => he (Or.inl h)))
      have hvJ : v ∈ J := ⟨hv.1, lt_of_not_ge fun h => he (Or.inr (Or.inl h))⟩
      have hy : y^2 ≤ s := le_of_lt (lt_of_not_ge (fun h => he (Or.inr (Or.inr h))))
      have hcent := early_central_kernel_le hs hv.1.le hvJ.2.le ha hqa hy
        hη hηell hζ' hC hg.1 hg.2 (hK.early hs hv.1.le hvJ.2.le y x)
      have hbase := negative_power_compare (A := s+x^2) (D := a+s+x^2) (p := p)
        (by positivity) (by positivity) (by positivity) (by nlinarith only [hsa,sq_nonneg x])
      have hf : K v s y x * screenWeight a v ζ 0 y^2 ≤ G*(a+v+y^2)^(r-1) := by
        let A := a+v+y^2
        have hA : 0 < A := by dsimp [A]; linarith [hv.1,sq_nonneg y]
        have hpC : ζ+1/2-η = -(r+1/2) := by dsimp [r,p]; ring
        have hcentral : K v s y x ≤ B*s^(-(r+1/2))*(s+x^2)^(-p)*A^η := by
          simpa only [B,b,p,hpC,A] using hcent
        have hK' : K v s y x ≤ 2^p*B*s^(-(r+1/2))*(a+s+x^2)^(-p)*A^η := by
          refine hcentral.trans ?_
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase
            (show 0 ≤ B*s^(-(r+1/2)) by positivity)) (Real.rpow_nonneg hA.le η)
          convert h using 1; ring
        have hC' : 0 ≤ 2^p*B*s^(-(r+1/2))*(a+s+x^2)^(-p)*A^η := by positivity
        have hW2 : screenWeight a v ζ 0 y^2 ≤ a^ζ * A^(-p) * A⁻¹ := by
          rw [sq]
          have h := mul_le_mul_of_nonneg_left (screenWeight_le_inv ha hv.1.le hζ y) hW
          simpa only [screenWeight,p,A,sub_zero] using h
        refine (mul_le_mul hK' hW2 (sq_nonneg _) hC').trans_eq ?_
        change _ = G*A^(r-1)
        rw [show r-1 = η+(-p)+(-1) by dsimp [r]; ring, Real.rpow_add hA,
          Real.rpow_add hA, Real.rpow_neg_one]
        simp only [G,U,screenWeight,sub_zero,p]
        ring
      rw [indicator_of_mem hvJ]
      exact (ENNReal.ofReal_le_ofReal hf).trans le_add_self
  have hyBound (v : ℝ) (hv : v ∈ Ioo 0 s) :
      (∫⁻ y, ENNReal.ofReal (K v s y x * screenWeight a v ζ 0 y^2)) ≤
        ENNReal.ofReal E + J.indicator (fun v => ENNReal.ofReal ((G*Real.pi)*(a+v)^(r-1/2))) v := by
    have ht : 0 < 2*(s-v) := by linarith [hv.2]
    have hM : Measurable (fun y : ℝ => ENNReal.ofReal (E*heatKernel (2*(s-v)) (x-y))) :=
      (measurable_const.mul ((continuous_heatKernel ht).measurable.comp
        (measurable_const.sub measurable_id))).ennreal_ofReal
    refine (lintegral_mono (hpoint v hv)).trans ?_
    rw [lintegral_add_left hM, lintegral_const_heat ht hE x]
    apply add_le_add_left
    by_cases hvJ : v ∈ J
    · simp only [indicator_of_mem hvJ, ENNReal.ofReal_mul hG, mul_assoc]
      rw [lintegral_const_mul _ (by exact ((measurable_const.add (measurable_id.pow_const 2)).pow_const
        (r-1)).ennreal_ofReal)]
      exact mul_le_mul' le_rfl (quadratic_spatial_mass (show 0 < a+v by linarith [hv.1]) hr₀)
    · simp [indicator_of_notMem hvJ]
  have hsub : J ∩ Ioo 0 s = J := inter_eq_left.mpr (fun v hv => ⟨hv.1, by linarith [hv.2]⟩)
  calc
    _ ≤ ∫⁻ v in Ioo 0 s, ENNReal.ofReal E +
        J.indicator (fun v => ENNReal.ofReal ((G*Real.pi)*(a+v)^(r-1/2))) v :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hyBound)
    _ ≤ ENNReal.ofReal (E*s) + ENNReal.ofReal (G*Real.pi*(s^(r+1/2)/(r+1/2))) := by
      rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        sub_zero, ← ENNReal.ofReal_mul hE]
      apply add_le_add_left
      rw [lintegral_indicator (show MeasurableSet J from measurableSet_Ioo),
        Measure.restrict_restrict (show MeasurableSet J from measurableSet_Ioo), hsub]
      simp_rw [ENNReal.ofReal_mul (mul_nonneg hG Real.pi_pos.le)]
      rw [lintegral_const_mul _ (by
        exact ((measurable_const.add measurable_id).pow_const (r-1/2)).ennreal_ofReal)]
      exact mul_le_mul' le_rfl (early_time_mass ha hs hr hr₀)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hc : s^(-(r+1/2))*s^(r+1/2) = 1 := by
        rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
      have hval : G*Real.pi*(s^(r+1/2)/(r+1/2)) = (2^p*B*Real.pi/(r+1/2))*U := by
        calc
          _ = (2^p*B*Real.pi/(r+1/2))*U * (s^(-(r+1/2))*s^(r+1/2)) := by dsimp [G]; ring
          _ = _ := by rw [hc, mul_one]
      have hvol : E*s = (2*(2^p*F))*U := by dsimp [E]; field_simp
      rw [hval,hvol]
      linarith

end SBM.SelectionScreenKernelWeights

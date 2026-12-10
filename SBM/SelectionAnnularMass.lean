import SBM.SelectionAnnularHeat
import SBM.SelectionLaterResponseBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Exponential

open MeasureTheory Set

namespace SBM.SelectionAnnularMass

open SBM SelectionAnnularHeat SelectionScreenedVariance

/-- Cauchy–Schwarz on the space-probability product measure. The
restricted normalized gap enters only through its mean mass. -/
theorem stopped_drift_on_set_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {D ρ F : A → ℝ} (hD : Integrable D μ) (hρ : Integrable ρ μ)
    (hD₀ : ∀ᵐ p ∂μ, 0 ≤ D p) (hρ₀ : ∀ᵐ p ∂μ, 0 ≤ ρ p)
    {B : Set A} {K : ℝ} (hK : 0 ≤ K)
    (hF : AEStronglyMeasurable F (μ.restrict B))
    (hbound : ∀ᵐ p ∂μ.restrict B, |F p| ≤ K * (Real.sqrt (D p) * Real.sqrt (ρ p))) :
    Integrable F (μ.restrict B) ∧
      (∫ p in B, |F p| ∂μ) ≤ K * (Real.sqrt (∫ p, D p ∂μ) *
        Real.sqrt (∫ p in B, ρ p ∂μ)) := by
  let ν := μ.restrict B
  have hD' : ∀ᵐ p ∂ν, 0 ≤ D p := ae_mono (Measure.restrict_le_self (s := B)) hD₀
  have hρ' : ∀ᵐ p ∂ν, 0 ≤ ρ p := ae_mono (Measure.restrict_le_self (s := B)) hρ₀
  have hsqD : (fun p => Real.sqrt (D p) ^ 2) =ᵐ[ν] D :=
    hD'.mono fun _ hp => Real.sq_sqrt hp
  have hsqρ : (fun p => Real.sqrt (ρ p) ^ 2) =ᵐ[ν] ρ :=
    hρ'.mono fun _ hp => Real.sq_sqrt hp
  have hDM : MemLp (fun p => Real.sqrt (D p)) 2 ν :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hD.integrableOn.aestronglyMeasurable)).2 (hD.integrableOn.congr hsqD.symm)
  have hρM : MemLp (fun p => Real.sqrt (ρ p)) 2 ν :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hρ.integrableOn.aestronglyMeasurable)).2 (hρ.integrableOn.congr hsqρ.symm)
  have henv := (hDM.integrable_mul hρM).const_mul K
  refine ⟨henv.mono' hF (by simpa only [Real.norm_eq_abs] using hbound), ?_⟩
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (ae_of_all ν fun p => Real.sqrt_nonneg (D p))
    (ae_of_all ν fun p => Real.sqrt_nonneg (ρ p)) (by simpa using hDM) (by simpa using hρM)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at hcs
  rw [integral_congr_ae hsqD, integral_congr_ae hsqρ] at hcs
  calc
    _ ≤ ∫ p, K * (Real.sqrt (D p) * Real.sqrt (ρ p)) ∂ν :=
      integral_mono_of_nonneg (ae_of_all ν fun p => abs_nonneg (F p)) henv hbound
    _ ≤ _ := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (hcs.trans ?_) hK
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (setIntegral_le_integral hD hD₀)) (Real.sqrt_nonneg _)

/-- The two bracket bounds and the pre-stop lower bound imply the
pointwise envelope for the additional drift. -/
theorem stopped_drift_pointwise {D Z k g M q : ℝ}
    (hZ : 0 ≤ Z) (hq : 0 < q) (hM : q ≤ M)
    (hk : k ^ 2 ≤ 2 * D) (hg : g ^ 2 ≤ Z) :
    |k * g / M| ≤ (Real.sqrt 2 / Real.sqrt q) * (Real.sqrt D * Real.sqrt (Z / M)) := by
  have hM₀ := hq.trans_le hM
  have hk' := Real.sqrt_le_sqrt hk
  have hg' := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))] at hk'
  rw [Real.sqrt_sq_eq_abs] at hg'
  have hcoef : (Real.sqrt M)⁻¹ ≤ (Real.sqrt q)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt hM)
  rw [abs_div, abs_mul, abs_of_pos hM₀, Real.sqrt_div hZ, div_eq_mul_inv _ (Real.sqrt q),
    div_eq_mul_inv _ (Real.sqrt M)]
  calc
    _ ≤ (Real.sqrt 2 * Real.sqrt D * Real.sqrt Z) / M :=
      div_le_div_of_nonneg_right (mul_le_mul hk' hg' (abs_nonneg _) (by positivity)) hM₀.le
    _ = Real.sqrt 2 * (Real.sqrt D * (Real.sqrt Z * (Real.sqrt M)⁻¹)) * (Real.sqrt M)⁻¹ := by
      rw [div_eq_mul_inv, show M⁻¹ = (Real.sqrt M)⁻¹ * (Real.sqrt M)⁻¹ by
        rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt hM₀.le]]
      ring
    _ ≤ _ := by
      rw [show Real.sqrt 2 * (Real.sqrt q)⁻¹ *
        (Real.sqrt D * (Real.sqrt Z * (Real.sqrt M)⁻¹)) =
        Real.sqrt 2 * (Real.sqrt D * (Real.sqrt Z * (Real.sqrt M)⁻¹)) * (Real.sqrt q)⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left hcoef (by positivity)

/-- The integrable shifted power used for both the stopped drift time
weight and the interior annular term. -/
theorem integral_shifted_power_le {m t p : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hp : -1 < p) :
    (∫ v in Ioc 0 t, (m + v) ^ p) ≤ (m + t) ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_add_left (fun v : ℝ => v ^ p) m,
    integral_rpow (Or.inl hp), add_zero]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hm.le _)) (by linarith)

/-- A quantitative polynomial domination of the Gaussian error at the moving radius. -/
theorem exponential_le_moving_power {a γ p h : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hh₁ : h ≤ 1) (n : ℕ) (hn : p ≤ γ * n) :
    Real.exp (-a * h ^ (-γ)) ≤ ((n.factorial : ℝ) / a ^ n) * h ^ p := by
  let x := a * h ^ (-γ)
  have hx : 0 < x := mul_pos ha (Real.rpow_pos_of_pos hh _)
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp := Real.pow_div_factorial_le_exp x hx.le n
  rw [neg_mul, Real.exp_neg]
  calc
    _ ≤ (x ^ n / n.factorial)⁻¹ := inv_anti₀ (div_pos (pow_pos hx _) hfac) hexp
    _ = ((n.factorial : ℝ) / a ^ n) * h ^ (γ * n) := by
      dsimp [x]
      rw [mul_pow, ← Real.rpow_mul_natCast hh.le,
        show -γ * (n : ℝ) = -(γ * n) by ring, Real.rpow_neg hh.le]
      field_simp [ha.ne', (Real.rpow_pos_of_pos hh (γ * n)).ne', hfac.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh₁ hn)
      (by positivity)

/-- A source or drift measure can be split into a region where the
test is bounded by one and a region with the Gaussian bound. -/
theorem localized_integral_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {S ψ : A → ℝ} (hS : Integrable S μ) (hS₀ : ∀ᵐ x ∂μ, 0 ≤ S x)
    {B : Set A} (hB : MeasurableSet B) {e : ℝ} (he : 0 ≤ e)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hψ₁ : ∀ x, ψ x ≤ 1)
    (hψB : ∀ x ∉ B, ψ x ≤ e) :
    (∫ x, S x * ψ x ∂μ) ≤ (∫ x in B, S x ∂μ) + e * ∫ x, S x ∂μ := by
  rw [← integral_indicator hB, ← integral_const_mul,
    ← integral_add (hS.indicator hB) (hS.const_mul e)]
  refine integral_mono_of_nonneg (hS₀.mp (hψ₀.mono fun _ hp hs => mul_nonneg hs hp))
    ((hS.indicator hB).add (hS.const_mul e)) ?_
  filter_upwards [hS₀] with x hx
  by_cases hb : x ∈ B
  · simp only [indicator_of_mem hb]
    exact (mul_le_of_le_one_right hx (hψ₁ x)).trans
      (le_add_of_nonneg_right (mul_nonneg he hx))
  · simpa only [indicator_of_notMem hb, zero_add, mul_comm e] using
      mul_le_mul_of_nonneg_left (hψB x hb) hx

/-- The annular source contribution uses the local budget at radius
four and a Gaussian error times the total stopped source budget. -/
theorem annular_source_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {S : A → ℝ} (hS : Integrable S μ) (hS₀ : ∀ᵐ x ∂μ, 0 ≤ S x)
    {y lag : A → ℝ} (hy : Measurable y) {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hf₁ : ∀ z, f z ≤ 1)
    {r h : ℝ} (hr : 0 < r) (hlag : ∀ x, lag x ≤ h)
    (hs : ∀ z, f z ≠ 0 → 3 * r / 4 ≤ |z| ∧ |z| ≤ 3 * r) :
    (∫ x, S x * heatFlow f (lag x) (y x) ∂μ) ≤
      (∫ x in {x | |y x| ≤ 4 * r}, S x ∂μ) +
        (Real.sqrt 2 * Real.exp (-(r ^ 2) / (64 * h))) * ∫ x, S x ∂μ := by
  refine localized_integral_le hS hS₀ (measurableSet_le hy.abs measurable_const)
    (by positivity) (ae_of_all _ fun x => heatFlow_nonneg_of_nonneg hf₀ _ _) ?_ ?_
  · intro x
    by_cases hv : 0 < lag x
    · exact heatFlow_le_of_nonneg_of_le hf hf₀ hf₁ hv _
    · simpa only [heatFlow, if_neg hv] using hf₁ (y x)
  · intro x hx
    exact annular_heat_le hf₀ hf₁ hr (hlag x) hs (Or.inr (lt_of_not_ge hx))

/-- The product-measure estimate for the annular drift after convolution.
The full normalized gap mass is at most one and its mass outside half
the annular radius is estimated under the same product law. -/
theorem annular_drift_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {D ρ F ψ : A → ℝ} (hD : Integrable D μ) (hρ : Integrable ρ μ)
    (hD₀ : ∀ᵐ p ∂μ, 0 ≤ D p) (hρ₀ : ∀ᵐ p ∂μ, 0 ≤ ρ p)
    (hF : AEStronglyMeasurable F μ)
    {K L B₀ e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e)
    (hbound : ∀ᵐ p ∂μ, |F p| ≤ K * (Real.sqrt (D p) * Real.sqrt (ρ p)))
    (hDmass : (∫ p, D p ∂μ) ≤ L) (hρmass : (∫ p, ρ p ∂μ) ≤ 1)
    {B : Set A} (hB : MeasurableSet B) (hTail : (∫ p in B, ρ p ∂μ) ≤ B₀)
    (hψ₀ : ∀ᵐ p ∂μ, 0 ≤ ψ p) (hψ₁ : ∀ p, ψ p ≤ 1)
    (hψB : ∀ p ∉ B, ψ p ≤ e) :
    (∫ p, |F p| * ψ p ∂μ) ≤ K * Real.sqrt L * (Real.sqrt B₀ + e) := by
  have hFarea := stopped_drift_on_set_le hD hρ hD₀ hρ₀ (B := B) hK
    (hF.mono_measure Measure.restrict_le_self) (ae_mono Measure.restrict_le_self hbound)
  have hFall := stopped_drift_on_set_le hD hρ hD₀ hρ₀ (B := univ) hK
    (by simpa only [Measure.restrict_univ] using hF)
    (by simpa only [Measure.restrict_univ] using hbound)
  simp only [Measure.restrict_univ] at hFall
  have hfull : (∫ p, |F p| ∂μ) ≤ K * Real.sqrt L := by
    refine hFall.2.trans (mul_le_mul_of_nonneg_left ?_ hK)
    simpa only [Real.sqrt_one, mul_one] using
      mul_le_mul (Real.sqrt_le_sqrt hDmass) (Real.sqrt_le_sqrt hρmass)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg L)
  have htail : (∫ p in B, |F p| ∂μ) ≤ K * Real.sqrt L * Real.sqrt B₀ := by
    rw [mul_assoc]
    exact hFarea.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hDmass) (Real.sqrt_le_sqrt hTail)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg L)) hK)
  refine (localized_integral_le hFall.1.abs (ae_of_all _ fun _ => abs_nonneg _)
    hB he hψ₀ hψ₁ hψB).trans ?_
  calc
    _ ≤ K * Real.sqrt L * Real.sqrt B₀ + e * (K * Real.sqrt L) :=
      add_le_add htail (mul_le_mul_of_nonneg_left hfull he)
    _ = _ := by ring

/-- Combine the stopped backward inequality, the local source budget,
and the integrated drift bound. This is uniform over the finite
observation window and retains the archive's exponent. -/
theorem annulus_of_stopped_backward {m t θ β κ a L A R source : ℝ} {F : ℝ → ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hh : m + t ≤ 1)
    (hκ : κ < 1) (ha : 0 < a) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hF₀ : ∀ v ∈ Ioc 0 t, 0 ≤ F v)
    (hF : ∀ v ∈ Ioc 0 t,
      F v ≤ A * Real.exp (-a * (m + t) ^ (2 * θ - 1)) * (m + v) ^ (-(1 + κ) / 2))
    (hS : source ≤ L * (m + t) ^ (θ * β) +
      L * Real.exp (-a * (m + t) ^ (2 * θ - 1)))
    (hback : R ≤ source + ∫ v in Ioc 0 t, F v) (n : ℕ)
    (hn : θ * β ≤ (1 - 2 * θ) * n) :
    R ≤ (L + (L + A / ((1 - κ) / 2)) * ((n.factorial : ℝ) / a ^ n)) *
      (m + t) ^ (θ * β) := by
  let h := m + t
  let e := Real.exp (-a * h ^ (2 * θ - 1))
  let p := -(1 + κ) / 2
  have hp : -1 < p := by dsimp [p]; linarith
  have hh₀ : 0 < h := by dsimp [h]; linarith
  have hpInt : IntegrableOn (fun v : ℝ => (m + v) ^ p) (Ioc 0 t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [uIcc_of_le ht] at hv
    exact ((Real.continuousAt_rpow_const (m + v) p (Or.inl (by linarith [hv.1]))).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hb : (∫ v in Ioc 0 t, F v) ≤ A * e / ((1 - κ) / 2) := by
    calc
      _ ≤ ∫ v in Ioc 0 t, (A * e) * (m + v) ^ p :=
        integral_mono_of_nonneg ((ae_restrict_mem measurableSet_Ioc).mono hF₀)
          (hpInt.const_mul _) ((ae_restrict_mem measurableSet_Ioc).mono hF)
      _ ≤ A * e * (h ^ (p + 1) / (p + 1)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_shifted_power_le hm ht hp)
          (mul_nonneg hA (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [show (1 - κ) / 2 = p + 1 by dsimp [p]; ring,
          show A * e / (p + 1) = (A * e) * (1 / (p + 1)) by ring]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (Real.exp_pos _).le)
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_one hh₀.le hh (by linarith)) (by linarith)
  have he : e ≤ ((n.factorial : ℝ) / a ^ n) * h ^ (θ * β) := by
    dsimp [e]
    rw [show 2 * θ - 1 = -(1 - 2 * θ) by ring]
    exact exponential_le_moving_power ha hh₀ hh n hn
  calc
    _ ≤ L * h ^ (θ * β) + (L + A / ((1 - κ) / 2)) * e := by
      have hsum := add_le_add hS hb
      exact hback.trans (hsum.trans_eq (by dsimp [h, e]; ring))
    _ ≤ _ := by
      have hc : 0 ≤ L + A / ((1 - κ) / 2) :=
        add_nonneg hL (div_nonneg hA (by linarith))
      exact (add_le_add_left (mul_le_mul_of_nonneg_left he hc) _).trans_eq (by ring)

/-- The actual heat-weighted drift bound at one time. The single
heat-transport identity is for the normalized gap's closed tail.
This bounds the open tail required by the annulus decomposition. -/
theorem annular_heat_drift_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {D ρ F : A → ℝ} (hD : Integrable D μ) (hρ : Integrable ρ μ)
    (hD₀ : ∀ᵐ p ∂μ, 0 ≤ D p) (hρ₀ : ∀ᵐ p ∂μ, 0 ≤ ρ p)
    (hF : AEStronglyMeasurable F μ)
    {K L : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ᵐ p ∂μ, |F p| ≤ K * (Real.sqrt (D p) * Real.sqrt (ρ p)))
    (hDmass : (∫ p, D p ∂μ) ≤ L) (hρmass : (∫ p, ρ p ∂μ) ≤ 1)
    {y : A → ℝ} (hy : Measurable y) {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hf₁ : ∀ z, f z ≤ 1)
    {r h m v lag b B : ℝ} (hr : 0 < r) (hm : 0 < m) (hmh : m ≤ h) (hv : v ≤ h)
    (hlag : lag ≤ h) (hb : 0 < b)
    (hs : ∀ z, f z ≠ 0 → 3 * r / 4 ≤ |z| ∧ |z| ≤ 3 * r)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : ℝ => Real.exp (b * x ^ 2 / m)) ν)
    (hν : (∫ x, Real.exp (b * x ^ 2 / m) ∂ν) ≤ B)
    (htransport : (∫ p in {p | r / 2 ≤ |y p|}, ρ p ∂μ) =
      ∫ x, heatFlow (tailTest (r / 2)) v x ∂ν) :
    (∫ p, |F p| * heatFlow f lag (y p) ∂μ) ≤ K * Real.sqrt L *
      (Real.sqrt ((B + Real.sqrt 2) *
        Real.exp (-(min (b / 4) (1 / 16) * (r / 2) ^ 2) / h)) +
        Real.sqrt 2 * Real.exp (-(r ^ 2) / (64 * h))) := by
  let U := {p : A | r / 2 < |y p|}
  have hU : MeasurableSet U := measurableSet_lt measurable_const hy.abs
  have htail : (∫ p in U, ρ p ∂μ) ≤
      (B + Real.sqrt 2) * Real.exp (-(min (b / 4) (1 / 16) * (r / 2) ^ 2) / h) := by
    have hsub : U ⊆ {p | r / 2 ≤ |y p|} := by
      intro p hp
      exact show r / 2 ≤ |y p| from le_of_lt (show r / 2 < |y p| from hp)
    refine (setIntegral_mono_set (s := U) (t := {p | r / 2 ≤ |y p|}) hρ.integrableOn
      (ae_mono Measure.restrict_le_self hρ₀) hsub.eventuallyLE).trans ?_
    rw [htransport]
    exact heat_transport_tail_le hb hm hmh hv (by positivity) hi hν
  refine annular_drift_le hD hρ hD₀ hρ₀ hF hK (by positivity) hbound hDmass
    hρmass hU htail (ae_of_all _ fun p => heatFlow_nonneg_of_nonneg hf₀ _ _) ?_ ?_
  · intro p
    by_cases hl : 0 < lag
    · exact heatFlow_le_of_nonneg_of_le hf hf₀ hf₁ hl _
    · simpa only [heatFlow, if_neg hl] using hf₁ (y p)
  · intro p hp
    exact annular_heat_le hf₀ hf₁ hr hlag hs (Or.inl (le_of_not_gt hp))

/-- The archive's later-response cutoff deficit with the heat tail
inserted. The coordinate is under the joint size-biased law, so this
also covers the random normalized spatial law. -/
theorem cutoff_deficit_of_heat_transport {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {E : Set A} (hE : MeasurableSet E)
    {χ y : A → ℝ} (hy : Measurable y) (hχ : Integrable χ μ)
    (hχ₀ : ∀ p, 0 ≤ χ p) {m t θ b B : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hb : 0 < b)
    (hχ₁ : ∀ p, |y p| < (m + t) ^ θ → χ p = 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : ℝ => Real.exp (b * x ^ 2 / m)) ν)
    (hν : (∫ x, Real.exp (b * x ^ 2 / m) ∂ν) ≤ B)
    (htransport : μ.real {p | (m + t) ^ θ ≤ |y p|} =
      ∫ x, heatFlow (tailTest ((m + t) ^ θ)) t x ∂ν) :
    1 - (∫ p in E, χ p ∂μ) ≤ μ.real Eᶜ +
      (B + Real.sqrt 2) * Real.exp (-(min (b / 4) (1 / 16)) * (m + t) ^ (2 * θ - 1)) := by
  have hh : 0 < m + t := by linarith
  have ht' : t ≤ m + t := by linarith
  have hm' : m ≤ m + t := by linarith
  let r := (m + t) ^ θ
  have hr : 0 < r := Real.rpow_pos_of_pos hh _
  have hscale : r ^ 2 / (m + t) = (m + t) ^ (2 * θ - 1) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hh.le, show 2 * θ - 1 = θ * 2 - 1 by ring,
      Real.rpow_sub hh, Real.rpow_one]
    norm_num
  refine (SelectionLaterResponseBounds.cutoff_deficit_le hE
    (measurableSet_le measurable_const hy.abs) hχ hχ₀
    (fun p hp => hχ₁ p (lt_of_not_ge hp))).trans ?_
  apply add_le_add_left
  rw [htransport]
  convert heat_transport_tail_le hb hm hm' ht' hr hi hν using 3
  rw [← hscale]
  ring

end SBM.SelectionAnnularMass

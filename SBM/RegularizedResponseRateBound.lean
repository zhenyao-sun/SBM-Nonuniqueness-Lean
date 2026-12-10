import SBM.ResponseStoppedDriftBound
import SBM.RegularizedResponseStoppedMass

open Filter MeasureTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable {F : StochasticBasis Ω P}

/-- Recover the normalized spatial drift from the actual stopped Walsh
cross rate, and take its expectation using the stopped comparison mass. -/
theorem PredictableL2.response_rate_mean_le
    (g k : PredictableL2 F) {a T r m κ c : ℝ}
    (ha : 0 ≤ a) (hr : r ∈ Ioc a T) (hm : 0 < m) (hc : 0 < c)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτa : ∀ ω, a ≤ τ ω)
    {j σ D Z : Field Ω}
    (hg : g.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator
      (fun p => σ p.1 p.2.1 p.2.2)))
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator
      (fun p => j p.1 p.2.1 p.2.2)))
    {d A M H : Ω → ℝ} (hd : Measurable d) (hA : Measurable A)
    (hH : Integrable H Q) (hH₀ : 0 ≤ᵐ[Q] H)
    (hData : ∀ᵐ ω ∂Q, r ≤ τ ω →
        0 < d ω ∧ A ω = d ω * M ω ∧
        Integrable (D ω r) ∧ Integrable (Z ω r) ∧
        (∀ᵐ x ∂volume, 0 ≤ D ω r x) ∧ (∀ᵐ x ∂volume, 0 ≤ Z ω r x) ∧
        (∫ x, Z ω r x) = M ω ∧ c * (m + (r - a)) ^ (1 + κ) ≤ M ω ∧
        (∀ᵐ x ∂volume, j ω r x ^ 2 ≤ Z ω r x) ∧ (∀ᵐ x ∂volume, σ ω r x ^ 2 ≤ 2 * D ω r x) ∧
        H ω = ∫ x, D ω r x) :
    let gτ := g.restrict {z | z.2.1 ≤ τ z.1}
      (F.predictable_throughStoppingTime hτ (fun ω => ha.trans (hτa ω)))
    let R (ω : Ω) := d ω * k.crossRate gτ ω r / A ω
    Integrable R Q ∧
      (∫ ω, R ω ∂Q) ≤
        (Real.sqrt (2 / c) * (m + (r - a)) ^ (-(1 + κ) / 2)) * ∫ ω, Real.sqrt (H ω) ∂Q := by
  classical
  intro gτ R
  have hr₀ := ha.trans_lt hr.1
  have hRm : Measurable R :=
    (hd.mul ((k.measurable_crossRate_eval gτ hr₀).mono (F.filtration.le r) le_rfl)).div hA
  have hK (ω : Ω) (x : ℝ) : k.val (ω, r, x) = j ω r x := by
    have ha' : (ω, r, x) ∉ timeCut Ω a := fun h => hr.1.not_ge h.2.1.2
    have hT' : (ω, r, x) ∈ timeCut Ω T :=
      ⟨mem_univ _, ⟨hr₀, hr.2⟩, mem_univ _⟩
    rw [hk, indicator_of_mem (mem_compl ha'), indicator_of_mem hT']
  have hG (ω : Ω) (x : ℝ) (h : r ≤ τ ω) : gτ.val (ω, r, x) = σ ω r x := by
    have ha' : (ω, r, x) ∉ timeCut Ω a := fun h => hr.1.not_ge h.2.1.2
    have hT' : (ω, r, x) ∈ timeCut Ω T :=
      ⟨mem_univ _, ⟨hr₀, hr.2⟩, mem_univ _⟩
    change {z : Ω × SpaceTime | z.2.1 ≤ τ z.1}.indicator g.val (ω, r, x) = _
    rw [indicator_of_mem (show (ω, r, x) ∈ {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} from h),
      hg, indicator_of_mem (mem_compl ha'), indicator_of_mem hT']
  have hh : 0 < m + (r - a) := add_pos hm (sub_pos.mpr hr.1)
  apply response_stopped_rate_mean_le (A := {ω | r ≤ τ ω}) (D := fun ω => D ω r)
    (Z := fun ω => Z ω r) (j := fun ω => j ω r) (σ := fun ω => σ ω r) (M := M)
    hc hh hRm.aestronglyMeasurable hH hH₀
  filter_upwards [hData] with ω hw
  split
  · rename_i h
    obtain ⟨hdω, hAω, hDi, hZi, hD₀, hZ₀, hM, hM₀, hj, hσ, hHe⟩ := hw h
    have he : (fun x => j ω r x * σ ω r x) = fun x => k.val (ω, r, x) * gτ.val (ω, r, x) :=
      funext fun x => by rw [hK, hG ω x h]
    have hmeas (f : PredictableL2 F) : Measurable (fun x => f.val (ω, r, x)) :=
      (f.predictable.mono F.predictable_le le_rfl).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine ⟨hDi, hZi, hD₀, hZ₀, hM, hM₀, hj, hσ, ?_, ?_, hHe⟩
    · rw [he]
      exact ((hmeas k).mul (hmeas gτ)).aestronglyMeasurable
    · change d ω * k.crossRate gτ ω r / A ω = _
      rw [hAω, PredictableL2.crossRate, he]
      exact mul_div_mul_left _ _ hdω.ne'
  · rename_i h
    simp [R, PredictableL2.crossRate, gτ, PredictableL2.restrict, h]

end SBM

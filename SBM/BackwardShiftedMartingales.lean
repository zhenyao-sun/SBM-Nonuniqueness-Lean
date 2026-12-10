import SBM.SelectionBackwardLocalization
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace SBM.SelectionBackwardLocalization

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ m₀}

/-- Reindex a filtration by a deterministic nondecreasing time map. -/
def reindexFiltration (F : Filtration ℝ m₀) (time : ℝ → ℝ) (hTime : Monotone time) :
    Filtration ℝ m₀ :=
  ⟨fun t => F (time t), fun _ _ h => F.mono (hTime h), fun _ => F.le _⟩

omit [IsProbabilityMeasure P] in
theorem martingale_reindex {M : ℝ → Ω → ℝ} (hM : Martingale M F P)
    {time : ℝ → ℝ} (hTime : Monotone time) :
    Martingale (fun t => M (time t)) (reindexFiltration F time hTime) P :=
  ⟨fun t => hM.1 (time t), fun s t hst => hM.2 (time s) (time t) (hTime hst)⟩

private theorem martingale_constant_past {s : ℝ} {X : Ω → ℝ}
    (hX : StronglyMeasurable[F s] X) (hXI : Integrable X P)
    {time : ℝ → ℝ} (hTime : Monotone time) (hAfter : ∀ t, s ≤ time t) :
    Martingale (fun _ => X) (reindexFiltration F time hTime) P := by
  refine ⟨fun t => hX.mono (F.mono (hAfter t)), fun t _ _ => ?_⟩
  change P[X | F (time t)] =ᵐ[P] X
  rw [condExp_of_stronglyMeasurable (F.le _) (hX.mono (F.mono (hAfter t))) hXI]

omit [IsProbabilityMeasure P] in
private theorem martingale_mul_fixed_past {s : ℝ} {X : Ω → ℝ} {M : ℝ → Ω → ℝ}
    (hX : StronglyMeasurable[F s] X) (hXI : MemLp X 2 P)
    (hM : Martingale M F P) (hMI : ∀ t, MemLp (M t) 2 P)
    {time : ℝ → ℝ} (hTime : Monotone time) (hAfter : ∀ t, s ≤ time t) :
    Martingale (fun t q => X q * M (time t) q) (reindexFiltration F time hTime) P := by
  refine ⟨fun t => (hX.mono (F.mono (hAfter t))).mul (hM.1 _), fun r t hrt => ?_⟩
  change P[(fun q => X q * M (time t) q) | F (time r)] =ᵐ[P] _
  refine (condExp_mul_of_stronglyMeasurable_left (hX.mono (F.mono (hAfter r)))
    (hXI.integrable_mul (hMI _)) (hM.integrable _)).trans ?_
  exact (hM.2 _ _ (hTime hrt)).mono fun q hq => by simp [hq]

/-- Subtracting the current value and shifting to later deterministic
times preserves the martingale property. -/
theorem martingale_increment_reindex {s : ℝ} {M : ℝ → Ω → ℝ} (hM : Martingale M F P)
    {time : ℝ → ℝ} (hTime : Monotone time) (hAfter : ∀ t, s ≤ time t) :
    Martingale (fun t q => M (time t) q - M s q) (reindexFiltration F time hTime) P :=
  (martingale_reindex hM hTime).sub
    (martingale_constant_past (hM.1 s) (hM.integrable s) hTime hAfter)

/-- The compensated cross martingale shifts with the two noise
increments and the corresponding compensator increment. -/
theorem martingale_increment_cross_reindex {s : ℝ} {M N A : ℝ → Ω → ℝ}
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hMI : ∀ t, MemLp (M t) 2 P) (hNI : ∀ t, MemLp (N t) 2 P)
    (hCross : Martingale (fun t q => M t q * N t q - A t q) F P)
    {time : ℝ → ℝ} (hTime : Monotone time) (hAfter : ∀ t, s ≤ time t) :
    Martingale (fun t q => (M (time t) q - M s q) * (N (time t) q - N s q) -
      (A (time t) q - A s q)) (reindexFiltration F time hTime) P := by
  have hA : StronglyMeasurable[F s] (A s) := by
    convert ((hM.1 s).mul (hN.1 s)).sub (hCross.1 s) using 1
    funext q
    simp
  have hAI : Integrable (A s) P := by
    convert ((hMI s).integrable_mul (hNI s)).sub (hCross.integrable s) using 1
    funext q
    simp
  have hConst := martingale_constant_past (((hM.1 s).mul (hN.1 s)).add hA)
    (((hMI s).integrable_mul (hNI s)).add hAI) hTime hAfter
  have h₁ := martingale_mul_fixed_past (hM.1 s) (hMI s) hN hNI hTime hAfter
  have h₂ := martingale_mul_fixed_past (hN.1 s) (hNI s) hM hMI hTime hAfter
  convert (((martingale_reindex hCross hTime).sub h₁).sub h₂).add hConst using 1
  funext t q
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

end SBM.SelectionBackwardLocalization

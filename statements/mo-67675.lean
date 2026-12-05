import Mathlib

/-! Source: https://mathoverflow.net/questions/67675 -/

namespace OMA.S_mo_67675

open MeasureTheory ProbabilityTheory Set

noncomputable def fairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

noncomputable def cantorLebesgue : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairCoin)

/-- A common map to the fair Cantor measure exists exactly when there is one common sequence of measurable bits that is independently fair under every measure. -/
theorem main : ∀ (C : Set (Measure (ℕ → Bool))), (∀ μ ∈ C, IsProbabilityMeasure μ) →
  ((∃ F : (ℕ → Bool) → (ℕ → Bool), Measurable F ∧
    ∀ μ ∈ C, μ.map F = cantorLebesgue) ↔
  (∃ B : ℕ → (ℕ → Bool) → Bool, (∀ i, Measurable (B i)) ∧
    ∀ μ ∈ C, iIndepFun B μ ∧ ∀ i, μ.map (B i) = fairCoin)) := by sorry

end OMA.S_mo_67675

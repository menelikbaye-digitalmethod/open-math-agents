import Mathlib
/-! # Constructive Central Limit Theorem
https://mathoverflow.net/questions/270722
-/
namespace OMA.S_mo_270722
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
/-- The normalized sum in a finite iid experiment. -/
noncomputable def sn {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, X i ω) / Real.sqrt n

theorem main : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    Integrable id ν → (∫ x : ℝ, x ∂ν) = 0 → Integrable (fun x : ℝ => x ^ 2) ν →
    (∫ x : ℝ, x ^ 2 ∂ν) = 1 → ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∃ N : ℕ,
    ∀ (n : ℕ), 0 < n → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, Measure.map (X i) P = ν) →
      ∃ g : Ω → ℝ, Measurable g ∧ Measure.map g P = gaussianReal 0 1 ∧
        (N ≤ n → (∫ ω, (g ω - sn X ω)^2 ∂P) ≤ C * (n : ℝ) ^ (-α)) := by sorry
end OMA.S_mo_270722

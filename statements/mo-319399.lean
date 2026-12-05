import Mathlib

/-! Source: https://mathoverflow.net/questions/319399 -/

open Set MeasureTheory

namespace OMA.S_mo_319399

/-- Prescribing the values on ((1,4]) converts the rectangular equation
to a square Fredholm equation on ([0,1]) with a known forcing term.
Without such a prescription even a continuous constant kernel admits
nonzero solutions for every parameter. -/
theorem main :
    (∀ (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ),
      (∀ x ∈ Ioo (0 : ℝ) 1,
        IntervalIntegrable (fun s => K s x * f s) volume 0 4) →
      ((∀ x ∈ Ioo (0 : ℝ) 1, f x + lam * (∫ s in (0 : ℝ)..4, K s x * f s) = 0) ↔
      (∀ x ∈ Ioo (0 : ℝ) 1, f x + lam * (∫ s in (0 : ℝ)..1, K s x * f s) =
        -lam * (∫ s in (1 : ℝ)..4, K s x * f s)))) ∧
    (∃ f : ℝ → ℝ, Continuous f ∧ f 2 ≠ 0 ∧
      ∀ (lam : ℝ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
        f x + lam * (∫ s in (0 : ℝ)..4, (1 : ℝ) * f s) = 0) := by sorry

end OMA.S_mo_319399

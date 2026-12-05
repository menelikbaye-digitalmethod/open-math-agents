import Mathlib

namespace OMA.S_mo_196442

/-- MathOverflow 196442 asks whether, for sufficiently large degree, the projected
Veronese images of any collection of that many distinct projective binary forms
are linearly independent. Setting one variable equal to one identifies binary
forms of degree `n` with polynomials of degree at most `n`. In these coordinates
the projection sends a representative `f` to its ordinary `d`-th power. -/
theorem main : ∀ n : ℕ, ∃ D : ℕ, ∀ d ≥ D, ∀ f : Fin d → Polynomial ℂ,
    (∀ i, f i ≠ 0 ∧ (f i).natDegree ≤ n) →
    (∀ i j, ∀ c : ℂ, f i = c • f j → i = j) →
    LinearIndependent ℂ (fun i => f i ^ d) := by sorry

end OMA.S_mo_196442

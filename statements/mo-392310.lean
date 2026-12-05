import Mathlib

/-!
# Nonnegative constraint matrices give infinitely many integer points

For the polyhedron Ax ≥ b in the question, suppose there is at least one
variable and A has nonnegative integer entries. If the polyhedron contains
one integer point, then it contains infinitely many: add t ≥ 0 to every
coordinate. Thus its number of integer points is not a finite number whose
parity can be counted unless an additional boundedness condition is imposed.

Source: https://mathoverflow.net/questions/392310
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_392310

theorem main : ∀ m n : ℕ, 0 < n → ∀ (A : Fin m → Fin n → ℕ)
    (b : Fin m → ℤ) (x : Fin n → ℤ),
    (∀ i, b i ≤ ∑ j : Fin n, (A i j : ℤ) * x j) →
    Set.Infinite {y : Fin n → ℤ | ∀ i, b i ≤ ∑ j : Fin n, (A i j : ℤ) * y j} := by sorry

end OMA.S_mo_392310
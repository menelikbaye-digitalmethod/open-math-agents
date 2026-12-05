import Mathlib

/-!
# Hanna's parity conjecture for A318008

Source: https://oeis.org/A318008
Conjecture: Paul D. Hanna (Sep 06 2018)

A318008 is the o.g.f. A(x) = Sum_{n >= 1} a(n) x^n with A(A(x - x^2)) = x + x^2. Hanna's
conjecture: a(2^k-1) = 1 (mod 2) and a(2^(k+1)-2) = 1 (mod 2) for k >= 1, and a(n) is even
elsewhere.

The series is taken in `ℚ⟦X⟧` with `A(0) = 0`, as the offset 1 requires; this makes both
substitutions well defined, and the equation forces `a(1) = 1`. The statement asserts that
exactly one such series exists, that all its coefficients are integers, and that `a(n)` is odd
exactly when `n = 2^k - 1` or `n = 2^(k+1) - 2` for some `k ≥ 1`. The definitions follow the
Apache-2.0 formalization of Wentao Li (github.com/VictorLiwentao/fc-palomar-proofs,
`OeisA318008`).
-/

namespace OMA.S_oeis_a318008

open PowerSeries

/-- The defining equation `A(A(x - x^2)) = x + x^2` of A318008, for `A` with `A(0) = 0`. -/
def IsSolution (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 0 ∧ A.subst (A.subst (X - X ^ 2 : ℚ⟦X⟧)) = X + X ^ 2

/-- **Hanna's conjecture**: the series exists and is unique, its coefficients are integers, and
`a(n)` is odd if and only if `n = 2^k - 1` or `n = 2^(k+1) - 2` for some `k ≥ 1`. -/
theorem main :
    (∃! A : ℚ⟦X⟧, IsSolution A) ∧
      ∀ A : ℚ⟦X⟧, IsSolution A → ∀ n : ℕ,
        ∃ a : ℤ, coeff n A = a ∧ (Odd a ↔ ∃ k ≥ 1, n = 2 ^ k - 1 ∨ n = 2 ^ (k + 1) - 2) := by
  sorry

end OMA.S_oeis_a318008

import Mathlib

/-!
# Integers represented by square classes of binary quadratic forms

Source: https://mathoverflow.net/questions/338317
Credit: @t1c1

The question asks which integers are primitively represented by fourth powers in the form class
group H(D). For squares instead of fourth powers it states: m is representable by a square in H(D)
if and only if the sum of the symbols (m/c) over the divisors c of D is nonzero. `main` is that
claim for negative discriminants D with D % 4 = 1, so every c is odd and (m/c) is the Jacobi
symbol; c runs over the positive divisors of |D|. The form (a, b, c) is a x^2 + b x y + c y^2, of
discriminant b^2 - 4 a c, and m is representable by it if m = a x^2 + b x y + c y^2 for integers x, y.
Here m is a positive integer, as in the question, and D is restricted to negative D = 1 mod 4:
this is a special case of the claim, so a disproof of `main` refutes the claim as posed.
-/

namespace OMA.S_mo_338317

/-- `RepBySquareClass D m`: the integer `m` is represented by some class of `H(D)` that is a
square under Gauss composition. Such a class is the class of `(a^2, B, C)` with `gcd(a, B) = 1`
and `B^2 - 4 a^2 C = D`, the Dirichlet composite of `g = (a, B, a C)` with itself, and every square
class contains a form of this shape; representability is an invariant of the class. -/
def RepBySquareClass (D m : ℤ) : Prop :=
  ∃ a B C : ℤ, a ≠ 0 ∧ Int.gcd a B = 1 ∧ B ^ 2 - 4 * a ^ 2 * C = D ∧
    ∃ x y : ℤ, a ^ 2 * x ^ 2 + B * x * y + C * y ^ 2 = m

theorem main : ∀ D : ℤ, D < 0 → D % 4 = 1 → ∀ m : ℤ, 0 < m →
    (RepBySquareClass D m ↔ ∑ c ∈ Nat.divisors D.natAbs, jacobiSym m c ≠ 0) := by
  sorry

end OMA.S_mo_338317

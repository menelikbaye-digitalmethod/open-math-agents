import Mathlib

/-!
# OEIS A291437: the smallest even `k` for which `k * 3^m + 1` is never prime

Source: https://oeis.org/A291437

A291437(n) is the smallest `m ≥ 0` such that `(2n) * 3^m + 1` is prime, or `-1` if no such `m` exists.
Comments: there are even integers `2n` such that `(2n) * 3^m + 1` is always composite; it is conjectured that the
smallest one is `125050976086` (A123159(3), the conjectured smallest Sierpiński number of the second kind for
base `3`), so that `a(62525488043) = -1`.

Conventions. The claim is that `125050976086` is an even number none of whose numbers `k * 3^m + 1`, `m ≥ 0`,
is prime, and that no smaller even number has that property.
-/

namespace OMA.S_oeis_a291437

/-- No number `k * 3^m + 1` is prime. -/
def NeverPrime (k : ℕ) : Prop := ∀ m : ℕ, ¬ (k * 3 ^ m + 1).Prime

theorem main : IsLeast {k : ℕ | Even k ∧ NeverPrime k} 125050976086 := by
  sorry

end OMA.S_oeis_a291437

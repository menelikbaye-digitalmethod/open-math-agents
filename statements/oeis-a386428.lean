import Mathlib

/-!
# A386428: Odd numbers of the form p^(1+4k) * r^2, where p is prime of the form 1+4m, k > 0, r > 1, and gcd(p,r) = 1.

Source: https://oeis.org/A386428
Credit: @gawydion

The entry defines this sequence of odd integers and comments that, if N = q^k * n^2 is an
odd perfect number in Euler form with special prime q, the assertion that k = 1 is the
Descartes-Frenicle-Sorli conjecture on odd perfect numbers; equivalently, this subsequence
of A228058 contains no odd perfect numbers.

Formalisation: IsTerm n records the defining conditions of A386428, including the oddness
of n from the name and the PARI predicate. The prime p is of the form 1 + 4 * m, the
exponent is 1 + 4 * k with 0 < k, r satisfies 1 < r, and gcd(p,r) = 1 is Nat.Coprime p r.
main states that no term is perfect. Mathlib Nat.Perfect includes positivity and is
equivalent, for positive n, to ArithmeticFunction.sigma 1 n = 2 * n, so no separate sigma
predicate is needed. The general Euler-form statement k = 1 is already stated in
statements/oeis-a322154.lean; this file states the A386428-specific reformulation quoted
from the source above.
-/

namespace OMA.S_oeis_a386428

/-- n is an odd number of the form p^(1+4*k) * r^2 with p prime of the form 1 + 4 * m, 0 < k, 1 < r and Nat.Coprime p r. -/
def IsTerm (n : ℕ) : Prop :=
  ∃ p k r m : ℕ,
    Odd n ∧ n = p ^ (1 + 4 * k) * r ^ 2 ∧
      p.Prime ∧ p = 1 + 4 * m ∧ 0 < k ∧ 1 < r ∧ Nat.Coprime p r

/-- The Descartes-Frenicle-Sorli conjecture for A386428: no term of this subsequence of A228058 is an odd perfect number. -/
theorem main : ∀ n : ℕ, IsTerm n → ¬ Nat.Perfect n := by
  sorry

end OMA.S_oeis_a386428

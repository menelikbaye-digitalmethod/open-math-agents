import Mathlib

/-!
# A375215: primes of the form p^16 + 2^16

Source: https://oeis.org/A375215
Credit: @jarrettbranch

A375215 lists the primes of the form `p^16 + 2^16` with `p` prime. The entry records: *It is
conjectured that solutions for p1^n + p2^n = p3 (where p1, p2, and p3 are all primes and n is a
natural number) exist only when n is itself a power of two (when n is a number in A000079); and
would have infinitely many solutions.*

Conventions:
* `n` ranges over positive integers. A000079 is the powers of two `2^k`, `k ≥ 0`.
* `main` is the conjunction of the two parts. The second part is read as: for every power of two
  `n`, there are infinitely many solutions, counted as triples `(p1, p2, p3)` of primes with
  `p1^n + p2^n = p3`.
-/

namespace OMA.S_oeis_a375215

/-- The solutions `(p1, p2, p3)` of `p1^n + p2^n = p3` in primes. -/
def solutions (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 ^ n + t.2.1 ^ n = t.2.2}

/-- The conjecture recorded in OEIS A375215: solutions exist only when `n` is a power of two, and
then there are infinitely many. -/
theorem main : (∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → ∃ k : ℕ, n = 2 ^ k) ∧
    (∀ k : ℕ, (solutions (2 ^ k)).Infinite) := by
  sorry

end OMA.S_oeis_a375215

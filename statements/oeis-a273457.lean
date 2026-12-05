import Mathlib

/-!
# A273457: Even numbers 2n that do not have a Goldbach partition 2n = p + q (p < q; p, q prime) satisfying sqrt(n) < p <= sqrt(2n).

Source: https://oeis.org/A273457
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A273457 (Corinna Regina Böger, Dec 11 2016): It is
conjectured that a(12831) = 15702604 is the last term.

Conventions:
* The sequence has offset 1 (data 2, 4, 6, 8, 12, 18, 20, 22, 24, 26, 30, 32, ...).
* m = 2n is a term when there are no primes p < q with 2n = p + q and sqrt(n) < p <= sqrt(2n); the
  latter is written n < p^2 and p^2 <= 2n (predicate `T`, for positive even m).
* `15702604 is the last term` says that 15702604 is a term and every term is at most 15702604.
-/

namespace OMA.S_oeis_a273457

/-- m is a term of A273457. -/
def T (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ m = 2 * n ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 * n = p + q ∧ n < p ^ 2 ∧ p ^ 2 ≤ 2 * n

/-- The conjecture recorded in A273457. -/
theorem main : T 15702604 ∧ ∀ m : ℕ, T m → m ≤ 15702604 := by
  sorry

end OMA.S_oeis_a273457

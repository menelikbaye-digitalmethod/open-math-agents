import Mathlib

/-!
# OEIS A183214: at most 8 squared primes are needed, and 8 infinitely often

Source: https://oeis.org/A183214 (OEIS Foundation, CC BY-SA 4.0).

Entry: least number of squared primes that add up to n; -1 if impossible (offset 0, data
0, -1, -1, -1, 1, -1, -1, -1, 2, 1, -1, -1, 3, 2, ...). For example a(17) = 3 since
17 = 2^2 + 2^2 + 3^2, and a(29) = 2 since 29 = 2^2 + 5^2.

Conjecture (from the entry): a(n) <= 8 with a(n) = 8 infinitely often.

Formalization notes:
* `Rep n k` says that n is a sum of k squares of primes (repetitions allowed), written as a
  list of k primes; n = 0 is the empty sum, so a(0) = 0.
* a(n) <= 8 is a statement about the n with a(n) ≠ -1: whenever n is a sum of squared primes at
  all, it is a sum of at most 8 of them.
* a(n) = 8 means that n is a sum of 8 squared primes and of no fewer.
-/

namespace OMA.S_oeis_a183214

/-- `n` is the sum of the squares of `k` primes. -/
def Rep (n k : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = k ∧ (∀ p ∈ l, p.Prime) ∧ (l.map (fun p => p ^ 2)).sum = n

/-- Every sum of squared primes needs at most 8 of them, and exactly 8 are needed for
infinitely many n. -/
theorem main :
    (∀ n : ℕ, (∃ k, Rep n k) → ∃ k, k ≤ 8 ∧ Rep n k) ∧
      {n : ℕ | Rep n 8 ∧ ∀ k, k < 8 → ¬ Rep n k}.Infinite := by
  sorry

end OMA.S_oeis_a183214

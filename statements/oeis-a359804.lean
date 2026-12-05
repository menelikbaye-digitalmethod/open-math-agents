import Mathlib

/-!
# OEIS A359804: in this prime-avoiding multiples sequence the primes appear in order

Source: https://oeis.org/A359804 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(1) = 1, a(2) = 2; thereafter let p be the smallest prime that does not divide
a(n-2)*a(n-1), then a(n) is the smallest multiple of p that is not yet in the sequence (offset
1, data 1, 2, 3, 5, 4, 6, 10, 7, 9, 8, 15, 14, 11, ...).

Conjecture (from the entry): the primes appear in their natural order.

Formalization notes:
* `terms n` is the list [a(1), ..., a(n+2)]; `a n` is entry n - 1 of `terms n`.
* The smallest prime not dividing x and the smallest new multiple are written with `sInf`; both
  sets are nonempty here (the terms are positive), so no junk value arises.
* The new term is a positive multiple of p (the smallest multiple 0 of p is not meant).
* Natural order: whenever two terms a(i) < a(j) are both prime, a(i) comes first (i < j). The
  entry asks separately whether every number appears; that is not part of this statement.
-/

namespace OMA.S_oeis_a359804

/-- The smallest prime not dividing `x`. -/
noncomputable def leastPrimeNotDvd (x : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}

/-- `terms n = [a(1), ..., a(n+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 =>
    let t := terms n
    let p := leastPrimeNotDvd ((t.dropLast.getLastD 0) * t.getLastD 0)
    t ++ [sInf {m : ℕ | 0 < m ∧ p ∣ m ∧ m ∉ t}]

/-- A359804(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- The primes of the sequence appear in increasing order. -/
theorem main : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j := by
  sorry

end OMA.S_oeis_a359804

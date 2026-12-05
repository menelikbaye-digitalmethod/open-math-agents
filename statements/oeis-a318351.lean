import Mathlib

/-!
# OEIS A318351: boundedness conjecture

Source: https://oeis.org/A318351

Credit: @max-otc

a(n) is the smallest odd prime p such that the sum of the 2n+1 consecutive odd primes starting with p is prime. The offset is 0, so n starts at 0.
The primes starting at p are nth Prime (π'(p) + j) for j < 2n+1, where π'(p) = Nat.primeCounting' p is the number of primes below p, so nth Prime (π'(p)) = p.
Conjecture: the sequence is bounded.
Convention: sInf of an empty set would be 0, but the set is nonempty for every n in the known data.
-/

namespace OMA.S_oeis_a318351

/-- a n is the least odd prime p such that the sum of the 2n+1 consecutive primes starting at p is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ≠ 2 ∧
    (∑ j ∈ Finset.range (2 * n + 1), Nat.nth Nat.Prime (Nat.primeCounting' p + j)).Prime}

theorem main : ∃ B : ℕ, ∀ n : ℕ, a n ≤ B := by
  sorry

end OMA.S_oeis_a318351

import Mathlib

/-!
# OEIS A125266: Number of repetitions in A007918

Source: https://oeis.org/A125266
Credit: @max-otc

Claim: except for the first 2 terms, all terms are even, and the number 2 occurs infinitely often.
Conventions: offset 1. a(n) is the number of m ≥ 0 with A007918(m) (least prime ≥ m) equal to the n-th prime.
So a(1) = 3 (m = 0, 1, 2), a(2) = 1, a(3) = 2, and so on.
The statement is the conjunction of both parts. The second part is equivalent to the twin prime conjecture.
-/

namespace OMA.S_oeis_a125266

/-- A007918: the least prime that is at least `m`. -/
noncomputable def nextPrime (m : ℕ) : ℕ := sInf {p | p.Prime ∧ m ≤ p}

/-- A125266 with offset 1: the number of `m` with `nextPrime m` equal to the `n`-th prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (Nat.nth Nat.Prime (n - 1) + 1)).filter
    (fun m => nextPrime m = Nat.nth Nat.Prime (n - 1))).card

theorem main : (∀ n : ℕ, 3 ≤ n → Even (a n)) ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 2} := by
  sorry

end OMA.S_oeis_a125266

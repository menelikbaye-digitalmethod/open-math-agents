import Mathlib

/-!
# A228943: Number of decompositions of highly composite numbers (A002182) into unordered sums of two primes.

Source: https://oeis.org/A228943
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228943 (Jaycob Coleman, Sep 08 2013): Conjecture: (a)
This sequence is strictly increasing beginning with n=5. (b) For all n>2, if p is the greatest
prime with p<A002182(n)-1, then A002182(n)-p is prime.

Conventions:
* The sequence has offset 1 (data 0, 0, 1, 1, 1, 3, 4, 5, 6, 12, 14, 18, ...).
* A002182(n) is the n-th highly composite number (a positive integer with more divisors than every
  smaller positive integer), `Nat.nth HC (n - 1)` (helper `H`).
* a(n) is the number of unordered decompositions A002182(n) = p + q with p <= q primes, i.e. the
  number of primes p with 2p <= A002182(n) and A002182(n) - p prime (helper `a`, counting over
  `Finset.range (H n + 1)`). Part (a) says a(n) < a(n+1) for n >= 5; part (b) is stated for the
  greatest prime p < A002182(n) - 1 (`IsGreatest`). Both parts are stated (conjunction).
-/

namespace OMA.S_oeis_a228943

/-- m is highly composite: it has more divisors than every smaller positive integer. -/
def HC (m : ℕ) : Prop := 0 < m ∧ ∀ k : ℕ, 0 < k → k < m → k.divisors.card < m.divisors.card

/-- A002182(n), the n-th highly composite number. -/
noncomputable def H (n : ℕ) : ℕ := Nat.nth HC (n - 1)

/-- The number of unordered decompositions of A002182(n) into a sum of two primes. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (H n + 1)).filter (fun p => p.Prime ∧ 2 * p ≤ H n ∧ (H n - p).Prime)).card

/-- The conjecture recorded in A228943. -/
theorem main : (∀ n : ℕ, 5 ≤ n → a n < a (n + 1)) ∧
    ∀ n p : ℕ, 2 < n → IsGreatest {q : ℕ | q.Prime ∧ q < H n - 1} p → (H n - p).Prime := by
  sorry

end OMA.S_oeis_a228943

import Mathlib

/-!
# A228945: Number of ways to write highly composite numbers (A002182(n)) as the difference of two primes, both <= 2*A002182(n).

Source: https://oeis.org/A228945
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228945 (Jaycob Coleman, Sep 08 2013): Conjectures: (a)
This sequence is strictly increasing beginning with n=7. (b) If p is the smallest prime with p >
A002182(n)+1, then p-A002182(n) is prime.

Conventions:
* The sequence has offset 1 (data 0, 0, 1, 1, 3, 6, 6, 7, 11, 19, 25, 28, ...).
* A002182(n) is the n-th highly composite number (a positive integer with more divisors than every
  smaller positive integer), `Nat.nth HC (n - 1)` (helper `H`).
* a(n) is the number of ways to write A002182(n) = q - p with p, q primes and q <= 2*A002182(n),
  i.e. the number of primes p <= A002182(n) with p + A002182(n) prime (helper `a`). Part (a) says
  a(n) < a(n+1) for n >= 7; part (b) is stated for the least prime p > A002182(n) + 1 (`IsLeast`),
  for every n >= 1 (the offset). Both parts are stated (conjunction).
-/

namespace OMA.S_oeis_a228945

/-- m is highly composite: it has more divisors than every smaller positive integer. -/
def HC (m : ℕ) : Prop := 0 < m ∧ ∀ k : ℕ, 0 < k → k < m → k.divisors.card < m.divisors.card

/-- A002182(n), the n-th highly composite number. -/
noncomputable def H (n : ℕ) : ℕ := Nat.nth HC (n - 1)

/-- The number of ways to write A002182(n) = q - p with p, q prime and q <= 2*A002182(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (H n + 1)).filter (fun p => p.Prime ∧ (p + H n).Prime)).card

/-- The conjecture recorded in A228945. -/
theorem main : (∀ n : ℕ, 7 ≤ n → a n < a (n + 1)) ∧
    ∀ n p : ℕ, 1 ≤ n → IsLeast {q : ℕ | q.Prime ∧ H n + 1 < q} p → (p - H n).Prime := by
  sorry

end OMA.S_oeis_a228945

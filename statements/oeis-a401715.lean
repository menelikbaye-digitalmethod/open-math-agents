import Mathlib

/-!
# A401715: a(n) = 1 if usigma(n) + (sum of squarefree divisors of n) >= 2n, otherwise 0

Source: https://oeis.org/A401715
Credit: @marcusbuffett

A003557(n) is n divided by its squarefree kernel, A053669(n) is the smallest prime not dividing n,
usigma(n) is the sum of the unitary divisors of n (divisors d with gcd(d, n/d) = 1).
A401714(n) = 1 if A003557(n) < A053669(n), else 0; A401715(n) = 1 if
usigma(n) + (sum of squarefree divisors of n) >= 2n, else 0.

Conjecture (Antti Karttunen, Nov 06 2026, from the entry): a(n) >= A401714(n) for all n >= 1.

Formalization notes:
* The squarefree kernel is the product of the distinct prime factors; A053669(n) is the least
  element of the set of primes not dividing n (nonempty for n >= 1).
* Controls (computed): both sequences begin 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, as in
  the entries.
-/

namespace OMA.S_oeis_a401715

/-- A003557(n) = n / rad(n). -/
def A003557 (n : ℕ) : ℕ := n / ∏ p ∈ n.primeFactors, p

/-- A053669(n), the smallest prime not dividing `n`. -/
noncomputable def A053669 (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ n}

/-- The sum of the unitary divisors of `n`. -/
def usigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d

/-- The sum of the squarefree divisors of `n`. -/
def ssq (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => Squarefree d), d

/-- A401714(n). -/
noncomputable def a401714 (n : ℕ) : ℕ := if A003557 n < A053669 n then 1 else 0

/-- A401715(n). -/
def a401715 (n : ℕ) : ℕ := if 2 * n ≤ usigma n + ssq n then 1 else 0

/-- Karttunen's conjecture: A401714(n) <= A401715(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → a401714 n ≤ a401715 n := by
  sorry

end OMA.S_oeis_a401715

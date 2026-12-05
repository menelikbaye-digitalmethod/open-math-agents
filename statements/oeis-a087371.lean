import Mathlib

/-!
# A087371: smallest k such that 10^k + 2n - 1 is a prime > 10

Source: https://oeis.org/A087371
Credit: @PieLord757

Name: Smallest k such that 10^k + 2n-1 is a prime >10, or 0 if no such k exists. Index of the
smallest power of 10 which when increased by the n-th odd number yields a prime. Offset 1.

Conjecture (in the comments): There exists a finite M such that a(n) < M for all n.

Conventions:
* k ranges over the natural numbers (k = 0 is allowed, as in the data: a(1) = 1 since 10^0 + 1 = 2
  is not > 10, while 10^1 + 1 = 11 is). a(n) is `sInf` of the admissible k, which is 0 when no
  such k exists, as in the name.
* "for all n" is stated over the offset, n ≥ 1.
-/

namespace OMA.S_oeis_a087371

/-- A087371(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 10 < 10 ^ k + (2 * n - 1) ∧ (10 ^ k + (2 * n - 1)).Prime}

/-- The conjecture: a is bounded. -/
theorem main : ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n → a n < M := by
  sorry

end OMA.S_oeis_a087371

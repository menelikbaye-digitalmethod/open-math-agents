import Mathlib

/-!
# A345877: a(1) = 1, a(n) = a(n-1)/2 if a(n-1) is even, otherwise a(n) = n - a(n-1).

Source: https://oeis.org/A345877
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A345877 (Altug Alkan, Jun 28 2021): Conjecture: a_i(n)
hits every positive integers infinitely many times for all i >= 1.

Conventions:
* The sequence has offset 1 (data 1, 1, 2, 1, 4, 2, 1, 7, 2, 1, 10, 5, ...).
* a_i(1) = 1 and a_i(n) = a_i(n-1)/(i+1) if i+1 divides a_i(n-1), otherwise n - a_i(n-1) (helper
  `a i n`, with the junk value a i 0 = 0; the subtraction is in ℕ and is never truncated, since
  a_i(n) <= n by induction on n). `Hits every positive integer infinitely many times` says that
  for each m >= 1 the set of n >= 1 with a_i(n) = m is infinite.
-/

namespace OMA.S_oeis_a345877

/-- a_i(n) of A345877 (a i 0 = 0 is a junk value). -/
def a (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => if (i + 1) ∣ a i (n + 1) then a i (n + 1) / (i + 1) else (n + 2) - a i (n + 1)

/-- The conjecture recorded in A345877. -/
theorem main : ∀ i : ℕ, 1 ≤ i → ∀ m : ℕ, 1 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a i n = m} := by
  sorry

end OMA.S_oeis_a345877

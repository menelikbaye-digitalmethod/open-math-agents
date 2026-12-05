import Mathlib

/-!
# A106044: Difference between n-th prime and next larger perfect square

Source: https://oeis.org/A106044
Credit: @trnorga

Conventions:
* The sequence is indexed from 1 in the entry, so with `p n = Nat.nth Nat.Prime n`
  (the 0-indexed n-th prime, `p 0 = 2`) we set `a n = (sqrt (p n) + 1)^2 - p n`.
  Since `(Nat.sqrt m)^2 <= m < (Nat.sqrt m + 1)^2`, the value `(Nat.sqrt m + 1)^2` is
  exactly the least perfect square greater than `m`, so `a n` is the difference between
  `p n` and the next larger perfect square. The first terms are
  a(0..6) = 2, 1, 4, 2, 5, 3, 8, agreeing with the entry (verified against the b-file
  for all 1000 listed terms, i.e. for the primes up to 7919).
* Stated conjecture (M. F. Hasler, comment in the entry): for n > 1, the indices at which
  the terms increase are exactly the indices at which the parity of the terms changes.
  In 0-indexed form, for every n >= 1, `a (n+1) > a n` iff `a (n+1) + a n` is odd.
  Checked for all n in 1..998.
-/

namespace OMA.S_oeis_a106044

/-- A106044: difference between the n-th prime (0-indexed) and the next larger square. -/
noncomputable def a (n : ℕ) : ℕ := (Nat.sqrt (Nat.nth Nat.Prime n) + 1) ^ 2 - Nat.nth Nat.Prime n

/-- For n > 1, the terms increase exactly where their parity changes. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a (n + 1) > a n ↔ Odd (a (n + 1) + a n)) := by
  sorry

end OMA.S_oeis_a106044

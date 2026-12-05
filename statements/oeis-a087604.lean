import Mathlib

/-!
# OEIS A087604: n copies of some k followed by a 3 form a prime, unless 3 divides n

Source: https://oeis.org/A087604 (OEIS Foundation, CC BY-SA 4.0).

Entry: smallest k such that n times concatenation of k with itself followed by a 3 is a prime,
or 0 if no such number exists (offset 1, data 1, 1, 0, 1, 4, 0, 2, 1, 0, 1, 4, 0, 37, ...; for
example a(5) = 4 as 444443 is a prime, but 111113, 222223, 333333 are not).

From the entry: trivially a(3n) = 0. Conjecture: no other term is zero.

Formalization notes:
* `rep k n` is the decimal number formed by n copies of k followed by the digit 3. `Nat.digits`
  lists digits from the least significant one, so the 3 comes first in the digit list; the
  copies of k are identical, so their order in the list does not matter.
* k ranges over k ≥ 1, as in the data. a(n) = 0 means that no such k gives a prime.
-/

namespace OMA.S_oeis_a087604

/-- n copies of the decimal digits of `k`, followed by the digit 3. -/
def rep (k n : ℕ) : ℕ := Nat.ofDigits 10 (3 :: (List.replicate n (Nat.digits 10 k)).flatten)

/-- a(3n) = 0 for n ≥ 1, and a(n) ≠ 0 for every n ≥ 1 not divisible by 3. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → 3 ∣ n → ∀ k : ℕ, 1 ≤ k → ¬ (rep k n).Prime) ∧
      ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ (rep k n).Prime := by
  sorry

end OMA.S_oeis_a087604

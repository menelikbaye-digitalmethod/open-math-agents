import Mathlib

/-!
# OEIS A087606: n copies of some k followed by a 9 form a prime, unless 3 divides n

Source: https://oeis.org/A087606 (OEIS Foundation, CC BY-SA 4.0).

Entry: smallest k such that n times concatenation of k with itself followed by a 9 is a prime,
or 0 if no such number exists (offset 1, data 1, 2, 0, 1, 1, 0, 1, 11, 0, 64, ...; for example
a(2) = 2 as 229 is a prime, but 119 is not).

Conjecture (from the entry): a(3n) = 0, and no other term is zero.

Formalization notes:
* `rep k n` is the decimal number formed by n copies of k followed by the digit 9. `Nat.digits`
  lists digits from the least significant one, so the 9 comes first in the digit list; the
  copies of k are identical, so their order in the list does not matter.
* k ranges over k ≥ 1, as in the data. a(n) = 0 means that no such k gives a prime.
-/

namespace OMA.S_oeis_a087606

/-- n copies of the decimal digits of `k`, followed by the digit 9. -/
def rep (k n : ℕ) : ℕ := Nat.ofDigits 10 (9 :: (List.replicate n (Nat.digits 10 k)).flatten)

/-- a(3n) = 0 for n ≥ 1, and a(n) ≠ 0 for every n ≥ 1 not divisible by 3. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → 3 ∣ n → ∀ k : ℕ, 1 ≤ k → ¬ (rep k n).Prime) ∧
      ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ (rep k n).Prime := by
  sorry

end OMA.S_oeis_a087606

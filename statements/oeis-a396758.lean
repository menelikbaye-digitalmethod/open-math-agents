import Mathlib

/-!
# OEIS A396758: consecutive happy sexy primes producing primes

Source: https://oeis.org/A396758
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the larger term of the pairs of consecutive primes of the form `p, p + 6` where
both primes eventually reach `1` under iteration of the sum of the squares of their digits (happy
numbers), and the first iteration of both terms is also prime (offset 1:
`2339, 3329, 12149, 21149, 21347, …`; e.g. `(2333, 2339)` gives `2339`). The entry states the
conjecture: this sequence has an infinite number of terms.

Conventions:
* Digits are decimal; `s(m)` is the sum of the squares of the decimal digits of `m`, and `m` is
  happy when `s^[k] m = 1` for some `k`. The first iteration of `m` is `s(m)`.
* `p, p + 6` are consecutive primes: both prime, and no prime strictly between them. The term is
  `p + 6`; distinct pairs give distinct terms, so infinitely many terms means infinitely many
  such `p`.
-/

namespace OMA.S_oeis_a396758

/-- The sum of the squares of the decimal digits. -/
def sqDigitSum (m : ℕ) : ℕ :=
  ((Nat.digits 10 m).map (· ^ 2)).sum

/-- `m` is happy: iterating `sqDigitSum` reaches `1`. -/
def IsHappy (m : ℕ) : Prop :=
  ∃ k : ℕ, sqDigitSum^[k] m = 1

/-- `p` starts a pair of the sequence: `p` and `p + 6` are consecutive primes, both happy, and
the first iterations `sqDigitSum p`, `sqDigitSum (p + 6)` are prime. -/
def IsPairStart (p : ℕ) : Prop :=
  p.Prime ∧ (p + 6).Prime ∧ (∀ q, p < q → q < p + 6 → ¬ q.Prime) ∧
    IsHappy p ∧ IsHappy (p + 6) ∧ (sqDigitSum p).Prime ∧ (sqDigitSum (p + 6)).Prime

/-- The conjecture stated in the entry: there are infinitely many terms. -/
theorem main : {p : ℕ | IsPairStart p}.Infinite := by
  sorry

end OMA.S_oeis_a396758

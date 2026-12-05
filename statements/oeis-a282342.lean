import Mathlib

/-!
# A282342: Primes with prescribed decimal digit sum.

Source: https://oeis.org/A282342
Name: `a(n)` is the smallest prime number with sum of digits `n` that is
greater than the previous nonzero term, or `0` if this is not possible.
Thus `a(1) = 0` (no prime has digit sum `1`) and `a(6) = 0`, `a(9) = 0`, ...
because a prime larger than `3` cannot have digit sum divisible by `3`.

Conjecture: there are prime numbers for every `n` that is not divisible by `3`.
(The literal statement needs `n >= 2`: digit sum `1` occurs only for `1` and
powers of `10`, none of which is prime.)

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The greedy definition was simulated independently and reproduces the listed
terms `0, 2, 3, 13, 23, 0, 43, 53, 0, 73, 83, 0, 139, ...` for `n = 1..22`,
and a sieve confirms the existence claim for every `n <= 60` not divisible by
`3`.  The body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a282342

/-- `digitSum n` is the sum of the decimal digits of `n`. -/
def digitSum (n : ℕ) : ℕ :=
  (Nat.digits 10 n).sum

/-- `hasPrimeDigitSum n` says that some prime has decimal digit sum `n`. -/
def hasPrimeDigitSum (n : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ digitSum p = n

/-- Conjecture: every `n >= 2` not divisible by `3` is the digit sum of a
prime. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → n % 3 ≠ 0 → hasPrimeDigitSum n := by
  sorry

end OMA.S_oeis_a282342

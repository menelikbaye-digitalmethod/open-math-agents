import Mathlib

/-!
# Probability of equality mod p

Source: https://mathoverflow.net/questions/150048
Credit: @user45564

Consider two positive integers `x ≠ y` and let `n = max(⌊log₂ x⌋ + 1, ⌊log₂ y⌋ + 1)`.
Choose a prime `p` uniformly at random from the first `3n` primes. Question: is the
probability that `x mod p = y mod p` at most `1/3`?

Formalization notes:
* The `i`-th prime (counting from `i = 0`) is `Nat.nth Nat.Prime i`, so the first `3n`
  primes are `Nat.nth Nat.Prime i` for `i < 3n`.
* `⌊log₂ x⌋` is `Nat.log 2 x`.
* The probability is the number of indices `i < 3n` with `x % p_i = y % p_i`, divided by `3n`.
* The claim formalized is the affirmative answer: this probability is at most `1/3`.
-/

namespace OMA.S_mo_150048

/-- For distinct positive integers `x, y` of bit length at most `n`, a uniformly random prime
among the first `3n` primes satisfies `x mod p = y mod p` with probability at most `1/3`. -/
theorem main : ∀ x y : ℕ, 0 < x → 0 < y → x ≠ y →
    ((((Finset.range (3 * max (Nat.log 2 x + 1) (Nat.log 2 y + 1))).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)).card : ℚ) /
      (3 * max (Nat.log 2 x + 1) (Nat.log 2 y + 1) : ℕ)) ≤ 1 / 3 := by
  sorry

end OMA.S_mo_150048

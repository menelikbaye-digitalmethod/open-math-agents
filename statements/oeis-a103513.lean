import Mathlib

/-!
# Primes of the form `p_k# / 2 - 2^n` (OEIS A103513)

Source: https://oeis.org/A103513 (CC BY-SA 4.0).
Credit: @timehub-uk

`A103513` lists, for `k ≥ 2`, the prime `p_k# / 2 - 2^n` with the least `n ≥ 0`, where `p_k` is
the `k`-th prime and `p_k#` the product of the first `k` primes. For example `p_2# / 2 = 3` and
`3 - 2^0 = 2`, and `p_5# / 2 = 1155` and `1155 - 2^1 = 1153`. The entry conjectures that the
sequence is defined for all `k ≥ 2`: for each such `k` some `p_k# / 2 - 2^n` is prime. That is
`main`.

Formalization notes:
* `p_k` is `Nat.nth Nat.Prime (k - 1)` (so `p_1 = 2`), and `p_k#` is Mathlib's `primorial p_k`,
  the product of the primes up to `p_k`.
* The subtraction is in `ℕ`; a prime is at least `2`, so a prime difference is never truncated.
* Checked numerically: the least such prime for `2 ≤ k ≤ 18` agrees with the DATA, and every
  `2 ≤ k ≤ 300` has some `n` (the largest least `n` needed is `662`).
-/

namespace OMA.S_oeis_a103513

/-- The conjecture of OEIS A103513: for every `k ≥ 2` some `p_k# / 2 - 2^n` is prime. -/
theorem main :
    ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n).Prime := by
  sorry

end OMA.S_oeis_a103513

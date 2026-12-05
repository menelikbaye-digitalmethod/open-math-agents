import Mathlib

/-!
# OEIS A103785: primes of the form `A019565(2^n - 1 - k) + A019565(k)`

Source: https://oeis.org/A103785
Credit: @trnorga

`A019565(n)` (OEIS A019565) is the product of `p_(i+1)` over the positions `i` of the nonzero
binary digits of `n`: `a(n) = Product_{k in I} prime(k+1)` where `I` is the set of indices of
nonzero binary digits of `n`. So `a019565 0 = 1`, `a019565 1 = 2`, `a019565 3 = 6`,
`a019565 (2^n - 1) = primorial(n)` (A002110).

A103785 lists, for each `n >= 1`, the prime `A019565(2^n - 1 - k) + A019565(k)` obtained with
the smallest `k`. Inside `n` bits, `2^n - 1 - k` is the bitwise complement of `k`, so
`A019565 (2^n - 1 - k) = primorial(n) / A019565(k)`; this is the alternative form
`primorial P(n)/A019565(k) + A019565(k)` stated in the entry.

The entry's conjecture, `Conjecture: sequence is defined for any n >= 1`, says precisely that
such a `k` always exists: for every `n >= 1` there is a `k` with `0 <= k <= 2^n - 1` for which
the sum is prime. That existence statement is `main`. The entry states nothing further about
which `k` is least, so no minimality is claimed here.

Range of `k`: `0 <= k <= 2^n - 1`, the range in which `2^n - 1 - k` is the bit complement of
`k` (and in which `A019565(k)` divides the primorial); the examples in the entry also start at
`k = 0`, and `a(1) = 3 = a019565 1 + a019565 0` is obtained with `k = 0`.
-/

namespace OMA.S_oeis_a103785

/-- OEIS A019565: the product of `p_(i+1)` over the positions `i` of the nonzero binary digits
of `n`, i.e. `Nat.nth Nat.Prime i` runs over `2, 3, 5, ...`. -/
noncomputable def a019565 (n : ℕ) : ℕ :=
  ∏ i ∈ (Finset.range (n + 1)).filter (fun i => n / 2 ^ i % 2 = 1), Nat.nth Nat.Prime i

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ k : ℕ, k < 2 ^ n ∧ (a019565 (2 ^ n - 1 - k) + a019565 k).Prime := by
  sorry

end OMA.S_oeis_a103785

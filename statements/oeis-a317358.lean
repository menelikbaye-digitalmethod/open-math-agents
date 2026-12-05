import Mathlib

/-!
# A317358: smallest k with 1^(k-1) + ... + n^(k-1) ≡ n (mod k)

Source: https://oeis.org/A317358
Credit: @jarrettbranch

A317358: `a(n)` is the smallest number `k > 1` such that
`1^(k-1) + 2^(k-1) + ... + n^(k-1) == n (mod k)`: `2, 3, 5, 2, 2, 7, 11, 2, ...`. The entry records:
*By the Agoh-Giuga conjecture, if a(n-1) = n, then n is a prime.*

Conventions:
* `a n` is the least `k > 1` with `(∑_{i=1}^{n} i^(k-1)) % k = n % k`. Such `k` always exists
  (any prime `k > n` works, by Fermat's little theorem), so `sInf` is the actual minimum.
* `main` states the claim recorded in the entry: for `n ≥ 2`, `a(n-1) = n` implies that `n` is
  prime.
-/

namespace OMA.S_oeis_a317358

/-- `a n`: the smallest `k > 1` with `1^(k-1) + ... + n^(k-1) ≡ n (mod k)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | 1 < k ∧ (∑ i ∈ Finset.Icc 1 n, i ^ (k - 1)) % k = n % k}

/-- The claim recorded in OEIS A317358 (a consequence of the Agoh–Giuga conjecture): if
`a(n-1) = n` then `n` is prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a (n - 1) = n → n.Prime := by
  sorry

end OMA.S_oeis_a317358

import Mathlib

/-!
# OEIS A352653: a(n) = Sum_{k=0..n-1} C(n,k) C(n-1,k) C(n+k,k) C(n-1+k,k)

Source: https://oeis.org/A352653
Credit: Sudharsan Rajendiran

A352653(n) = `Sum_{k = 0..n-1} C(n,k) C(n-1,k) C(n+k,k) C(n-1+k,k)` (offset 0; data 0, 1, 13, 253,
5741, ...). Straub (2014) proved the supercongruences `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all
primes `p ≥ 5` and all positive integers `n` and `r`. Peter Bala conjectures, more generally: for
nonnegative integers `A`, `B`, `C` with `A ≥ 2`, let
`S(n;A,B,C) = Sum_{k=1..n} C(n,k)^A C(n+k-1,k-1)^B C(2k,n)^C`; then the sequence `(S(n;A,B,C))_{n ≥ 1}`
satisfies the same supercongruences (A352653 is the case `A = B = 2`, `C = 0`, for `n ≥ 1`).
We state this general conjecture.

Conventions: `S` is computed in `ℕ` and cast to `ℤ`; the congruence is `Int.ModEq` modulo
`p^(3r)`, for all primes `p ≥ 5` and all `n, r ≥ 1` (`C(n+k-1,k-1)` uses natural subtraction,
exact for `k ≥ 1`).
-/

namespace OMA.S_oeis_a352653

/-- `S(n;A,B,C) = Sum_{k=1..n} C(n,k)^A C(n+k-1,k-1)^B C(2k,n)^C`. -/
def S (A B C n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (n.choose k) ^ A * ((n + k - 1).choose (k - 1)) ^ B * ((2 * k).choose n) ^ C

theorem main : ∀ A B C : ℕ, 2 ≤ A → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
    (S A B C (n * p ^ r) : ℤ) ≡ (S A B C (n * p ^ (r - 1)) : ℤ) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a352653

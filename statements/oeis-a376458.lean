import Mathlib

/-!
# OEIS A376458: an Apery-like sequence built from the A108625 table

Source: https://oeis.org/A376458
Credit: Sudharsan Rajendiran

A376458(n) (offset 0) is `Sum_{k=0..n} (-1)^(n+k) C(n,k) C(n+k,k) A108625(n-1, n-k)`, where
`A108625(n,k) = Sum_{i=0..k} C(n,i)^2 C(n+k-i, k-i)` (as in the Maple program of the entry);
data 1, 1, -7, 1, 569, -3749, ... Peter Bala (Sep 2024) conjectures that the sequence satisfies the
same supercongruences as the Apery numbers A005259, namely
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5` and positive integers `n` and `r`,
and in addition the stronger congruences `a(p) ≡ a(1) (mod p^5)` for all primes `p ≥ 7` and
`a(p^r) ≡ a(p^(r-1)) (mod p^(3r+3))` for all primes `p ≥ 5` and integers `r ≥ 2`.
We state all three, as a conjunction.

Conventions: `a : ℕ → ℤ`; for `n = 0` the index `n - 1` is the natural subtraction `0`, which gives
the data value `a(0) = 1` and does not enter the congruences. Congruences are `Int.ModEq`.
-/

namespace OMA.S_oeis_a376458

/-- A108625(n,k) = Sum_{i=0..k} C(n,i)^2 C(n+k-i, k-i). -/
def T (n k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), (n.choose i) ^ 2 * (n + k - i).choose (k - i)

/-- A376458(n) = Sum_{k=0..n} (-1)^(n+k) C(n,k) C(n+k,k) A108625(n-1, n-k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ (n + k) * ((n.choose k * (n + k).choose k * T (n - 1) (n - k) : ℕ) : ℤ)

theorem main :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)]) ∧
    (∀ p : ℕ, p.Prime → 7 ≤ p → a p ≡ a 1 [ZMOD (p : ℤ) ^ 5]) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r : ℕ, 2 ≤ r →
      a (p ^ r) ≡ a (p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r + 3)]) := by
  sorry

end OMA.S_oeis_a376458

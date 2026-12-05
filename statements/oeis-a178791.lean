import Mathlib

/-!
# A178791: arithmetic mean of (2k+1)(-1)^k A_k, where A_k are the Apéry numbers A005259

Source: https://oeis.org/A178791
Credit: @Ciphore

Formalizes Zhi-Wei Sun's conjectures of 14 Jun 2010 (also arXiv:1006.2776), as stated in
the entry's comments:

1. `a(n) = n^{-1} ∑_{k=0}^{n-1} (2k+1)(-1)^k A_k` is always an integer.
2. `a(p) ≡ p·(p/3) (mod p^3)` for every prime `p > 3`, where `(p/3)` is the Legendre symbol.
3. If `p ≡ 1 (mod 3)` is prime and `p = x^2 + 3y^2` with `x, y` integers, then
   `∑_{k=0}^{p-1} (-1)^k A_k ≡ 4x^2 - 2p (mod p^2)`; if `p ≡ 2 (mod 3)` is prime, then
   `∑_{k=0}^{p-1} (-1)^k A_k ≡ 0 (mod p^2)`.

Conventions: the Apéry numbers are `A(n) = ∑_{k=0}^{n} binom(n,k)^2 * binom(n+k,k)^2`
(OEIS A005259, as in the entry's Mathematica and PARI code). The mean `a(n)` is written
with integer division, which is exact exactly when the divisibility of part 1 holds.
-/

namespace OMA.S_oeis_a178791

/-- The Apéry numbers `A(n) = A005259(n)`:
`A(n) = ∑_{k=0}^{n} binom(n,k)^2 * binom(n+k,k)^2`. -/
def aperyA (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k) ^ 2 * ((n + k).choose k) ^ 2 : ℤ)

/-- The signed weighted sum `∑_{k=0}^{n-1} (2k+1)(-1)^k A_k`. -/
def weightedSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) * (-1) ^ k * aperyA k

/-- The arithmetic mean `a(n) = n^{-1} ∑_{k=0}^{n-1} (2k+1)(-1)^k A_k`,
using integer division (exact when the divisibility conjecture holds). -/
def a (n : ℕ) : ℤ :=
  weightedSum n / n

/-- The alternating sum `∑_{k=0}^{n-1} (-1)^k A_k`. -/
def altSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * aperyA k

/-- Sun's conjectures: the mean is always integral, `a(p) ≡ p·(p/3) (mod p^3)` for
primes `p > 3`, and the alternating sum satisfies the stated congruences modulo `p^2`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ weightedSum n) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      a p ≡ (p : ℤ) * legendreSym 3 p [ZMOD (p : ℤ) ^ 3]) ∧
    (∀ p : ℕ, ∀ x y : ℤ, p.Prime → p % 3 = 1 → (p : ℤ) = x ^ 2 + 3 * y ^ 2 →
      altSum p ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p % 3 = 2 →
      altSum p ≡ 0 [ZMOD (p : ℤ) ^ 2]) := by
  sorry

end OMA.S_oeis_a178791

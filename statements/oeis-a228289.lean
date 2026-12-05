import Mathlib

/-!
# OEIS A228289: Hankel determinants of Domb numbers modulo p^2

Source: https://oeis.org/A228289
Credit: Sudharsan Rajendiran

A228289(n) (offset 1) is the determinant of the `p × p` matrix `(D(i+j))_{0 ≤ i, j ≤ p-1}`, where
`p = p_n` is the n-th prime and `D(k) = Sum_{j=0..k} C(k,j)^2 C(2k-2j,k-j) C(2j,j)` is the k-th
Domb number (A002895). Zhi-Wei Sun conjectured:
* if `p ≡ 1 (mod 3)` and `p = x^2 + 3y^2` with integers `x, y`, then
  `a(n) ≡ (-1)^((p-1)/2) (4x^2 - 2p) (mod p^2)`;
* if `p ≡ 2 (mod 3)`, then `a(n) ≡ 0 (mod p^2)`;
* (the similar conjecture in the entry) for every odd prime `p`, the `p × p` determinant `b(p)`
  with `(i,j)`-entry `A053175(i+j)`, the Catalan-Larcombe-French numbers
  `A053175(m) = 2^m Sum_{k=0..m} C(m,k) C(2k,k) C(2(m-k),m-k)`, satisfies
  `b(p) ≡ (-1)^((p-1)/2) (mod p^2)`.
All three are stated as a conjunction, indexing directly by the prime `p` instead of by `n`.

Conventions: matrices are indexed by `Fin p` (rows and columns `0..p-1`), with integer entries.
-/

namespace OMA.S_oeis_a228289

/-- The Domb numbers A002895. -/
def domb (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    ((k.choose j : ℤ) ^ 2 * ((2 * k - 2 * j).choose (k - j)) * ((2 * j).choose j))

/-- The Catalan-Larcombe-French numbers A053175. -/
def clf (m : ℕ) : ℤ :=
  2 ^ m * ∑ k ∈ Finset.range (m + 1),
    ((m.choose k : ℤ) * ((2 * k).choose k) * ((2 * (m - k)).choose (m - k)))

/-- The `p × p` Hankel determinant `det (f(i+j))_{0 ≤ i, j ≤ p-1}`. -/
def hankelDet (f : ℕ → ℤ) (p : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin p => f (i.val + j.val)).det

/-- A228289 at the prime `p`: the Hankel determinant of the Domb numbers of size `p`. -/
def a (p : ℕ) : ℤ := hankelDet domb p

theorem main :
    (∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2 →
        a p ≡ (-1) ^ ((p - 1) / 2) * (4 * x ^ 2 - 2 * p) [ZMOD (p : ℤ) ^ 2]) ∧
      (∀ p : ℕ, p.Prime → p % 3 = 2 → a p ≡ 0 [ZMOD (p : ℤ) ^ 2]) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → hankelDet clf p ≡ (-1) ^ ((p - 1) / 2) [ZMOD (p : ℤ) ^ 2]) := by
  sorry

end OMA.S_oeis_a228289

import Mathlib

/-!
# OEIS A329478: Sun's sums involving Apery-like numbers beta(k) and coefficients t(k)

Source: https://oeis.org/A329478
Credit: Sudharsan Rajendiran

A329478(n) = `(Sum_{k=0..n-1} (-1)^k (15k+8) beta(k) t(k)) / (2n)` for `n ≥ 1`, where
`beta(k) = A005258(k) = Sum_{j=0..k} C(k,j)^2 C(k+j,j)` and `t(k)` is the coefficient of `x^k` in
`(x^2 + 4x - 1)^k`. Zhi-Wei Sun's conjectures from the entry:

Conjecture 1: (i) `a(n)` is an integer for each `n > 0`; moreover `a(n)` is odd if and only if `n`
is a positive power of two. (ii) For any prime `p`, `a(p) ≡ (27 Leg(p/3) + 5 Leg(p/5))/8 (mod p)`.

Conjecture 2: let `p > 5` be a prime and `S(p) = Sum_{k=0..p-1} (-1)^k beta(k) t(k)`. If
`p ≡ 1, 4 (mod 5)` and `p = x^2 + 15y^2` with integers `x, y`, then `S(p) ≡ 4x^2 - 2p (mod p^2)`.
If `p ≡ 2, 8 (mod 15)` and `p = 3x^2 + 5y^2`, then `S(p) ≡ 12x^2 - 2p (mod p^2)`. If
`Leg(-15/p) = -1`, then `S(p) ≡ 0 (mod p^2)`.

Conventions: `a n` is computed in `ℚ`; the integrality claim is `∃ z : ℤ, a n = z`, and the other
claims about `a` are made for that integer value. The division by 8 in (ii) is read as
multiplication: `8 a(p) ≡ 27 Leg(p/3) + 5 Leg(p/5) (mod p)` (equivalent for odd `p`; for `p = 2`
both sides are even). Legendre symbols are `jacobiSym`. Checked numerically: integrality and
parity for `n < 200`, (ii) for primes below 200, Conjecture 2 for primes below 250.
-/

namespace OMA.S_oeis_a329478

/-- `beta(k) = A005258(k) = Sum_{j=0..k} C(k,j)^2 C(k+j,j)`. -/
def beta (k : ℕ) : ℤ := ∑ j ∈ Finset.range (k + 1), ((k.choose j) ^ 2 * (k + j).choose j : ℕ)

/-- `t(k)`: the coefficient of `x^k` in `(x^2 + 4x - 1)^k`. -/
noncomputable def t (k : ℕ) : ℤ :=
  ((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ k).coeff k

/-- A329478(n) = `(Sum_{k=0..n-1} (-1)^k (15k+8) beta(k) t(k)) / (2n)` as a rational number. -/
noncomputable def a (n : ℕ) : ℚ :=
  ((∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (15 * k + 8) * beta k * t k : ℤ) : ℚ) / (2 * n)

/-- `S(p) = Sum_{k=0..p-1} (-1)^k beta(k) t(k)`. -/
noncomputable def S (p : ℕ) : ℤ := ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * beta k * t k

theorem main :
    (∀ n : ℕ, 0 < n → ∃ z : ℤ, a n = z) ∧
    (∀ n : ℕ, 0 < n → ∀ z : ℤ, a n = z → (Odd z ↔ ∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j)) ∧
    (∀ p : ℕ, p.Prime → ∀ z : ℤ, a p = z →
      8 * z ≡ 27 * jacobiSym p 3 + 5 * jacobiSym p 5 [ZMOD p]) ∧
    (∀ p : ℕ, p.Prime → 5 < p →
      ((p % 5 = 1 ∨ p % 5 = 4) → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 15 * y ^ 2 →
        S p ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
      ((p % 15 = 2 ∨ p % 15 = 8) → ∀ x y : ℤ, (p : ℤ) = 3 * x ^ 2 + 5 * y ^ 2 →
        S p ≡ 12 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
      (jacobiSym (-15) p = -1 → S p ≡ 0 [ZMOD (p : ℤ) ^ 2])) := by
  sorry

end OMA.S_oeis_a329478

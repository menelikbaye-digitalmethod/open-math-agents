import Mathlib

/-!
# OEIS A245329: a(n) = Sum_{k=0..n} C(n,k)^3 (-8)^k

Source: https://oeis.org/A245329
Credit: Sudharsan Rajendiran

A245329(n) = `Sum_{k=0..n} C(n,k)^3 * (-8)^k`. Zhi-Wei Sun conjectured (July 2014):

(i) For any prime `p > 3`,
`Sum_{k=0}^{p-1} (-1)^k a(k) ≡ (p/3) - p^2/12 * B_{p-2}(1/3) (mod p^3)` and
`Sum_{k=0}^{p-1} (-1)^k a(k) H(k,2) ≡ B_{p-2}(1/3) (mod p)`, where `B_m(x)` is the Bernoulli
polynomial of degree `m`, `(p/3)` is the Legendre symbol and `H(k,2) = Sum_{j=1..k} 1/j^2`.
Also, `Sum_{k=1}^{p-1} (-1)^k a(k)/k ≡ -3 (2^p - 2)/p (mod p)` for any prime `p`.

(ii) For any positive integer `n`, `(Sum_{k=0}^{n-1} (6k+5) (-1)^k a(k))/n` is an odd integer, and
for any prime `p`, `Sum_{k=0}^{p-1} (6k+5) (-1)^k a(k) ≡ 3p (mod p^2)`.

We state all five claims as one conjunction.

Conventions: a congruence `x ≡ y (mod p^r)` between rationals means `x = y` or
`r ≤ padicValRat p (x - y)`. `B_m(x)` is `Polynomial.bernoulli m` (Mathlib, the standard Bernoulli
polynomials) evaluated at `1/3`; `(p/3)` is `jacobiSym p 3` (the Legendre symbol mod 3).
-/

namespace OMA.S_oeis_a245329

/-- A245329(n) = `Sum_{k=0..n} C(n,k)^3 (-8)^k`. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) ^ 3 * (-8) ^ k

/-- `H(k,2) = Sum_{j=1..k} 1/j^2`. -/
def H2 (k : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℚ) ^ 2

/-- Congruence of rationals modulo `p^r`: equal, or the difference has `p`-adic valuation `≥ r`. -/
def RatCong (p r : ℕ) (x y : ℚ) : Prop := x = y ∨ (r : ℤ) ≤ padicValRat p (x - y)

/-- `B_m(1/3)`. -/
noncomputable def B (m : ℕ) : ℚ := (Polynomial.bernoulli m).eval (1 / 3)

theorem main :
    (∀ p : ℕ, p.Prime → 3 < p →
      RatCong p 3 (∑ k ∈ Finset.range p, ((-1) ^ k * a k : ℚ))
        ((jacobiSym p 3 : ℚ) - (p : ℚ) ^ 2 / 12 * B (p - 2))) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      RatCong p 1 (∑ k ∈ Finset.range p, ((-1) ^ k * a k : ℚ) * H2 k) (B (p - 2))) ∧
    (∀ p : ℕ, p.Prime →
      RatCong p 1 (∑ k ∈ Finset.Ico 1 p, ((-1) ^ k * a k : ℚ) / k)
        (-3 * ((2 : ℚ) ^ p - 2) / p)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, Odd m ∧
      ∑ k ∈ Finset.range n, (6 * (k : ℤ) + 5) * (-1) ^ k * a k = n * m) ∧
    (∀ p : ℕ, p.Prime → ∃ m : ℤ,
      ∑ k ∈ Finset.range p, (6 * (k : ℤ) + 5) * (-1) ^ k * a k - 3 * p = (p : ℤ) ^ 2 * m) := by
  sorry

end OMA.S_oeis_a245329

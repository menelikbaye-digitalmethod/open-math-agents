import Mathlib

/-!
# OEIS A277640: congruences for central trinomial coefficients modulo prime powers

Source: https://oeis.org/A277640
Credit: Sudharsan Rajendiran

A277640(n) is the integer `r` with `|r| < p/2` such that `(T(p^2) - T(p))/p^4 ≡ r (mod p)` for
`p = prime(n)`, where `T(k)` is the central trinomial coefficient A002426(k). Zhi-Wei Sun
conjectured (Oct 2016):
(i) for any prime `p > 3` and positive integer `n`, `(T(p n) - T(n))/(p n)^2` is a `p`-adic
integer;
(ii) for any prime `p > 3` and positive integer `k`,
`(T(p^k) - T(p^(k-1)))/p^(2k) ≡ (1/6) (p^k/3) B_{p-2}(1/3) (mod p)`, where `(p^k/3)` is the
Legendre symbol and `B_{p-2}(x)` is the Bernoulli polynomial of degree `p - 2`.
We state both parts as a conjunction.

Conventions: `T n = ∑_{j ≤ n/2} C(n, 2j) C(2j, j)`. A rational `x` is a `p`-adic integer when
`x = u / v` with `u v : ℤ` and `p ∤ v`; a congruence `x ≡ y (mod p^e)` between rationals means
`x - y = p^e u / v` with `p ∤ v`. The Legendre symbol `(p^k/3)` is `jacobiSym (p^k) 3`, and the
Bernoulli polynomial is `Polynomial.bernoulli` evaluated at `1/3`.
-/

namespace OMA.S_oeis_a277640

/-- The central trinomial coefficient `T(n)` (A002426). -/
def T (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * Nat.choose (2 * j) j

/-- `x` is a `p`-adic integer. -/
def IsPInt (x : ℚ) (p : ℕ) : Prop := ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = u / v

/-- Congruence of rationals modulo `p^e` in the `p`-adic integers. -/
def QCong (x y : ℚ) (p e : ℕ) : Prop :=
  ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x - y = (p : ℚ) ^ e * u / v

/-- Sun's conjectures (i) and (ii). -/
theorem main :
    (∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 1 ≤ n →
      IsPInt (((T (p * n) : ℚ) - T n) / ((p : ℚ) * n) ^ 2) p) ∧
    (∀ p : ℕ, p.Prime → 3 < p → ∀ k : ℕ, 1 ≤ k →
      QCong (((T (p ^ k) : ℚ) - T (p ^ (k - 1))) / (p : ℚ) ^ (2 * k))
        (1 / 6 * (jacobiSym ((p : ℤ) ^ k) 3 : ℚ) * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ))
        p 1) := by
  sorry

end OMA.S_oeis_a277640

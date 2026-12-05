import Mathlib

/-!
# OEIS A277860: a(n) = Sum_{k=0..n-1} binomial(4k, 2k+1) binomial(2k, k) 48^(n-1-k)

Source: https://oeis.org/A277860
Credit: Sudharsan Rajendiran

A277860(n) (offset 1) is `Sum_{k=0..n-1} C(4k, 2k+1) C(2k, k) 48^(n-1-k)`. The OEIS entry states
the conjecture (Zhi-Wei Sun): for any prime `p > 3` and positive integer `n`,
`(Sum_{k=0..pn-1} C(4k,2k+1) C(2k,k)/48^k - (p/3) Sum_{r=0..n-1} C(4r,2r+1) C(2r,r)/48^r) *
48^n / ((pn)^2 C(4n,2n) C(2n,n)) ≡ (5/3) B_{p-2}(1/3) (mod p)`, where `(p/3)` is the Legendre
symbol and `B_{p-2}(x)` is the Bernoulli polynomial of degree `p-2`. With `n = 1` this gives
`a(p) ≡ (5/12) p^2 B_{p-2}(1/3) (mod p^3)`; we state both congruences as a conjunction.

Conventions: congruences between rationals modulo `p^e` mean that the difference is `p^e * u / v`
with integers `u`, `v` and `p ∤ v` (i.e. the difference has `p`-adic valuation at least `e`).
The Legendre symbol `(p/3)` is `legendreSym 3 p`, and `B_m(x)` is Mathlib's
`Polynomial.bernoulli m` evaluated at `x`.
-/

namespace OMA.S_oeis_a277860

/-- The summand `C(4k, 2k+1) C(2k, k)`. -/
def t (k : ℕ) : ℕ := Nat.choose (4 * k) (2 * k + 1) * Nat.choose (2 * k) k

/-- A277860(n) = Sum_{k=0..n-1} C(4k, 2k+1) C(2k, k) 48^(n-1-k). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, t k * 48 ^ (n - 1 - k)

/-- The partial sum `Sum_{k=0..m-1} C(4k, 2k+1) C(2k, k) / 48^k` as a rational number. -/
def S (m : ℕ) : ℚ := ∑ k ∈ Finset.range m, (t k : ℚ) / 48 ^ k

/-- Congruence of rationals modulo `p^e`: the difference is `p^e * u / v` with `p ∤ v`. -/
def QCong (x y : ℚ) (p e : ℕ) : Prop :=
  ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x - y = (p : ℚ) ^ e * u / v

theorem main :
    (∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 0 < n →
      QCong ((S (p * n) - (legendreSym 3 (p : ℤ) : ℚ) * S n) * 48 ^ n /
          (((p * n : ℕ) : ℚ) ^ 2 * (Nat.choose (4 * n) (2 * n) : ℚ) * (Nat.choose (2 * n) n : ℚ)))
        (5 / 3 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      QCong (a p : ℚ) (5 / 12 * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3) := by
  sorry

end OMA.S_oeis_a277860

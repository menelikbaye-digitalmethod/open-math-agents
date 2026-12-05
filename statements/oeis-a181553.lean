import Mathlib

/-!
# OEIS A181553: coefficient of x^n in (x^2 + 98x + 1)^n

Source: https://oeis.org/A181553
Credit: Sudharsan Rajendiran

A181553(n) (offset 0) is the coefficient of `x^n` in `(x^2 + 98x + 1)^n`, i.e.
`a(n) = Sum_{k=0..floor(n/2)} binomial(n, 2k) binomial(2k, k) 98^(n-2k)`.
Zhi-Wei Sun conjectured (Jan 2011):
1. `Sum_{k>=0} (40k + 3) a(k) binomial(4k, 2k) binomial(2k, k)/112^(2k) = 70 sqrt(21)/(9 Pi)`;
2. `2n(2n + 1) binomial(2n, n)` divides
   `Sum_{k=0..n-1} (40k + 3) a(k) binomial(4k, 2k) binomial(2k, k) 112^(2(n-1-k))` for `n ≥ 2`;
3. for any prime `p ≠ 2, 7`,
   `Sum_{k=0..p-1} (40k + 3) a(k) binomial(4k, 2k) binomial(2k, k)/112^(2k)
    ≡ p (-21/p) (5 - 2 (-2/p)) (mod p^2)`;
4. for any prime `p ≡ 1, 3 (mod 8)` with `p = x^2 + 2y^2` (`x, y` integers),
   `Sum_{k=0..p-1} a(k) binomial(4k, 2k) binomial(2k, k)/112^(2k) ≡ (7/p)(4x^2 - 2p) (mod p^2)`.
We state all four as a conjunction.

Conventions: `(a/p)` is the Legendre (Jacobi) symbol `jacobiSym a p`. Congruence of rationals
`q ≡ r (mod N)` means `q - r = N s` with `s` a rational whose denominator is coprime to `N`
(`ModEqQ`); for `p ≠ 2, 7` the denominators `112^(2k)` are coprime to `p`. In claim 4 the
representation `p = x^2 + 2 y^2` is any one (`x^2` is determined by `p`).
-/

namespace OMA.S_oeis_a181553

/-- A181553(n) = `Sum_k binomial(n, 2k) binomial(2k, k) 98^(n-2k)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k * 98 ^ (n - 2 * k)

/-- `binomial(4k, 2k) binomial(2k, k)`. -/
def c (k : ℕ) : ℕ := (4 * k).choose (2 * k) * (2 * k).choose k

/-- Congruence of rationals modulo `N`. -/
def ModEqQ (q r : ℚ) (N : ℕ) : Prop := ∃ s : ℚ, q - r = N * s ∧ Nat.Coprime s.den N

theorem main :
    HasSum (fun k : ℕ => (40 * k + 3 : ℝ) * a k * c k / 112 ^ (2 * k))
        (70 * Real.sqrt 21 / (9 * Real.pi)) ∧
      (∀ n : ℕ, 2 ≤ n →
        (2 * n * (2 * n + 1) * (2 * n).choose n) ∣
          ∑ k ∈ Finset.range n, (40 * k + 3) * a k * c k * 112 ^ (2 * (n - 1 - k))) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 7 →
        ModEqQ (∑ k ∈ Finset.range p, (40 * k + 3 : ℚ) * a k * c k / 112 ^ (2 * k))
          ((p : ℚ) * jacobiSym (-21) p * (5 - 2 * jacobiSym (-2) p)) (p ^ 2)) ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 →
        ModEqQ (∑ k ∈ Finset.range p, (a k : ℚ) * c k / 112 ^ (2 * k))
          ((jacobiSym 7 p : ℚ) * (4 * (x : ℚ) ^ 2 - 2 * p)) (p ^ 2)) := by
  sorry

end OMA.S_oeis_a181553

import Mathlib

/-!
# OEIS A268137: a(n) = (1/n) Sum_{k=0..n-1} A001850(k) A245769(k)

Source: https://oeis.org/A268137
Credit: Sudharsan Rajendiran

A268137(n) (offset 1) is `(1/n) * Sum_{k=0..n-1} A001850(k) * A245769(k)`, where
`A001850(k) = Sum_{j=0..k} binomial(k, j) binomial(k+j, j)` (central Delannoy numbers) and
`A245769(k) = Sum_{j=0..k} binomial(k, j) binomial(k+j, j)/(2j-1)`. Part (i) of the conjecture in
the entry (Zhi-Wei Sun) states: all the terms are odd integers, and for any prime `p`, if
`p ≡ 3 (mod 4)` then `a(p) ≡ -5 (mod p^2)`, otherwise `a(p) ≡ -1 (mod p)`. We state part (i);
part (ii), about polynomial analogues, is not stated.

Conventions: the values are computed in `ℚ` (`2j - 1` is the rational number, equal to `-1` for
`j = 0`); a congruence `a(p) ≡ c (mod q)` for the integer `a(p)` is written `a p = c + q * m` for
some integer `m`.
-/

namespace OMA.S_oeis_a268137

/-- A001850(k), the central Delannoy number. -/
def D (k : ℕ) : ℚ := ∑ j ∈ Finset.range (k + 1), ((k.choose j * (k + j).choose j : ℕ) : ℚ)

/-- A245769(k) = Sum_{j=0..k} binomial(k, j) binomial(k+j, j)/(2j-1). -/
def R (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), ((k.choose j * (k + j).choose j : ℕ) : ℚ) / (2 * (j : ℚ) - 1)

/-- A268137(n) = (1/n) Sum_{k=0..n-1} A001850(k) A245769(k). -/
def a (n : ℕ) : ℚ := (∑ k ∈ Finset.range n, D k * R k) / n

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, Odd m ∧ a n = m) ∧
    ∀ p : ℕ, p.Prime →
      (p % 4 = 3 → ∃ m : ℤ, a p = -5 + (p : ℚ) ^ 2 * m) ∧
      (p % 4 ≠ 3 → ∃ m : ℤ, a p = -1 + (p : ℚ) * m) := by
  sorry

end OMA.S_oeis_a268137

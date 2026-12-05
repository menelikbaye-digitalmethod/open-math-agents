import Mathlib

/-!
# On a_n(x)=sum_{i,j=0}^n binom(n,i)^2 binom(n,j)^2 binom(i+j,i) x^{i+j} (I)

Source: https://mathoverflow.net/questions/491655
Credit: @JeremyDevs

Question (MathOverflow 491655, Zhi-Wei Sun, 2025). Let
`a_n(x) = ∑_{i,j=0}^n binom(n,i)^2 binom(n,j)^2 binom(i+j,i) x^{i+j}` (so `a_n(1)` is the `n`-th
Apéry number). Conjecture. Let `p` be an odd prime. Then `∑_{n=0}^{p-1} a_n(2)` is congruent
modulo `p^2` to `4x^2 - 2p` if `p ≡ 1, 9 (mod 20)` and `p = x^2 + 5y^2`; to `2x^2 - 2p` if
`p ≡ 3, 7 (mod 20)` and `2p = x^2 + 5y^2`; and to `0` if `p ≡ 11, 13, 17, 19 (mod 20)`. When
`p ≡ 1, 3, 7, 9 (mod 20)`, we also have `∑_{n=0}^{p-1} (8n+5) a_n(2) ≡ 0 (mod p)`.

`main` states the whole conjecture.

Conventions:
* `a n` is the integer `a_n(2)`; the congruences are `Int.ModEq`, and the first two cases are
  stated for all integers `x, y` with the given representation.
-/

namespace OMA.S_mo_491655

/-- `a_n(2) = ∑_{i,j=0}^n binom(n,i)^2 binom(n,j)^2 binom(i+j,i) 2^{i+j}`. -/
def a (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)

/-- Sun's conjecture on `∑_{n<p} a_n(2)` modulo `p^2` and `∑_{n<p} (8n+5) a_n(2)` modulo `p`. -/
theorem main : ∀ p : ℕ, p.Prime → Odd p →
    (∀ x y : ℤ, (p % 20 = 1 ∨ p % 20 = 9) → (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ∑ n ∈ Finset.range p, a n ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ x y : ℤ, (p % 20 = 3 ∨ p % 20 = 7) → 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ∑ n ∈ Finset.range p, a n ≡ 2 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
    ((p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →
      ∑ n ∈ Finset.range p, a n ≡ 0 [ZMOD (p : ℤ) ^ 2]) ∧
    ((p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9) →
      ∑ n ∈ Finset.range p, (8 * (n : ℤ) + 5) * a n ≡ 0 [ZMOD (p : ℤ)]) := by
  sorry

end OMA.S_mo_491655

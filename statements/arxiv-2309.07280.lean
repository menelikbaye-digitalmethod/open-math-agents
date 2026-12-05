import Mathlib

/-!
# Reduced fractions with odd greedy expansion of length 2

Source: Joel Louwsma and Joseph Martino, *Rational numbers with odd greedy expansion of fixed
length*, https://arxiv.org/abs/2309.07280, Theorem 2.3.

## The problem (as the source states it)

Given a positive rational number `n/d` with `d` odd, its odd greedy expansion starts with the
largest odd denominator unit fraction at most `n/d`, adds the largest odd denominator unit
fraction so the sum is at most `n/d`, and continues as long as the sum is less than `n/d`. It is
an open question whether this expansion always has finitely many terms. The paper determines,
for a fixed numerator, the fractions whose expansion has length `2`:

> Theorem 2.3. Let `n` be an even positive integer. The fractions in reduced form with
> numerator `n` that have odd greedy expansion of length 2 are exactly those of the form
> `n / (n ∏_{i=1}^s p_i^{⌈v_{p_i}(r)/2⌉} (1 + 2t) − r)`, where `r` is any odd positive integer
> that is coprime to `n` and less than `2n`, where `p_1, …, p_s` are the prime divisors of `r`,
> and where `t` is any nonnegative integer.

## Formalization notes

* **First greedy step.** For `q > 0`, the first denominator is the least odd positive integer
  `x` with `1/x ≤ q` (`IsFirstOddGreedy q x`); the largest odd-denominator unit fraction at most
  `q` is `1/x`.
* **Length 2.** The expansion has length exactly `2` when the remainder `q − 1/x₁` after the
  first step is itself a unit fraction `1/x₂` with `x₂` odd: then `1/x₂ ≠ 0`, so the expansion does
  not stop after one term, the second greedy denominator is `x₂` (the least odd `y` with
  `1/y ≤ 1/x₂` is `x₂`), and the sum then equals `q`, so the expansion stops. Conversely an
  expansion of length `2` has this shape. `OddGreedyLengthTwo q` states this.
* **Reduced fractions with numerator `n`.** These are the rationals `n/d` with `d` a positive
  natural number coprime to `n`.
* **The exponent.** `⌈v_p(r)/2⌉ = (v_p(r) + 1) / 2` in natural-number division, and
  `radHalf r = ∏_{p ∣ r prime} p^{⌈v_p(r)/2⌉}` uses `Nat.primeFactors` and `Nat.factorization`.
* **The denominator** `n · radHalf r · (1 + 2t) − r` is written in `ℤ`, so no truncated
  subtraction occurs; `d` is a natural number, so this value is in particular positive.
-/

namespace OMA.S_arxiv_2309_07280

/-- `x` is the first denominator of the odd greedy expansion of `q`: the least odd positive
integer with `1/x ≤ q`. -/
def IsFirstOddGreedy (q : ℚ) (x : ℕ) : Prop :=
  Odd x ∧ (1 : ℚ) / x ≤ q ∧ ∀ y : ℕ, Odd y → (1 : ℚ) / y ≤ q → x ≤ y

/-- The odd greedy expansion of `q` has length exactly `2`: after the first greedy term `1/x₁`
the remainder is the unit fraction `1/x₂` with `x₂` odd. -/
def OddGreedyLengthTwo (q : ℚ) : Prop :=
  ∃ x₁ x₂ : ℕ, IsFirstOddGreedy q x₁ ∧ Odd x₂ ∧ q - 1 / (x₁ : ℚ) = 1 / (x₂ : ℚ)

/-- `∏_{p ∣ r prime} p^{⌈v_p(r)/2⌉}`. -/
def radHalf (r : ℕ) : ℕ :=
  ∏ p ∈ r.primeFactors, p ^ ((r.factorization p + 1) / 2)

/-- Theorem 2.3 of Louwsma–Martino (arXiv:2309.07280). -/
theorem main :
    ∀ n : ℕ, 0 < n → Even n → ∀ d : ℕ, 0 < d → Nat.Coprime n d →
      (OddGreedyLengthTwo ((n : ℚ) / d) ↔
        ∃ r t : ℕ, Odd r ∧ r < 2 * n ∧ Nat.Coprime r n ∧
          (d : ℤ) = (n : ℤ) * radHalf r * (1 + 2 * t) - r) := by
  sorry

end OMA.S_arxiv_2309_07280

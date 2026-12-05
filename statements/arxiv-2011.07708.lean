import Mathlib

/-!
# Two base-p digit-sum identities (valuations of consecutive integers, and a ceiling identity)

Source: https://arxiv.org/abs/2011.07708, Lemma 8.7 and Lemma 8.8 (Nha Xuan Truong,
"An explicit computation of the Hecke operator and the ghost conjecture")

Let p be a prime and let Dig(m) be the sum of the digits of m in base p.

* Lemma 8.7: for integers m₂ > m₁ > 0, the sum of the p-adic valuations of the integers i with
  m₁ < i ≤ m₂ equals ((m₂ - Dig(m₂)) - (m₁ - Dig(m₁))) / (p - 1).
* Lemma 8.8: for positive integers n, m with p n > m,
  p ⌈m / p⌉ + Dig(n - ⌈m / p⌉) = m + Dig(p n - m).

The statement is the conjunction of the two lemmas. These are auxiliary lemmas of the paper
(used for its slope bound, Theorem 8.2); the ghost conjecture itself is not what is stated here.

Modelling notes: the paper works with p = 5 in the surrounding section but states both lemmas
for p, so they are stated for every prime p. Lemma 8.7 is stated in ℚ, so the division by p - 1
is exact division. In Lemma 8.8 the ceiling is `Nat.ceil` of the rational number m / p, and the
subtractions are natural-number subtractions; they are not truncated, since p n > m gives
⌈m / p⌉ ≤ n.
-/

namespace OMA.S_arxiv_2011_07708

/-- `Dig p m` is the sum of the digits of `m` in base `p`. -/
def Dig (p m : ℕ) : ℕ := (Nat.digits p m).sum

theorem main : ∀ p : ℕ, p.Prime →
    (∀ m₁ m₂ : ℕ, 0 < m₁ → m₁ < m₂ →
      ((∑ i ∈ Finset.Ioc m₁ m₂, padicValNat p i : ℕ) : ℚ) =
        (((m₂ : ℚ) - Dig p m₂) - ((m₁ : ℚ) - Dig p m₁)) / ((p : ℚ) - 1)) ∧
    (∀ n m : ℕ, 0 < n → 0 < m → m < p * n →
      p * ⌈(m : ℚ) / p⌉₊ + Dig p (n - ⌈(m : ℚ) / p⌉₊) = m + Dig p (p * n - m)) := by
  sorry

end OMA.S_arxiv_2011_07708

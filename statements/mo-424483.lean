import Mathlib

/-!
# Counting coprime pairs (i, floor(n/i)) via Moebius inversion

Source: https://mathoverflow.net/questions/424483
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Let f(n) be the number of i in [1, n] with gcd(i, floor(n/i)) = 1. The question derives,
for every 1 <= j <= n, the decomposition (splitting the range at floor(n/(j+1)) and
applying Moebius inversion on the part floor(n/i) <= j)
  f(n) = #{i <= floor(n/(j+1)) : gcd(i, floor(n/i)) = 1}
         + sum_{d=1}^{j} mu(d) sum_{x=1}^{floor(j/d)} (floor(n/(x d d)) - floor(n/((x d + 1) d))).
We formalize this identity (with the Moebius function of Mathlib) only for the finite range
1 <= j <= n <= 40. The general identity, the constant c ~ 0.7883 and the closed-form
question are not formalized.
-/

namespace OMA.S_mo_424483

/-- `f n` = number of `i ∈ [1, n]` with `gcd i ⌊n/i⌋ = 1`. -/
def f (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun i => Nat.gcd i (n / i) = 1).card

theorem main : ∀ n ∈ Finset.Icc (1 : ℕ) 40, ∀ j ∈ Finset.Icc (1 : ℕ) n,
    (f n : ℤ) =
      (((Finset.Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℤ) +
      ∑ d ∈ Finset.Icc 1 j, ArithmeticFunction.moebius d *
        ∑ x ∈ Finset.Icc 1 (j / d),
          ((n / (x * d * d) : ℕ) - (n / ((x * d + 1) * d) : ℕ) : ℤ) := by
  sorry

end OMA.S_mo_424483

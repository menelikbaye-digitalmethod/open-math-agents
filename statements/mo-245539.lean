import Mathlib

/-!
# The denominator comparison in Iwaniec's shifted sieve

Source: https://mathoverflow.net/questions/245539
Credit: @harryxo

The question concerns the last display in the proof of the lower-bound case
of Lemma 1 in Iwaniec's On the Problem of Jacobsthal, pp. 227–228.
For a shift ℓ from the divisors of Q to the divisors of P, it asks why
replacing the factors f(q) − 1 by g(ℓ(q)) − 1 gives a lower bound.

Formalization notes:
* Q and P are squarefree. The multiplicative divisor correspondence ℓ is
  represented by a bijection of their divisor sets which restricts to a
  bijection of the prime factors of d and ℓ(d) for each d dividing Q.
  On squarefree numbers, a prime-factor set determines its divisor by multiplication.
* The numerator δ(m) is the divisor sum of the real sieve weights λ. The
  lower-bound sieve condition bounds this sum above by the corresponding
  Möbius divisor sum.
* The densities are multiplicative arithmetic functions. The shift
  satisfies g(ℓ(d)) ≤ f(d) on divisors of Q. Strict positivity of g(p) − 1
  on the prime divisors of P gives the domain of the displayed quotients.
* The two conclusions are the inequality in the question and its
  reindexing equality. A disproof would give admissible data for which
  one of these comparisons fails.
-/

open scoped BigOperators

namespace OMA.S_mo_245539

def divisorWeight (weights : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ m.divisors, weights n

theorem main : ∀ (P Q : ℕ) (ℓ : ℕ → ℕ)
    (f g : ArithmeticFunction ℝ) (weights : ℕ → ℝ),
    Squarefree P → Squarefree Q →
    Set.BijOn ℓ (↑Q.divisors : Set ℕ) (↑P.divisors : Set ℕ) →
    (∀ d ∈ Q.divisors,
      Set.BijOn ℓ (↑d.primeFactors : Set ℕ) (↑(ℓ d).primeFactors : Set ℕ)) →
    f.IsMultiplicative → g.IsMultiplicative →
    (∀ d ∈ Q.divisors, g (ℓ d) ≤ f d) →
    (∀ p ∈ P.primeFactors, 1 < g p) →
    (∀ m ∈ P.divisors, divisorWeight weights m ≤
      ∑ n ∈ m.divisors, (ArithmeticFunction.moebius n : ℝ)) →
    (∑ d ∈ Q.divisors, divisorWeight weights (ℓ d) / (∏ q ∈ d.primeFactors, (g (ℓ q) - 1))) ≤
      (∑ d ∈ Q.divisors, divisorWeight weights (ℓ d) / (∏ q ∈ d.primeFactors, (f q - 1))) ∧
    (∑ d ∈ Q.divisors, divisorWeight weights (ℓ d) / (∏ q ∈ d.primeFactors, (g (ℓ q) - 1))) =
      (∑ n ∈ P.divisors, divisorWeight weights n / (∏ p ∈ n.primeFactors, (g p - 1))) := by
  sorry

end OMA.S_mo_245539

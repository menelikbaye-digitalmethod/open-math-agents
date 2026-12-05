import Mathlib

/-!
# Markov triples satisfy ab < c - 1

Source: https://arxiv.org/abs/2208.10595, the claim ab < c - 1 inside the proof of
Theorem 1.9 (Kristin DeVleming and David Stapleton, Smooth limits of plane curves of prime
degree and Markov numbers)

A Markov triple is a triple of positive integers (a, b, c) with a^2 + b^2 + c^2 = 3abc. In the
proof of Theorem 1.9 the paper shows that if (a, b, c) is a Markov triple in non-decreasing
order a ≤ b ≤ c with c > 2 (that is, other than (1, 1, 1) and (1, 1, 2)), then ab < c - 1.
This inequality is the number-theoretic input to the paper's gonality argument for
Theorem 1.9 (and hence Theorem A).

Modelling notes: the claim is not a separately numbered lemma of the paper. The inequality
ab < c - 1 is written as a * b + 1 < c to avoid truncated subtraction on natural numbers.
Positivity of b and c follows from 0 < a and the ordering. The paper's Conjecture C (any
smooth limit of plane curves of prime non-Markov degree is planar) is not stated here.
-/

namespace OMA.S_arxiv_2208_10595

theorem main : ∀ a b c : ℕ, 0 < a → a ≤ b → b ≤ c →
    a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → 2 < c → a * b + 1 < c := by
  sorry

end OMA.S_arxiv_2208_10595

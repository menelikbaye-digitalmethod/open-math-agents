import Mathlib

/-!
# A closed formula for linear exponential sums

For the degree-one case mentioned in the question, the inclusive sum from
N through N+M is a geometric sum. The parameter c may be taken to be
2πi times a real slope; the formula assumes its exponential is not 1.
The question asks about efficient computation in higher degrees.

Source: https://mathoverflow.net/questions/58182
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_58182

theorem main : ∀ (c : ℂ) (N M : ℕ), Complex.exp c ≠ 1 →
  (∑ k ∈ Finset.Ico N (N+M+1), Complex.exp ((k : ℂ)*c)) =
    ((Complex.exp c)^(N+M+1) - (Complex.exp c)^N)/(Complex.exp c - 1) := by sorry

end OMA.S_mo_58182
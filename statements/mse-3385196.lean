import Mathlib

/-!
# Failure of a uniform denominator for Kulczynski similarity

Source: https://math.stackexchange.com/questions/3385196
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The Kulczynski similarity does not have property (iii). For every
positive integer S, the pair (1, 2S) gives a nonintegral value of S
divided by the similarity.
-/

namespace OMA.S_mse_3385196

def similarity (a b : ℕ) : ℚ :=
  ((a:ℚ)+b)*(Nat.gcd a b:ℚ)/(2*(a:ℚ)*b)

theorem main : ∀ (S : ℕ) (hS : 0 < S),
    ∀ k : ℕ, (S:ℚ)/similarity 1 (2*S) ≠ k := by
  sorry

end OMA.S_mse_3385196

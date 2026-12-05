import Mathlib

namespace OMA.S_arxiv_2510_07939

def IsSumOfFourSquares (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

theorem main : ∀ n : ℕ, IsSumOfFourSquares n := by sorry

end OMA.S_arxiv_2510_07939

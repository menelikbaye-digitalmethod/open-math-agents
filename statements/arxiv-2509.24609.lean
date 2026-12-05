import Mathlib

namespace OMA.S_arxiv_2509_24609

/-- A natural number is a sum of four squares when it can be written as the
sum of the squares of four natural numbers. -/
def IsSumOfFourSquares (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

theorem main : ∀ n : ℕ, IsSumOfFourSquares n := by sorry

end OMA.S_arxiv_2509_24609

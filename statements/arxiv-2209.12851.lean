import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace OMA.S_arxiv_2209_12851

/-- Diagonal intersection numbers in the construction of Theorem 2.1,
listed along the increasing Farey path. A blow-up inserts a sphere of
square one and raises the squares of the two incident spheres by one. -/
inductive FareySquares : ℕ → List ℕ → Prop
  | initial : FareySquares 1 [1, 1, 1]
  | blowUp {n : ℕ} {left right : List ℕ} {a b : ℕ} :
      FareySquares n (left ++ a :: b :: right) →
      FareySquares (n + 1) (left ++ (a + 1) :: 1 :: (b + 1) :: right)

/-- Proposition 4.1 in the self-intersection model of the blow-up construction. -/
theorem main : ∀ (n : ℕ) (squares : List ℕ),
    FareySquares n squares → squares.sum = 3 * n := by
  sorry

end OMA.S_arxiv_2209_12851

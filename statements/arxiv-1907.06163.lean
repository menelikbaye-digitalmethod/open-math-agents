import Mathlib

namespace OMA.S_arxiv_1907_06163

def polynomial (a b x y z : ℤ) : ℤ :=
  x * (x - y) + a * (y - z) + b * x

/-- Every finite coloring admits infinitely many distinct sets of solution coordinates. -/
def PartitionRegular (a b : ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ color : ℕ → Fin r, ∀ B : ℕ,
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
      color x = color y ∧ color y = color z ∧ polynomial a b x y z = 0

/-- The second polynomial in Problem 2.23 of https://arxiv.org/html/1907.06163. -/
theorem main :
    ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → PartitionRegular a b := by
  sorry

end OMA.S_arxiv_1907_06163

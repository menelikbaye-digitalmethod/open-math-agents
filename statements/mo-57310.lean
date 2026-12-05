import Mathlib

namespace OMA.S_mo_57310

/-- The (2,4,4) triangle-group relations admit an action on ℤ² with
infinite image. Here a is half-turn about the origin and b is a quarter-turn
about (1/2,1/2); the word ab² translates by (−1,−1), so its powers are
distinct. This supplies one infinite quotient, not a classification.

Source: https://mathoverflow.net/questions/57310
Formalization: Explicit permutations satisfy the relators and the powers
of ab² move the origin by (−n,−n). -/
def a : Equiv.Perm (ℤ × ℤ) where
  toFun p := (-p.1,-p.2)
  invFun p := (-p.1,-p.2)
  left_inv := by intro ⟨x,y⟩; simp
  right_inv := by intro ⟨x,y⟩; simp

def b : Equiv.Perm (ℤ × ℤ) where
  toFun p := (1-p.2,p.1)
  invFun p := (p.2,1-p.1)
  left_inv := by intro ⟨x,y⟩; simp
  right_inv := by intro ⟨x,y⟩; simp

theorem main : a^2 = 1 ∧ b^4 = 1 ∧ (a*b)^4 = 1 ∧
    ∀ n : ℕ, ((a*b^2)^n) (0,0) = (-(n:ℤ),-(n:ℤ)) := by
  sorry

end OMA.S_mo_57310
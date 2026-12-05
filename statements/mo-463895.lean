import Mathlib

/-!
# What is the complexity / name of word search problem in linear groups?

Source: https://mathoverflow.net/questions/463895
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- The precise claim in the question: √q can be represented over ℚ by M = [[0,1],[q,0]],
  doubling the matrix size.
- Represented is read as: M squares to q times the identity, and a I + b M (the image of
  a + b √q) is zero only when a = b = 0, so ℚ(√q) arithmetic is modelled faithfully.
- q ranges over all rationals.
-/

namespace OMA.S_mo_463895

/-- The matrix representing `√q`. -/
def M (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; q, 0]

theorem main :
    ∀ q : ℚ, M q ^ 2 = q • (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∀ a b : ℚ, a • (1 : Matrix (Fin 2) (Fin 2) ℚ) + b • M q = 0 → a = 0 ∧ b = 0 := by
  sorry

end OMA.S_mo_463895

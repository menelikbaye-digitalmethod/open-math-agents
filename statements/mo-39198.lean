import Mathlib

/-!
# The two-color Rado number of x + y = z

For the equation x + y - z = 0 from the class considered in the question,
the two-color Rado number is 5: every two-coloring of {1,...,5} has a
monochromatic solution, while a coloring of {1,...,4} avoids one.
We represent the integer i by the index i - 1 of a finite type.

Source: https://mathoverflow.net/questions/39198
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_39198

theorem main :
    (∀ color : Fin 5 → Bool, ∃ x y z : Fin 5,
      (x.val + 1) + (y.val + 1) = z.val + 1 ∧
      color x = color y ∧ color y = color z) ∧
    (∃ color : Fin 4 → Bool, ∀ x y z : Fin 4,
      (x.val + 1) + (y.val + 1) = z.val + 1 →
      ¬ (color x = color y ∧ color y = color z)) := by sorry

end OMA.S_mo_39198
import Mathlib

/-!
# Schur's theorem for two colors on the first five positive integers
The question cites Schur's theorem. This finite instance says that any
2-coloring of {1,2,3,4,5} contains a monochromatic sum triple; the Fin 5
indices represent the integers 1 through 5.

Source: https://mathoverflow.net/questions/286821
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_286821

theorem main : ∀ c : Fin 5 → Bool, ∃ x y z : Fin 5,
    x.val + 1 + (y.val + 1) = z.val + 1 ∧ c x = c y ∧ c y = c z := by sorry

end OMA.S_mo_286821
import Mathlib

/-!
# The kernel of the tetrahedron boundary matrix over F₂
The question notes that the tetrahedron's 2-boundary matrix has matroid
U₃,₄. Label a face by its omitted vertex f; edge {i,j} is in that face
exactly when f differs from both i and j. The resulting boundary matrix
has kernel consisting precisely of constant coefficient vectors. Thus the
only nonempty dependence among its four columns uses all four faces.

Source: https://mathoverflow.net/questions/85443
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_85443

theorem main : ∀ c : Fin 4 → ZMod 2,
    (∀ i j : Fin 4, i ≠ j → (∑ f : Fin 4, if f ≠ i ∧ f ≠ j then c f else 0) = 0) ↔
      (∀ f : Fin 4, c f = c 0) := by sorry

end OMA.S_mo_85443
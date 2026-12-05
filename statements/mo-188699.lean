import Mathlib

/-!
# A nonabelian group is not an image of an abelian group
For d = 1, the groups appearing in the question's subdirect product are
cyclic, hence abelian. This establishes the obstruction that the finite
symmetric group on three points cannot be a quotient of an abelian group.

Source: https://mathoverflow.net/questions/188699
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_188699

theorem main : ∀ (G : Type*) [CommGroup G] (f : G →* Equiv.Perm (Fin 3)),
    ¬ Function.Surjective f := by sorry

end OMA.S_mo_188699
import Mathlib

/-! # MathOverflow 504932: lifting functors from representables to representing objects
Reading taken: the first precise question, "do different choices of representing objects lead to
isomorphic functors?", asked about the passage from (*) to (***).
In (*) the assignment N to (P to Bil(M x N, P)) is contravariant in N, so (*) is a functor
F from the opposite of C to Fun(D, Sets), each value of which is corepresentable
(isomorphic to h_Y = Hom(Y, -), the convention of the source).
A functor (***) obtained from choices of representing objects is a functor G : C to D such that
N to h_(G N) is naturally isomorphic to F.
The statement says: such a G exists, and any two such functors are naturally isomorphic.
C and D are arbitrary categories in arbitrary universes; Sets is the universe of the morphisms of D.
The open-ended request for an economical construction is not formalized.
-/

namespace OMA.S_mo_504932

open CategoryTheory

universe v₁ v₂ u₁ u₂

theorem main : ∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (F : Cᵒᵖ ⥤ D ⥤ Type v₂),
    (∀ X : Cᵒᵖ, ∃ Y : D, Nonempty (coyoneda.obj (Opposite.op Y) ≅ F.obj X)) →
      (∃ G : C ⥤ D, Nonempty (G.op ⋙ coyoneda ≅ F)) ∧
      (∀ G G' : C ⥤ D, Nonempty (G.op ⋙ coyoneda ≅ F) →
        Nonempty (G'.op ⋙ coyoneda ≅ F) → Nonempty (G ≅ G')) := by
  sorry

end OMA.S_mo_504932

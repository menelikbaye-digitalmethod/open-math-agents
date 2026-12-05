import Mathlib

/-! # Homological algebra is linearized homotopical algebra?
Source: https://mathoverflow.net/questions/194106

For simplicial sets, linearization means applying the free abelian group
functor in every degree. It is a left adjoint, not the Dold–Kan equivalence
itself. Dold–Kan identifies the resulting additive category with nonnegative
chain complexes. The composite retains the universal property of a free
linearization, expressed below by its adjunction.
-/

open CategoryTheory
universe u
namespace OMA.S_mo_194106

/-- Degreewise free abelian groups, followed by Dold–Kan, give a functor
from arbitrary simplicial sets to nonnegative chain complexes; its right
adjoint forgets the abelian groups after applying inverse Dold–Kan. -/
theorem main :
    Nonempty (AddCommGrpCat.free.{u} ⊣ forget AddCommGrpCat.{u}) ∧
    ∃ e : SimplicialObject AddCommGrpCat.{u} ≌ ChainComplex AddCommGrpCat.{u} ℕ,
      Nonempty ((((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) AddCommGrpCat.{u}).obj
        AddCommGrpCat.free) ⋙ e.functor) ⊣
        (e.inverse ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
          (forget AddCommGrpCat.{u}))) := by
  sorry

end OMA.S_mo_194106

import Mathlib
/-! # Finitely presented categories and limits
Source: https://mathoverflow.net/questions/201838

A finite product-shaped graph with an additional competing cone. No choice
of relations on parallel paths makes the designated cone a product.
-/
namespace OMA.S_mo_201838
open CategoryTheory CategoryTheory.Limits
inductive Vertex | T | A | B | P | C
  deriving DecidableEq
open Vertex
instance : Fintype Vertex := ⟨{T,A,B,P,C}, by intro x; cases x <;> simp⟩
instance graph : Quiver Vertex where
  Hom x y := PLift (((x = P ∨ x = C) ∧ (y = A ∨ y = B)) ∨ (x ≠ T ∧ y = T))
def pa : Quiver.Path P A := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩
def pb : Quiver.Path P B := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩
theorem main : ∀ r : HomRel (Paths Vertex),
    ¬ Nonempty (IsLimit (BinaryFan.mk ((CategoryTheory.Quotient.functor r).map pa)
      ((CategoryTheory.Quotient.functor r).map pb))) := by sorry
end OMA.S_mo_201838

import Mathlib
/-! # Proving the Special Adjoint Functor Theorem from the general Adjoint Functor Theorem
https://mathoverflow.net/questions/25793 -/
namespace OMA.S_mo_25793
open CategoryTheory CategoryTheory.Limits
universe v u w
def Intersects {D : Type u} [Category.{v} D] {C : Type w} [Category.{v} C] (G : D ⥤ C) :=
 ∀ (P : D) (S : ∀ A : D, (A ⟶ P) → Prop), (∀ A f, S A f → Mono f) →
 ∃ (M : D) (m : M ⟶ P), Mono m ∧ (∀ A f, S A f → ∃ k : M ⟶ A, k ≫ f = m) ∧
 (∀ (T : D) (t : T ⟶ P), (∀ A f, S A f → ∃ k : T ⟶ A, k ≫ f = t) → ∃ k : T ⟶ M, k ≫ m = t) ∧
 (∀ (T : C) (t : T ⟶ G.obj P), (∀ A f, S A f → ∃ k : T ⟶ G.obj A, k ≫ G.map f = t) → ∃ k : T ⟶ G.obj M, k ≫ G.map m = t)
theorem main : ∀ {D : Type u} [Category.{v} D] {C : Type w} [Category.{v} C] [HasLimits D] (G : D ⥤ C) [PreservesLimits G], Intersects G → ∀ {I : Type v} (Q : I → D), (∀ {A B : D} (f g : A ⟶ B), (∀ i (h : B ⟶ Q i), f ≫ h = g ≫ h) → f = g) → ∀ c : C, ∃ (J : Type v) (R : J → D) (r : ∀ j, c ⟶ G.obj (R j)), ∀ (X : D) (a : c ⟶ G.obj X), ∃ (j : J) (h : R j ⟶ X), r j ≫ G.map h = a := by sorry
end OMA.S_mo_25793

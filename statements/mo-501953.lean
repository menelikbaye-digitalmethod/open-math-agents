import Mathlib

/-! # Can we consider categories as structures following Bourbaki's definition?
Source: https://mathoverflow.net/questions/501953

Use two base sets: the given object set and one set for all arrows. The four
relations are an element of P(A × C) × P(A × C) × P(C × A) × P(A × A × A).
The equivalence indexes the entire arrow base by the original typed arrows.
-/
namespace OMA.S_mo_501953
open CategoryTheory
universe u v

theorem main : ∀ (C : Type u) [Category.{v} C],
  ∃ (A : Type (max u v)) (e : (Σ X Y : C, X ⟶ Y) ≃ A)
    (s t : Set (A × C)) (i : Set (C × A)) (m : Set (A × A × A)),
    (∀ a X, (a,X) ∈ s ↔ (e.symm a).1 = X) ∧
    (∀ a Y, (a,Y) ∈ t ↔ (e.symm a).2.1 = Y) ∧
    (∀ X a, (X,a) ∈ i ↔ a = e ⟨X,X,𝟙 X⟩) ∧
    (∀ a b c, (a,b,c) ∈ m ↔ ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
      a = e ⟨X,Y,f⟩ ∧ b = e ⟨Y,Z,g⟩ ∧ c = e ⟨X,Z,f ≫ g⟩) ∧
    (∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z),
      (e ⟨X,Y,f⟩, e ⟨Y,Z,g⟩, e ⟨X,Z,h⟩) ∈ m ↔ f ≫ g = h) := by sorry
end OMA.S_mo_501953

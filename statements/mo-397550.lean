import Mathlib

/-!
# Good morphisms of topological spaces for lifting against terminal maps

Source: https://mathoverflow.net/questions/397550

The question asks for a description of good morphisms, including in the category
of topological spaces. The theorem states that these are exactly the injective
continuous maps. A disproof would exhibit a discrepancy between the two properties.

Formalization notes:
* The terminal space is a point and the binary coproduct is the topological
  disjoint union. The quantifiers include empty spaces.
* A commutative square against the terminal map of A consists of a continuous
  map g from A to X and a point y of Y with f (g a) = y for every a in A. A
  lift consists of a point x over y such that g is constantly x.
* The theorem addresses the question's first definition of goodness in Top.
  It uses the usual coproduct without any fibrant replacement.
-/

namespace OMA.S_mo_397550

universe u

/-- Right lifting against the unique map from A to a point. -/
def LiftsAgainstTerminal {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Type u) [TopologicalSpace A] : Prop :=
  ∀ (g : C(A, X)) (y : Y), (∀ a : A, f (g a) = y) →
    ∃ x : X, f x = y ∧ ∀ a : A, g a = x

theorem main : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
    (∀ (A B : Type u) [TopologicalSpace A] [TopologicalSpace B],
      LiftsAgainstTerminal f A → LiftsAgainstTerminal f B →
        LiftsAgainstTerminal f (A ⊕ B)) ↔ Function.Injective f := by
  sorry

end OMA.S_mo_397550

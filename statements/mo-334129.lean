import Mathlib

/-! Source: https://mathoverflow.net/questions/334129 -/

namespace OMA.S_mo_334129

def IsFunctionGraph {A B : Type*} (R : Set (A × B)) : Prop :=
  ∀ a, ∃! b, (a, b) ∈ R

def application {A B : Type*} (R : Set (A × B)) (a : A) : Set B :=
  {b | (a, b) ∈ R}

def abstraction {Γ A B : Type*} (R : Set ((Γ × A) × B)) :
    Set (Γ × Set (A × B)) :=
  {p | p.2 = {q | ((p.1, q.1), q.2) ∈ R}}

/-- In the set interpretation of typed lambda calculus, application is the relational image of a singleton along a function graph. Abstraction is currying a graph by taking its sections. -/
theorem main : ∀ (Γ A B : Type*) (R : Set ((Γ × A) × B)), IsFunctionGraph R →
  IsFunctionGraph (abstraction R) ∧
  (∀ γ G, (γ, G) ∈ abstraction R → IsFunctionGraph G ∧
    ∀ a, application G a = application R (γ, a)) ∧
  ∃! S : Set (Γ × Set (A × B)), IsFunctionGraph S ∧
    ∀ γ G, (γ, G) ∈ S → ∀ a, application G a = application R (γ, a) := by sorry

end OMA.S_mo_334129

import Mathlib

/-!
# Positive boolean satisfiability problem: finding minimal solutions

Source: https://mathoverflow.net/questions/462475
Credit: @yhay81

A positive CNF system over the variables `Fin n` is a list of clauses, each clause a set of
variables (no negated literals). An assignment is identified with the set `T` of variables set
to true; it satisfies the system when every clause contains a variable of `T`. A solution `T`
is inclusion-minimal when no proper subset of `T` is a solution, and cardinal-minimal when no
solution has fewer elements.

Stated here is question QB: there is such a system with at least two inclusion-minimal
solutions that are not cardinal-minimal and at least two cardinal-minimal solutions. A comment
points to vertex cover (one clause `x ∨ y` for each edge `xy` of a graph), which gives such
systems.

Not stated here: the complexity questions QA, and the variant of QB in which the variables are
the vertices of a planar graph whose faces all have degree 4 and every clause spans a connected
subgraph (Mathlib has no notion of planar graph).
-/

namespace OMA.S_mo_462475

/-- A positive CNF system with two distinct inclusion-minimal solutions that are not
cardinal-minimal and two distinct cardinal-minimal solutions. -/
theorem main :
    ∃ (n : ℕ) (C : List (Finset (Fin n))) (T₁ T₂ U₁ U₂ : Finset (Fin n)),
      T₁ ≠ T₂ ∧ U₁ ≠ U₂ ∧
      -- `T₁` and `T₂` are solutions of minimum cardinality
      (∀ c ∈ C, (c ∩ T₁).Nonempty) ∧ (∀ c ∈ C, (c ∩ T₂).Nonempty) ∧
      (∀ S : Finset (Fin n), (∀ c ∈ C, (c ∩ S).Nonempty) → T₁.card ≤ S.card ∧ T₂.card ≤ S.card) ∧
      -- `U₁` and `U₂` are inclusion-minimal solutions
      (∀ c ∈ C, (c ∩ U₁).Nonempty) ∧ (∀ c ∈ C, (c ∩ U₂).Nonempty) ∧
      (∀ S : Finset (Fin n), S ⊂ U₁ → ¬ ∀ c ∈ C, (c ∩ S).Nonempty) ∧
      (∀ S : Finset (Fin n), S ⊂ U₂ → ¬ ∀ c ∈ C, (c ∩ S).Nonempty) ∧
      -- neither `U₁` nor `U₂` has minimum cardinality
      (∃ S : Finset (Fin n), (∀ c ∈ C, (c ∩ S).Nonempty) ∧ S.card < U₁.card) ∧
      (∃ S : Finset (Fin n), (∀ c ∈ C, (c ∩ S).Nonempty) ∧ S.card < U₂.card) := by
  sorry

end OMA.S_mo_462475

import Mathlib.Data.Set.Lattice

/-!
# Which sentences are "strategically preserved"?

Source: https://mathoverflow.net/questions/473435
Credit: @yhay81

The question body gives, as an example, the sentence `φ = ∃x ∀y ∃z [xRz ∧ zRy]` in one binary
relation `R`, and states that it is not preserved under arbitrary chains of models (chains in
which each structure is an induced substructure of the next). That claim is formalized here:
there are a structure `(M, R)` and an increasing sequence of subsets `A 0 ⊆ A 1 ⊆ ⋯` of `M`
such that every induced substructure `(A n, R)` satisfies `φ` but the union `⋃ n, A n` does
not. A chain of induced substructures of a common structure is written as an increasing
sequence of subsets of that structure, and `φ` is written relativized to each subset.

Not stated here: the other half of the remark, that `φ` is strategically preserved (player 2
wins the game of the question), and the questions asked, which sentences are strategically
preserved and whether a bound on quantifier alternations exists.
-/

namespace OMA.S_mo_473435

/-- The induced substructure of `(M, R)` on `X` satisfies `∃x ∀y ∃z [xRz ∧ zRy]`. -/
def Sat {M : Type} (R : M → M → Prop) (X : Set M) : Prop :=
  ∃ x ∈ X, ∀ y ∈ X, ∃ z ∈ X, R x z ∧ R z y

/-- `∃x ∀y ∃z [xRz ∧ zRy]` is not preserved under unions of chains: some chain of induced
substructures, each satisfying it, has a union that does not satisfy it. -/
theorem main :
    ∃ (M : Type) (R : M → M → Prop) (A : ℕ → Set M),
      (∀ n, A n ⊆ A (n + 1)) ∧ (∀ n, Sat R (A n)) ∧ ¬ Sat R (⋃ n, A n) := by
  sorry

end OMA.S_mo_473435

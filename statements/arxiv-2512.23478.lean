import Mathlib

/-!
# Least member of a nested set containing a root

Aleksei Ilin and Leonid Rybnikov, *Bethe subspaces and wonderful models for
toric arrangements*, Lemma 3.5.
https://arxiv.org/abs/2512.23478

The antichains of a nested family give direct sums, with each root in a sum
lying in a summand. The members containing a root form a chain and have a
unique least element whenever the family covers that root, as in the maximal
nested families used for the charts.
-/

namespace OMA.S_arxiv_2512_23478

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def Nested (roots : Set V) (S : Finset (Submodule ℂ V)) : Prop :=
  ∀ T : Finset (Submodule ℂ V), T ⊆ S →
    (∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → ¬ P ≤ Q ∧ ¬ Q ≤ P) →
    T.SupIndep id ∧ ∀ x ∈ roots, x ∈ T.sup id → ∃ P ∈ T, x ∈ P

theorem main : ∀ [Module.Finite ℂ V], ∀ (roots : Set V) (S : Finset (Submodule ℂ V)),
    Nested roots S → ∀ α : V, α ∈ roots → α ≠ 0 → (∃ P ∈ S, α ∈ P) →
    IsChain (· ≤ ·) {P : Submodule ℂ V | P ∈ S ∧ α ∈ P} ∧
      ∃! P : Submodule ℂ V, IsLeast {Q : Submodule ℂ V | Q ∈ S ∧ α ∈ Q} P := by
  sorry

end OMA.S_arxiv_2512_23478

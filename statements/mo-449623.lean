import Mathlib

/-!
# Can this order relation, defined in terms of all topological spaces, be defined in terms of the reals alone?
Source: https://mathoverflow.net/questions/449623
Credit: @Aryan-Poonacha
The first ask is whether there is any theorem that guarantees the existence
of a space such that x ≼ y if and only if x ≤_(X,T) y. The separate question
about the usual real line for terms also using meet and join is left out.
The thread had no accepted answer on 2026-11-29. Joel David Hamkins gave
the answer and disjoint-sum argument in a comment on 2023-06-26.
Only the Lean formalization is this submission's own. Finite words represent the operators,
with false for closure, true for complement, and the empty word for identity.
-/
namespace OMA.S_mo_449623

universe u

noncomputable def wordAction {X : Type u} [TopologicalSpace X] : List Bool → Set X → Set X
  | [], A => A
  | false :: w, A => closure (wordAction w A)
  | true :: w, A => (wordAction w A)ᶜ

def IncludedOn (X : Type u) [TopologicalSpace X] (v w : List Bool) : Prop :=
  ∀ A : Set X, wordAction v A ⊆ wordAction w A

theorem main :
    ∃ (X : Type u) (t : TopologicalSpace X), ∀ v w : List Bool,
      (∀ (Y : Type u) (s : TopologicalSpace Y), @IncludedOn Y s v w) ↔
        @IncludedOn X t v w := by
  sorry

end OMA.S_mo_449623

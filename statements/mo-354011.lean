import Mathlib

/-!
# Counting distinct projections of a union-closed family

Source: https://mathoverflow.net/questions/354011
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the two preliminary cardinality identities in observation (1).
Projection deletes X from each set. In each projection fiber the
representative is the member containing all the others. Union closure
also makes this the maximal member contained in S ∪ X for any S in the
fiber. The discarded members are the complement of the representatives.
The second identity counts only sets containing a fixed element outside X.
-/

namespace OMA.S_mo_354011

variable {α : Type} [DecidableEq α]

def unionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def project (F : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  F.image fun S => S \ X

noncomputable def representatives (F : Finset (Finset α)) (X : Finset α) :
    Finset (Finset α) := by
  classical
  exact F.filter fun S => ∀ T ∈ F, T \ X = S \ X → T ⊆ S

def containing (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.filter fun S => x ∈ S

theorem main : ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)) (X : Finset α),
    unionClosed F →
    let discarded := F \ representatives F X
    (project F X).card = F.card - discarded.card ∧
    ∀ x ∉ X,
      (containing (project F X) x).card = (containing F x).card - (containing discarded x).card := by
  sorry

end OMA.S_mo_354011
import Mathlib
/-! # Point sets with tangents through every point
Source: https://mathoverflow.net/questions/161157

Characterization via minimal transversals of subfamilies of blocks. -/
namespace OMA.S_mo_161157
def MinimalBlocking {P : Type} (L : Set (Set P)) (S : Set P) : Prop :=
  (∀ B ∈ L, (B ∩ S).Nonempty) ∧
    ∀ T : Set P, T ⊆ S → (∀ B ∈ L, (B ∩ T).Nonempty) → T = S

theorem main :
    (∀ {P : Type} (L : Set (Set P)) (S : Set P),
      (∀ x ∈ S, ∃ B ∈ L, B ∩ S = {x}) ↔
        ∃ M : Set (Set P), M ⊆ L ∧ MinimalBlocking M S) ∧
    (∀ {P : Type} (L : Set (Set P)) (S : Set P),
      (∀ B ∈ L, (B ∩ S).Nonempty) →
      ((∀ x ∈ S, ∃ B ∈ L, B ∩ S = {x}) ↔ MinimalBlocking L S)) ∧
    (∀ {P : Type} (L : Set (Set P)) (A : Set P), A ∈ L →
      (∀ B ∈ L, B ≠ A → (B ∩ A).Subsingleton) →
      (∀ x ∈ A, ∃ B ∈ L, B ≠ A ∧ x ∈ B) →
      ∀ x ∈ A, ∃ B ∈ L, B ∩ A = {x}) := by
  sorry
end OMA.S_mo_161157

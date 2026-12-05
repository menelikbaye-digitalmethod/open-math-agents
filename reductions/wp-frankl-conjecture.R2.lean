import OMAStatements.S_wp_frankl_conjecture

/-!
# Frankl's union-closed sets conjecture: split off families containing a singleton

H1 is the case where the family contains a singleton `{x}`. Then `x` is abundant: the map
`A ↦ A ∪ {x}` sends the members avoiding `x` injectively into the members containing `x`
(by union-closure), so at least half of the members contain `x`.
H2 is the remaining case: the family contains no singleton.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_frankl_conjecture_R2

/-- Families containing a singleton. -/
def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∃ x : α, ({x} : Set α) ∈ F) →
    ∃ a : α, F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card

/-- The rest: families with no singleton member. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (¬ ∃ x : α, ({x} : Set α) ∈ F) →
    ∃ a : α, F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card

theorem main : H1 → H2 → type_of% @OMA.S_wp_frankl_conjecture.main := by
  intro h1 h2 α F hU hne
  by_cases h : ∃ x : α, ({x} : Set α) ∈ F
  · exact h1 α F hU hne h
  · exact h2 α F hU hne h

end OMA.R_wp_frankl_conjecture_R2

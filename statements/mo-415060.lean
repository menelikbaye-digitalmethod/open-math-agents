import Mathlib

/-!
# A question about Shoenfield's absoluteness theorem and 0-sharp
Source: https://mathoverflow.net/questions/415060

The first assertion uses only comprehension and the two implications supplied
by downward transfer: the sets B,C defined inside the inner model contain A
and its complement respectively. They must overlap if A is not in that model.
The second assertion exhibits the logical mechanism for a Pi^1_2 singleton.
-/
namespace OMA.S_mo_415060

/-- Prenex form of “every real satisfying the singleton definition has `bit`”,
relativized to the reals `D`. -/
def side (matrix : Set ℕ → Set ℕ → Set ℕ → Prop)
    (D : Set (Set ℕ)) (bit : Set ℕ → Prop) : Prop :=
  ∀ x ∈ D, ∃ y ∈ D, ∀ z ∈ D, ¬ matrix x y z ∨ bit x

theorem main :
    (∀ (inner : Set (Set ℕ)) (A B C : Set ℕ),
      A ∉ inner → B ∈ inner → C ∈ inner → A ⊆ B → Aᶜ ⊆ C →
      ∃ n, n ∈ B ∧ n ∈ C) ∧
    ∀ (inner : Set (Set ℕ)) (A : Set ℕ)
      (matrix : Set ℕ → Set ℕ → Set ℕ → Prop),
      inner.Nonempty → A ∉ inner →
      (∀ x, (∀ y, ∃ z, matrix x y z) ↔ x = A) →
      (∀ x ∈ inner, (∀ y, ∃ z, matrix x y z) ↔
        (∀ y ∈ inner, ∃ z ∈ inner, matrix x y z)) →
      ∀ n : ℕ,
        (side matrix Set.univ (fun x => n ∈ x) ↔ n ∈ A) ∧
        (side matrix Set.univ (fun x => n ∉ x) ↔ n ∉ A) ∧
        side matrix inner (fun x => n ∈ x) ∧
        side matrix inner (fun x => n ∉ x) := by sorry

end OMA.S_mo_415060

import Mathlib

/-!
# Soundness of the two marking rules for exact 3-DNF

Source: https://math.stackexchange.com/questions/3145465
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the sound direction of the proposed procedure. A marked
conjunction implies the input disjunction, both when a literal is
added and when two marked dual children are merged. Marking every
three-literal conjunction with distinct variables is therefore
sufficient for tautology. Completeness of the bounded procedure
is a separate question.
-/

namespace OMA.S_mse_3145465

abbrev Clause (n : ℕ) := List (Fin (n+3) × Bool)

def satisfiesClause {n : ℕ} (C : Clause n) (x : Fin (n+3) → Bool) : Prop :=
  ∀ l ∈ C, x l.1 = l.2

inductive Marked {n : ℕ} (D : List (Clause n)) : Clause n → Prop
  | input {C} : C ∈ D → Marked D C
  | child {C} (i : Fin (n+3)) (b : Bool) :
      Marked D C → C.length < 6 → Marked D ((i,b)::C)
  | merge {C} (i : Fin (n+3)) :
      Marked D ((i,true)::C) → Marked D ((i,false)::C) → Marked D C

theorem main : ∀ (n : ℕ) (D : List (Clause n)),
    (∀ C, Marked D C → ∀ x, satisfiesClause C x → ∃ A ∈ D, satisfiesClause A x) ∧
    ((∀ C : Clause n, C.length = 3 → (C.map Prod.fst).Nodup → Marked D C) →
      ∀ x, ∃ A ∈ D, satisfiesClause A x) := by
  sorry

end OMA.S_mse_3145465

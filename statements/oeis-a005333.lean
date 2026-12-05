import Mathlib

/-!
# A005333. Alternating connectivity of digraphs

Source: https://oeis.org/A005333
Conjecture: Lorenzo Sauras Altuzarra, September 17, 2022.
The relation products are those of Broere, Imrich, Kalinowski, and Piłśniak,
Section 2, https://doi.org/10.1016/j.dam.2018.12.023.
Credit: @sarveshkapre

A labeled digraph is its Boolean arc matrix, including diagonal entries.
The same type labels the bipartite graphs with two fixed color classes.
Each matrix entry records the edge between its left row and right column.
The two relation products use the converse arc relation.
-/

namespace OMA.S_oeis_a005333

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool

def commonOut {n : ℕ} (D : Matrix n) (x y : Fin n) : Prop :=
  ∃ z, D x z = true ∧ D y z = true

def commonIn {n : ℕ} (D : Matrix n) (x y : Fin n) : Prop :=
  ∃ z, D z x = true ∧ D z y = true

def stronglyConnected {α : Type*} (R : α → α → Prop) : Prop :=
  ∀ x y, Relation.ReflTransGen R x y

def incidence {n : ℕ} (D : Matrix n) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl a, .inr b => D a b = true
    | .inr b, .inl a => D a b = true
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) h <;> exact h⟩
  loopless := ⟨by rintro (x|x) <;> exact id⟩

theorem main : ∀ n : ℕ, 1 < n →
    Nat.card {D : Matrix n // (incidence D).Connected} =
      Nat.card {D : Matrix n //
        stronglyConnected (commonOut D) ∧ stronglyConnected (commonIn D)} := by
  sorry

end OMA.S_oeis_a005333

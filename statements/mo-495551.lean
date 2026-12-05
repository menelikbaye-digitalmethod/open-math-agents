import Mathlib

namespace OMA.S_mo_495551

def IsJoin {P : Type} [LE P] (s : Finset P) (x : P) : Prop :=
  (∀ a ∈ s, a ≤ x) ∧ ∀ y : P, (∀ a ∈ s, a ≤ y) → x ≤ y

/-- A non-bottom element is irreducible if every binary join equal to it
has it as a term. This uses only binary joins that exist in the poset. -/
def JoinIrreducible {P : Type} [PartialOrder P] [DecidableEq P] (x : P) : Prop :=
  (∃ a : P, a < x) ∧
    ∀ a b : P, IsJoin ({a, b} : Finset P) x → x = a ∨ x = b

def IsFactorization {P : Type} [PartialOrder P] [DecidableEq P]
    (s : Finset P) (x : P) : Prop :=
  IsJoin s x ∧
    (∀ a ∈ s, JoinIrreducible a) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≤ b → a = b

/-- The same definition of unique factorization by irreducible antichains can
hold in a finite bounded poset even when some pair has no join.
Source: https://mathoverflow.net/questions/495551 -/
theorem main :
    ∃ (P : Type) (_ : Fintype P) (order : PartialOrder P) (eq : DecidableEq P),
      letI := order
      letI := eq
      (∃ lo hi : P, ∀ x : P, lo ≤ x ∧ x ≤ hi) ∧
        (∃ a b : P, ¬ ∃ p : P, IsJoin ({a, b} : Finset P) p) ∧
        ∀ x : P, ∃! s : Finset P, IsFactorization s x := by
  sorry

end OMA.S_mo_495551

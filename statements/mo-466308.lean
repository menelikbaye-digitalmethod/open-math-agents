import Mathlib
/-! # Do digraphs with other symmetries have interesting properties?
Source: https://mathoverflow.net/questions/466308

A uniform, necessary and sufficient, isomorphism-invariant criterion for all
five symmetries and all five antisymmetries in the question. Vertices are
numbered 0,...,n-1, so index reversal is Fin.rev. The criterion is the existence
of a vertex permutation with the cycle type of reversal satisfying the
specified relational identity; cycle type is independent of numbering.
Loops are allowed, and the identities include diagonal entries.
-/
namespace OMA.S_mo_466308
inductive Mode where
  | transpose | rows | columns | both | antiDiagonal

def action {α : Type*} (m : Mode) (p : Equiv.Perm α) (i j : α) : α × α :=
  match m with
  | .transpose => (j,i)
  | .rows => (p i,j)
  | .columns => (i,p j)
  | .both => (p i,p j)
  | .antiDiagonal => (p j,p i)

def HasIdentity {α : Type*} (A : α → α → Prop) (m : Mode)
    (negative : Bool) (p : Equiv.Perm α) : Prop :=
  ∀ i j, A i j ↔ if negative then ¬ A (action m p i j).1 (action m p i j).2
    else A (action m p i j).1 (action m p i j).2

theorem main : ∀ (n : ℕ) (A : Fin n → Fin n → Prop) (m : Mode) (negative : Bool),
  (∃ e : Equiv.Perm (Fin n), HasIdentity (fun i j => A (e i) (e j)) m negative Fin.revPerm) ↔
  (∃ p : Equiv.Perm (Fin n), p.cycleType = (Fin.revPerm : Equiv.Perm (Fin n)).cycleType ∧
    HasIdentity A m negative p) := by sorry
end OMA.S_mo_466308

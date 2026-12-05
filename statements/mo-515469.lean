import Mathlib

/-!
# Can both second terms start an optimal TREE(3) sequence?

Source: https://mathoverflow.net/questions/515469
The author explicitly asks about equality of the two optimal lengths in
https://mathoverflow.net/revisions/515469/2 . The current post also asks for
broader structural comparisons. Here `main` is the affirmative side of the
equality question.

Use Mathlib's rooted trees with ancestry as the order and least common
ancestor as infimum. All trees are finite, unordered, and labelled by three
colors with equality. The embedding may send the root to any vertex.
-/

namespace OMA.S_mo_515469

structure LTree where
  tree : RootedTree.{0}
  finite : Finite tree
  label : tree → Fin 3

/-- A label-preserving injection preserving the least common ancestor of every pair. -/
def Embeds (s t : LTree) : Prop :=
  ∃ f : s.tree ↪ t.tree, (∀ v, t.label (f v) = s.label v) ∧
    ∀ v w, f (v ⊓ w) = f v ⊓ f w

/-- One vertex with label a (color 0). -/
noncomputable def firstTree : LTree where
  tree := { α := Fin 1 }
  finite := inferInstanceAs (Finite (Fin 1))
  label := fun _ => 0

/-- The root has label b (color 1). Its only child has the specified label. -/
noncomputable def secondTree (child : Fin 3) : LTree where
  tree := { α := Fin 2 }
  finite := inferInstanceAs (Finite (Fin 2))
  label := fun v => if (v : Fin 2) = 0 then 1 else child

/-- The first term has index 1 in Friedman's size bound. -/
def Bad (s : List LTree) : Prop :=
  s.Pairwise (fun t u => ¬Embeds t u) ∧
    ∀ i : Fin s.length, Nat.card (s.get i).tree ≤ i.val + 1

def PrefixLength (child : Fin 3) (n : ℕ) : Prop :=
  ∃ tail : List LTree, tail.length + 2 = n ∧ Bad (firstTree :: secondTree child :: tail)

/-- Both (a,bb) and (a,bc) can attain the overall maximum length. -/
theorem main : ∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
    ∀ s : List LTree, Bad s → s.length ≤ n := by
  sorry

end OMA.S_mo_515469

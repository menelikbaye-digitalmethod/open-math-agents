import Mathlib

namespace OMA.S_oeis_a344191

/-- A Tamari rotation at a node on the rightmost branch of the starting tree.
The root is on this branch, and a rotation can be lifted through a right child. -/
inductive RightArmRotation : BinaryTree Unit → BinaryTree Unit → Prop
  | root (x y z : BinaryTree Unit) :
      RightArmRotation (.node () (.node () x y) z) (.node () x (.node () y z))
  | right (left : BinaryTree Unit) {s t : BinaryTree Unit} :
      RightArmRotation s t → RightArmRotation (.node () left s) (.node () left t)

/-- The comb order is reachability by right-arm rotations. -/
def Below : BinaryTree Unit → BinaryTree Unit → Prop :=
  Relation.ReflTransGen RightArmRotation

/-- A closed interval is linear when every two elements in it are comparable. -/
def IsLinearInterval (s t : BinaryTree Unit) : Prop :=
  Below s t ∧ ∀ u v, Below s u → Below u t → Below s v → Below v t →
    Below u v ∨ Below v u

/-- Linear intervals in Pallo's comb poset on binary trees with `n` internal
nodes, represented by their endpoint pairs. -/
def linearIntervals (n : ℕ) : Set (BinaryTree Unit × BinaryTree Unit) :=
  {p | p.1.numNodes = n ∧ p.2.numNodes = n ∧ IsLinearInterval p.1 p.2}

/-- OEIS A344191 counts the linear intervals, including singleton intervals.
Multiplying by `n + 2` states the rational formula as an exact equality. -/
theorem main : ∀ n : ℕ, (n + 2) * (linearIntervals n).ncard = catalan n * (n ^ 2 + 2) := by
  sorry

end OMA.S_oeis_a344191

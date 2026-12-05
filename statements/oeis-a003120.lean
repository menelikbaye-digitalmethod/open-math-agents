import Mathlib

/-!
# OEIS A003120: unlabeled rooted trees with n nodes and omega-valency 1; Plouffe's conjectured generating function

Source: https://oeis.org/A003120 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A003120: Number of rooted trees with n nodes and omega-valency 1.
(N. J. A. Sloane; offset 1; data 1, 1, 2, 3, 7, 13, 31, 66, 159, 365, 900, 2162, ...)
The entry's definition (comment by F. Chapoton and N. J. A. Sloane, Jul 2011): "Draw the tree with
the root at the bottom. The omega-valency of a leaf is 1; the omega-valency of any other vertex v
is max(1,sum(omega-valence(s))-1) where the sum is over the vertices directly above v. Then the
omega-valency of the tree itself is the omega-valency of the root."
The conjecture, as the entry gives it:
  The g.f. -(z-1)*(3*z**2+z-1)/(-1+3*z+z**2-7*z**3+3*z**4) conjectured by Simon Plouffe in his
  1992 dissertation is wrong (starting from index 11).

Formalization notes:
* Trees. The entry counts unlabeled rooted trees: the order of the subtrees of a node does not
  matter. Each such tree is counted here through its one sorted ordered representative. An
  ordered rooted tree (`OTree`) is a root together with the finite ordered sequence of its
  subtrees (`OForest`). `OTree.cmp` is the lexicographic comparison of ordered trees (compare the
  sequences of subtrees entry by entry, a proper prefix being smaller); it is a linear order on
  ordered trees. A tree is `Sorted` when at every node the subtrees are listed in weakly
  decreasing order; every unlabeled rooted tree has exactly one sorted ordered form.
* Omega-valency. With the root at the bottom, "the vertices directly above v" are the children
  of v. `OTree.omega` is 1 for a leaf and max(1, (sum of the omega-valencies of the children) - 1)
  for any other vertex; `OForest.omegaSum` is the sum over a sequence of trees. The omega-valency
  of the tree is that of its root.
* The sequence. `a n` is the number of sorted `OTree`s with `n` nodes and omega-valency 1
  (`Set.ncard` of that set, which is finite). The entry has offset 1; no tree has 0 nodes.
* The generating function. Plouffe's dissertation lists a sequence from its first term, so his
  g.f. is the one of a(1), a(2), a(3), ...: the coefficient of z^m is a(m+1). This is the reading
  under which the entry's remark holds: the series expansion of the quotient begins 1, 1, 2, 3, 7,
  13, 31, 66, 159, 365, the entry's a(1), ..., a(10), and differs from the entry first at a(11)
  ("wrong (starting from index 11)"). It is stated over ℤ with the denominator cleared:
  (Sum_{m >= 0} a(m+1) z^m) * (-1 + 3*z + z^2 - 7*z^3 + 3*z^4) = -(z - 1)*(3*z^2 + z - 1).
  The denominator has constant term -1, a unit, so this is equivalent to the quotient identity.
* The entry itself says that this conjecture is wrong; the statement below is the conjecture as
  Plouffe made it.
* Controls for the proof file: the entry's listed terms a(7), ..., a(11) = 31, 66, 159, 365, 900
  (and smaller ones), from this definition.
-/

namespace OMA.S_oeis_a003120

mutual
  /-- An ordered rooted tree: a root together with the ordered sequence of its subtrees. -/
  inductive OTree : Type
    | node (children : OForest) : OTree
  /-- A finite ordered sequence of ordered rooted trees. -/
  inductive OForest : Type
    | nil : OForest
    | cons (first : OTree) (rest : OForest) : OForest
end

mutual
  /-- The number of nodes of a tree. -/
  def OTree.nodes : OTree → ℕ
    | .node cs => 1 + cs.nodes
  /-- The total number of nodes of the trees of a forest. -/
  def OForest.nodes : OForest → ℕ
    | .nil => 0
    | .cons t r => t.nodes + r.nodes
end

mutual
  /-- The omega-valency of a tree (of its root): 1 for a leaf, and otherwise
  max(1, (sum of the omega-valencies of the children) - 1). -/
  def OTree.omega : OTree → ℕ
    | .node .nil => 1
    | .node (.cons t r) => max 1 (t.omega + r.omegaSum - 1)
  /-- The sum of the omega-valencies of the trees of a forest. -/
  def OForest.omegaSum : OForest → ℕ
    | .nil => 0
    | .cons t r => t.omega + r.omegaSum
end

mutual
  /-- Lexicographic comparison of ordered trees: compare their sequences of subtrees. -/
  def OTree.cmp : OTree → OTree → Ordering
    | .node cs, .node ds => cs.cmp ds
  /-- Lexicographic comparison of sequences of trees; a proper prefix is smaller. -/
  def OForest.cmp : OForest → OForest → Ordering
    | .nil, .nil => .eq
    | .nil, .cons _ _ => .lt
    | .cons _ _, .nil => .gt
    | .cons t r, .cons u s => (t.cmp u).then (r.cmp s)
end

/-- The tree `t` is not smaller than the first tree of the forest (no condition if the forest is
empty). -/
def OForest.Below (t : OTree) : OForest → Prop
  | .nil => True
  | .cons u _ => t.cmp u ≠ .lt

mutual
  /-- A sorted tree: at every node the subtrees are listed in weakly decreasing order. -/
  def OTree.Sorted : OTree → Prop
    | .node cs => cs.Sorted
  /-- A weakly decreasing sequence of sorted trees. -/
  def OForest.Sorted : OForest → Prop
    | .nil => True
    | .cons t r => t.Sorted ∧ r.Sorted ∧ OForest.Below t r
end

/-- A003120: the number of (unlabeled) rooted trees with `n` nodes and omega-valency 1, each tree
counted through its sorted ordered form. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : OTree | t.Sorted ∧ t.nodes = n ∧ t.omega = 1}

open PowerSeries in
/-- Plouffe's conjectured generating function -(z-1)*(3*z^2+z-1)/(-1+3*z+z^2-7*z^3+3*z^4) for
a(1), a(2), a(3), ..., with the denominator cleared. -/
theorem main :
    PowerSeries.mk (fun m : ℕ => (a (m + 1) : ℤ)) *
        (-1 + 3 * X + X ^ 2 - 7 * X ^ 3 + 3 * X ^ 4) =
      -(X - 1) * (3 * X ^ 2 + X - 1) := by
  sorry

end OMA.S_oeis_a003120

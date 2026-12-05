import Mathlib

/-!
# OEIS A358587: unlabeled rooted trees whose height equals their number of internal nodes; Chai Wah Wu's conjectured recurrence and generating function

Source: https://oeis.org/A358587 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A358587: Number of n-node rooted trees of height equal to the number of internal (non-leaf) nodes.
The conjecture, as the entry gives it:
  Conjectures from Chai Wah Wu, Apr 15 2024: a(n) = 5*a(n-1) - 7*a(n-2) - a(n-3) + 8*a(n-4) - 4*a(n-5) for n > 7. G.f.: x^5*(x^2 - x + 1)/((x - 1)^2*(x + 1)*(2*x - 1)^2).

Formalization notes:
* Trees. The entry counts unlabeled rooted trees: the order of the subtrees of a node does not
  matter. Each such tree is counted here through its one sorted ordered representative, which is
  how the entry's own Mathematica program enumerates them (nested lists whose children pass
  `OrderedQ`). An ordered rooted tree (`OTree`) is a root together with the finite ordered
  sequence of its subtrees (`OForest`). `OTree.cmp` is the lexicographic comparison of ordered
  trees (compare the sequences of subtrees entry by entry, a proper prefix being smaller); it is
  a linear order on ordered trees. A tree is `Sorted` when at every node the subtrees are listed
  in weakly decreasing order; every unlabeled rooted tree has exactly one sorted ordered form.
  Listing in weakly increasing order instead would count the same trees.
* `nodes` counts all nodes, `internal` counts the nodes that have at least one child.
* Height. `height` is the number of nodes on a longest path from the root down to a leaf, so the
  one-node tree has height 1. This is the convention of the entry: its Mathematica program
  compares the number of internal nodes with `Depth[#]-1` of the tree written as a nested list,
  and `Depth[{}]` is 2; and it is the only reading that fits the entry's data. The entry's
  example for n = 5 is `((o)(o))`, which has three internal nodes and three levels (its longest
  root-to-leaf path has two edges), and a(1) = 0, whereas with height counted in edges the
  one-node tree would have height 0 = its number of internal nodes.
* The sequence. `a n` is the number of sorted `OTree`s with `n` nodes whose height equals their
  number of internal nodes (`Set.ncard` of that set, which is finite). The entry has offset 1; no
  tree has 0 nodes, so `a 0 = 0` comes out of the definition and is not a convention.
* The recurrence is stated in `ℤ` for every `n > 7`, as the entry gives it.
* The generating function is the ordinary one, `∑ a(n) x^n` over `ℤ`. The entry's quotient is
  stated with the denominator cleared: the denominator `(x - 1)^2*(x + 1)*(2*x - 1)^2` has
  constant term `1`, a unit, so the product identity below is equivalent to the quotient identity.
* Controls proved in the proof file from this definition: a(1), ..., a(8) = 0, 0, 0, 0, 1, 4, 14, 41.
-/

namespace OMA.S_oeis_a358587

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
  /-- The height of a tree, counted in nodes: the number of nodes on a longest path from the root
  down to a leaf. The one-node tree has height 1. -/
  def OTree.height : OTree → ℕ
    | .node cs => 1 + cs.height
  /-- The largest height of a tree of the forest (0 for the empty forest). -/
  def OForest.height : OForest → ℕ
    | .nil => 0
    | .cons t r => max t.height r.height
end

mutual
  /-- The number of internal (non-leaf) nodes of a tree: the nodes with at least one child. The
  root counts exactly when it has a child. -/
  def OTree.internal : OTree → ℕ
    | .node .nil => 0
    | .node (.cons t r) => 1 + (t.internal + r.internal)
  /-- The total number of internal nodes of the trees of a forest. -/
  def OForest.internal : OForest → ℕ
    | .nil => 0
    | .cons t r => t.internal + r.internal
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

/-- A358587: the number of `n`-node (unlabeled) rooted trees whose height equals their number of
internal (non-leaf) nodes, each tree counted through its sorted ordered form. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : OTree | t.Sorted ∧ t.nodes = n ∧ t.height = t.internal}

/-- Chai Wah Wu's conjectures for A358587: the linear recurrence for `n > 7`, and the generating
function `x^5*(x^2 - x + 1)/((x - 1)^2*(x + 1)*(2*x - 1)^2)` (denominator cleared). -/
theorem main :
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 7 * (a (n - 2) : ℤ) - (a (n - 3) : ℤ)
        + 8 * (a (n - 4) : ℤ) - 4 * (a (n - 5) : ℤ)) ∧
    PowerSeries.mk (fun n : ℕ => (a n : ℤ)) *
        (((PowerSeries.X : PowerSeries ℤ) - 1) ^ 2 * ((PowerSeries.X : PowerSeries ℤ) + 1) *
          (2 * (PowerSeries.X : PowerSeries ℤ) - 1) ^ 2) =
      (PowerSeries.X : PowerSeries ℤ) ^ 5 *
        ((PowerSeries.X : PowerSeries ℤ) ^ 2 - (PowerSeries.X : PowerSeries ℤ) + 1) := by
  sorry

end OMA.S_oeis_a358587

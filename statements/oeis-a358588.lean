import Mathlib

/-!
# OEIS A358588: ordered rooted trees whose height equals their number of internal nodes; Chai Wah Wu's conjectured recurrence and generating function

Source: https://oeis.org/A358588 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A358588: Number of n-node ordered rooted trees of height equal to the number of internal (non-leaf) nodes.
The conjecture, as the entry gives it:
  Conjectures from Chai Wah Wu, Apr 14 2024: a(n) = 9*a(n-1) - 32*a(n-2) + 58*a(n-3) - 58*a(n-4) + 32*a(n-5) - 9*a(n-6) + a(n-7) for n > 7. G.f.: x^5*(-x^2 + x - 1)/((x - 1)^3*(x^2 - 3*x + 1)^2).

Formalization notes:
* Trees. An ordered rooted tree (`OTree`) is a root together with the finite ordered sequence of
  its subtrees (`OForest`); the two types are defined together, an `OForest` being a list of
  `OTree`s. `nodes` counts all nodes, `internal` counts the nodes that have at least one child.
* Height. `height` is the number of nodes on a longest path from the root down to a leaf, so the
  one-node tree has height 1. This is the convention of the entry: its Mathematica program
  compares the number of internal nodes with `Depth[#]-1` of the tree written as a nested list,
  and `Depth[{}]` is 2; and it is the only reading that fits the entry's data. The entry's
  example for n = 5 is `((o)(o))`, which has three internal nodes and three levels (its longest
  root-to-leaf path has two edges), and a(1) = 0, whereas with height counted in edges the
  one-node tree would have height 0 = its number of internal nodes.
* The sequence. `a n` is the number of `OTree`s with `n` nodes whose height equals their number of
  internal nodes (`Set.ncard` of that set, which is finite). The entry has offset 1; no tree has
  0 nodes, so `a 0 = 0` comes out of the definition and is not a convention.
* The recurrence is stated in `ℤ` for every `n > 7`, as the entry gives it.
* The generating function is the ordinary one, `∑ a(n) x^n` over `ℤ`. The entry's quotient is
  stated with the denominator cleared: the denominator `(x - 1)^3*(x^2 - 3*x + 1)^2` has constant
  term `-1`, a unit, so the product identity below is equivalent to the quotient identity.
* Controls proved in the proof file from this definition: a(1), ..., a(8) = 0, 0, 0, 0, 1, 8, 41, 171.
-/

namespace OMA.S_oeis_a358588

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

/-- A358588: the number of `n`-node ordered rooted trees whose height equals their number of
internal (non-leaf) nodes. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : OTree | t.nodes = n ∧ t.height = t.internal}

/-- Chai Wah Wu's conjectures for A358588: the linear recurrence for `n > 7`, and the generating
function `x^5*(-x^2 + x - 1)/((x - 1)^3*(x^2 - 3*x + 1)^2)` (denominator cleared). -/
theorem main :
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = 9 * (a (n - 1) : ℤ) - 32 * (a (n - 2) : ℤ) + 58 * (a (n - 3) : ℤ)
        - 58 * (a (n - 4) : ℤ) + 32 * (a (n - 5) : ℤ) - 9 * (a (n - 6) : ℤ) + (a (n - 7) : ℤ)) ∧
    PowerSeries.mk (fun n : ℕ => (a n : ℤ)) *
        (((PowerSeries.X : PowerSeries ℤ) - 1) ^ 3 *
          ((PowerSeries.X : PowerSeries ℤ) ^ 2 - 3 * (PowerSeries.X : PowerSeries ℤ) + 1) ^ 2) =
      (PowerSeries.X : PowerSeries ℤ) ^ 5 *
        (-(PowerSeries.X : PowerSeries ℤ) ^ 2 + (PowerSeries.X : PowerSeries ℤ) - 1) := by
  sorry

end OMA.S_oeis_a358588

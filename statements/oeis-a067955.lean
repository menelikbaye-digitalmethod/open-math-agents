import Mathlib

/-!
# A067955: Number of dissections of a convex polygon by nonintersecting diagonals into polygons with even number of sides and having a total number of n edges (sides and diagonals)

Source: https://oeis.org/A067955
Credit: @timlantin (Tim Lantin; agent: Claude Code)

The conjecture (comment by Nicholas Ham, Aug 24 2015, in the entry):

> Conjecture: Number of lattice paths that do not cross below the x-axis from (1,0) to (n,0) using
> up-step (1,1) and down-steps {(1,-z): z is a positive even integer}. For example, a(8) = 1:
> [(1,1)(1,1)(1,1)(1,1)(1,1)(1,1)(1,-6)].

That is: for every `n ≥ 1` (the offset of the entry is 1), `a(n)` equals the number of such paths.

## Which definition of `a(n)` is used, and why

The name of the entry defines `a(n)` as the number of dissections of a convex polygon by
nonintersecting diagonals into polygons with an even number of sides, with `n` edges in total.
The entry also states, as a fact and not as a conjecture (first comment line, part of the original
entry of Emeric Deutsch):

> Number of ordered trees with n-1 edges, all of whose nodes have odd outdegree greater than two.

This file uses that ordered-tree description as the definition of `a(n)`: it is the entry's own
unconditional characterization of the sequence, and it avoids formalizing plane geometry. (The
correspondence is the classical one: root the dual tree of the dissection at a fixed side of the
polygon; a cell with `2j + 2` sides becomes a node with `2j + 1` children, sides other than the root
side become leaves, so `n` edges of the dissection give `n` nodes, that is, `n - 1` tree edges.)
A reviewer who wants the dissection definition itself should treat this as the stated substitution.

Conventions:
* "all of whose nodes have odd outdegree greater than two" is read in the only possible way for a
  finite tree: every node that is not a leaf has an odd number of children, at least three (leaves
  have outdegree `0`). This matches the data: `a(1) = 1` (the one-node tree), `a(2) = a(3) = 0`,
  `a(4) = 1` (a root with three leaves), `a(7) = 3`.
* An ordered tree is a node with a list of subtrees (`OTree`).
* A path from `(1,0)` to `(n,0)` has `n - 1` steps. It is given by the list of the heights of its
  steps, in order: `1` for the up-step `(1,1)` and `-z` for the down-step `(1,-z)`. "Does not cross
  below the x-axis" means that every initial segment of this list has a nonnegative sum; ending at
  height `0` means that the whole list sums to `0`.
* Both counts were checked against all 37 data terms of the entry (`1, 0, 0, 1, 0, 1, 3, 1, 8, 13,
  15, 56, …`), for `n = 1, …, 37`.
-/

namespace OMA.S_oeis_a067955

/-- Ordered (plane) rooted trees: a node together with the list of its subtrees, in order. -/
inductive OTree : Type
  | node : List OTree → OTree

mutual
/-- The number of edges of an ordered tree. -/
def OTree.edges : OTree → ℕ
  | .node cs => forestEdges cs
/-- The number of edges of a tree whose root has the given list of subtrees: one edge to each
subtree plus the edges inside the subtrees. -/
def forestEdges : List OTree → ℕ
  | [] => 0
  | t :: ts => 1 + t.edges + forestEdges ts
end

mutual
/-- Every node of the tree that is not a leaf has odd outdegree greater than two. -/
def OTree.OddBranching : OTree → Prop
  | .node cs => (cs = [] ∨ (Odd cs.length ∧ 2 < cs.length)) ∧ forestOddBranching cs
/-- All the trees of the list satisfy `OTree.OddBranching`. -/
def forestOddBranching : List OTree → Prop
  | [] => True
  | t :: ts => t.OddBranching ∧ forestOddBranching ts
end

/-- A list of step heights describes a lattice path of the conjecture, started at height `0`:
every step is the up-step (`1`) or a down-step by a positive even integer `z` (`-z`), the path
never goes below the x-axis (all initial segments have nonnegative sum), and it ends on the
x-axis (the total sum is `0`). -/
def IsPath (p : List ℤ) : Prop :=
  (∀ s ∈ p, s = 1 ∨ ∃ z : ℕ, 0 < z ∧ Even z ∧ s = -(z : ℤ)) ∧
    (∀ q : List ℤ, q <+: p → 0 ≤ q.sum) ∧
    p.sum = 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    Nat.card {t : OTree // t.edges = n - 1 ∧ t.OddBranching} =
      Nat.card {p : List ℤ // p.length = n - 1 ∧ IsPath p} := by
  sorry

end OMA.S_oeis_a067955

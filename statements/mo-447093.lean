import Mathlib

/-!
# Decomposing a full binary tree into full binary sub-trees

Source: https://mathoverflow.net/questions/447093
Credit: MathOverflow question 447093 (“Number of ways to decompose a full binary tree”).

The question: “Given a full binary tree `T`, we decompose it into multiple sub-trees which are
also required to be full binary trees. Our question is: how many different ways of decomposition
are there?”

The asker's figure shows a full binary tree with three levels of internal nodes and two of its
decompositions: (1) the root together with its two children, plus four three-node pieces (each a
depth-2 node with its two leaves); (2) the root alone, plus the two sub-trees hanging from the
root's children. So a decomposition splits the node set of `T` into vertex-disjoint pieces, each
piece consisting of a node together with some of its descendants and forming a full binary tree
(every node of the piece has both or neither of its children in the piece); a single node is a
full binary tree.

Answer: if `T` has `I` internal nodes, there are `2 ^ I - 1` decompositions into two or more
pieces (`2 ^ I` counting `T` itself as a one-piece decomposition): at every internal node the two
edges to its children are either both kept or both cut.

Formalization notes:
* `FBT` is the type of (finite) full binary trees; a node is named by its address, the list of
  turns from the root (`false` = left, `true` = right).
* A decomposition is an unordered partition (`Finpartition`) of the node set of `T` whose blocks
  are full binary sub-trees (`IsFullBinarySubtree`); the count is a `Fintype.card`.
-/

namespace OMA.S_mo_447093

/-- Full binary trees: every node has either no children or exactly two (a left and a right
child). -/
inductive FBT : Type
  | leaf : FBT
  | node : FBT → FBT → FBT

/-- The nodes of `T`, each named by its address: the list of turns (`false` = left child,
`true` = right child) on the path from the root. The root is `[]`; the children of the node `v`
are `v ++ [false]` and `v ++ [true]`, and the parent of a non-root node `v` is `v.dropLast`. -/
def FBT.nodes : FBT → Finset (List Bool)
  | .leaf => {[]}
  | .node l r => insert [] (l.nodes.image (List.cons false) ∪ r.nodes.image (List.cons true))

/-- The number of internal nodes (nodes with two children) of `T`. -/
def FBT.internal : FBT → ℕ
  | .leaf => 0
  | .node l r => l.internal + r.internal + 1

/-- A set `B` of nodes of `T` is (the vertex set of) a sub-tree of `T` that is itself a full
binary tree: it has a top node `t` lying above every member, the parent of every other member
lies in `B` (so `B` is connected), and every member has both or neither of its children in `B`. -/
def IsFullBinarySubtree (B : Finset (List Bool)) : Prop :=
  ∃ t ∈ B, (∀ v ∈ B, t <+: v) ∧ (∀ v ∈ B, v ≠ t → v.dropLast ∈ B) ∧
    ∀ v ∈ B, (v ++ [false] ∈ B ↔ v ++ [true] ∈ B)

instance (B : Finset (List Bool)) : Decidable (IsFullBinarySubtree B) := by
  unfold IsFullBinarySubtree; infer_instance

/-- A decomposition of `T` into sub-trees that are full binary trees: an (unordered) partition of
the node set of `T` all of whose blocks are full binary sub-trees. -/
def IsDecomposition {T : FBT} (P : Finpartition T.nodes) : Prop :=
  ∀ B ∈ P.parts, IsFullBinarySubtree B

instance {T : FBT} (P : Finpartition T.nodes) : Decidable (IsDecomposition P) := by
  unfold IsDecomposition; infer_instance

/-- MathOverflow 447093: a full binary tree `T` with `I` internal nodes has exactly `2 ^ I - 1`
decompositions into two or more full binary sub-trees, and `2 ^ I` decompositions in all
(counting `T` itself as a one-piece decomposition). -/
theorem main : ∀ T : FBT,
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} =
        2 ^ T.internal - 1 ∧
      Fintype.card {P : Finpartition T.nodes // IsDecomposition P} = 2 ^ T.internal := by
  sorry

end OMA.S_mo_447093

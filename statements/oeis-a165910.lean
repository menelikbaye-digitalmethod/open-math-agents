import Mathlib

/-!
# OEIS A165910: Wiener indices of Fibonacci trees

Source: https://oeis.org/A165910
Credit: K. Viswanathan Iyer, K. R. Udaya Kumar Reddy

OEIS name: Wiener indices of Fibonacci trees of order k.

The entry defines the trees: The Fibonacci trees T(f(k)) of order k is defined as follows:
1. T(f(-1)) and T(f(0)) each consist of a single node. 2. For k >= 1, T(f(k)) is built from
copies of T(f(k-1)) and T(f(k-2)) by connecting (by an edge) T(f(k-2)) as the rightmost child of
the root of T(f(k-1)).

The Wiener index of a tree is the sum of the distances between all unordered pairs of its nodes.

Conjecture (R. J. Mathar, Apr 19 2010), quoted from the entry:
Conjecture: G.f. x*(1-x+x^2-2*x^3)/( (1-x^2-x) * (1+x)^2 * (x^2-3*x+1)^2 ).

Formalization. A rooted tree is built from single nodes by the operation `attach s t` of the
entry: the tree `s` together with the tree `t`, joined by one edge from the root of `s` to the root
of `t` (so `t` becomes the rightmost child subtree of the root of `s`; the root of `attach s t` is
the root of `s`). The nodes of `attach s t` are the nodes of `s` (tagged `false`) and the nodes of
`t` (tagged `true`). Distances are those of this tree: two nodes in the same part are joined inside
that part, and the path between a node `u` of `s` and a node `w` of `t` runs from `u` to the root
of `s`, along the new edge, then from the root of `t` to `w`. `fibTree j` is `T(f(j - 1))`, so
`a k` is the Wiener index of `T(f(k))`; the offset of the entry is 1, and `a 0 = 0` is the index of
the one-node tree `T(f(0))`, matching the factor `x` of the g.f. The g.f. is stated as an identity
of formal power series over `ℚ` after clearing the denominator.
-/

namespace OMA.S_oeis_a165910

/-- Rooted trees: a single node, or `attach s t`, the tree `s` with the tree `t` joined by an edge
from the root of `s` to the root of `t` (as the rightmost child of the root of `s`). -/
inductive Tree : Type
  | node : Tree
  | attach : Tree → Tree → Tree

/-- The nodes of a tree, as tags: in `attach s t` the nodes of `s` get the prefix `false` and the
nodes of `t` the prefix `true`; the single node is `[]`. -/
def nodes : Tree → List (List Bool)
  | .node => [[]]
  | .attach s t => (nodes s).map (List.cons false) ++ (nodes t).map (List.cons true)

/-- Distance from a node to the root (the root of `attach s t` is the root of `s`). -/
def depth : Tree → List Bool → ℕ
  | .attach s _, false :: p => depth s p
  | .attach _ t, true :: p => depth t p + 1
  | _, _ => 0

/-- Distance between two nodes of a tree. -/
def dist : Tree → List Bool → List Bool → ℕ
  | .attach s _, false :: p, false :: q => dist s p q
  | .attach _ t, true :: p, true :: q => dist t p q
  | .attach s t, false :: p, true :: q => depth s p + 1 + depth t q
  | .attach s t, true :: p, false :: q => depth t p + 1 + depth s q
  | _, _, _ => 0

/-- The Wiener index: half the sum of the distances over all ordered pairs of nodes, that is, the
sum of the distances over all unordered pairs of nodes. -/
def wiener (t : Tree) : ℕ :=
  ((nodes t).map fun u => ((nodes t).map fun v => dist t u v).sum).sum / 2

/-- `fibTree j` is the Fibonacci tree `T(f(j - 1))`: `fibTree 0 = T(f(-1))` and
`fibTree 1 = T(f(0))` are single nodes, and `T(f(k))` is `attach T(f(k-1)) T(f(k-2))`. -/
def fibTree : ℕ → Tree
  | 0 => .node
  | 1 => .node
  | j + 2 => .attach (fibTree (j + 1)) (fibTree j)

/-- A165910(k), the Wiener index of the Fibonacci tree `T(f(k))` of order `k` (for `k = 0`
this is the one-node tree `T(f(0))`, with index `0`). -/
def a (k : ℕ) : ℕ := wiener (fibTree (k + 1))

open PowerSeries in
theorem main :
    (PowerSeries.mk fun k => (a k : ℚ)) *
        ((1 - X ^ 2 - X) * (1 + X) ^ 2 * (X ^ 2 - 3 * X + 1) ^ 2) =
      X * (1 - X + X ^ 2 - 2 * X ^ 3) := by
  sorry

end OMA.S_oeis_a165910

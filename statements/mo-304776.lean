import Mathlib

/-!
# Representing all non-simple cycles of a digraph

Source: https://mathoverflow.net/questions/304776
Credit: @zarnab222-dev

For digraphs, the source calls a non-simple cycle a closed walk, where repeated vertices and
edges are allowed, and states: it is known that tr(A^n), where A is the adjacency matrix of a
graph, gives the number of non-simple cycles of length n. Stated here for every finite digraph
(a decidable relation adj on a finite vertex type) and every n: the trace of the n-th power of
the 0-1 adjacency matrix equals the number of closed walks of length n, a closed walk being a
vertex sequence w 0, ..., w n with w 0 = w n and an arc from w t to w (t+1) for each t < n.
-/

namespace OMA.S_mo_304776

/-- The 0-1 adjacency matrix of a digraph. -/
def adjMat {V : Type} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] : Matrix V V ℕ :=
  fun i j => if adj i j then 1 else 0

/-- Closed walks of length `n`: vertex sequences of length n+1 returning to their start. -/
def closedWalks {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (n : ℕ) : Finset (Fin (n + 1) → V) :=
  Finset.univ.filter (fun w => w 0 = w (Fin.last n) ∧
    ∀ t : Fin n, adj (w t.castSucc) (w t.succ))

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (n : ℕ), Matrix.trace (adjMat adj ^ n) = (closedWalks adj n).card := by
  sorry

end OMA.S_mo_304776

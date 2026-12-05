import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Intersection graphs for conflicting directed paths in trees

Source: https://mathoverflow.net/questions/89863 (Falk Hüffner, 29 Feb 2012).

Given an undirected tree `T` and a set `P` of directed paths in `T` (equivalently, ordered
`(s, t)` vertex pairs), the conflict graph has `P` as its vertex set and an edge between two
distinct paths iff they traverse some edge of `T` in opposite directions.

We formalize the two fundamental structural properties of this graph class:
1. Every such graph is `K₄`-free (`CliqueFree 4`), as noted in the question.
2. There is no finite upper bound on the chromatic number of such graphs: for every `k`,
   there exist a finite tree `T` and a finite set `P` of directed paths in `T` whose conflict
   graph is not `k`-colorable.
-/

namespace OMA.S_mo_89863

/-- A directed path in a graph `T` is a simple path from a start vertex to an end vertex. -/
abbrev DirPath {V : Type*} (T : SimpleGraph V) : Type _ :=
  Σ u v : V, T.Path u v

/-- The conflict graph of a set `P` of directed paths in `T`: two distinct paths in `P` are
adjacent iff they traverse some edge of `T` in opposite directions (one contains a dart `d`
and the other contains `d.symm`). -/
def conflictGraph {V : Type*} (T : SimpleGraph V) (P : Set (DirPath T)) : SimpleGraph P where
  Adj p q := p ≠ q ∧ ∃ d ∈ p.1.2.2.val.darts, d.symm ∈ q.1.2.2.val.darts
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨d, hd1, hd2⟩ := h.2; ⟨d.symm, hd2, by simpa using hd1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every conflict graph of directed paths in a tree is `K₄`-free, and the chromatic number of
conflict graphs of finite sets of directed paths in finite trees is unbounded. -/
theorem main :
    (∀ (V : Type) (T : SimpleGraph V), T.IsTree → ∀ (P : Set (DirPath T)),
      (conflictGraph T P).CliqueFree 4) ∧
    (∀ k : ℕ, ∃ (V : Type) (T : SimpleGraph V), Finite V ∧ T.IsTree ∧
      ∃ (P : Set (DirPath T)), P.Finite ∧ ¬ (conflictGraph T P).Colorable k) := by
  sorry

end OMA.S_mo_89863

import Mathlib

/-!
# Word-representability of co-bipartite graphs: complements of paths

Source: https://arxiv.org/abs/2501.10112, Theorem 2.1 and Corollary 2.1
(Biswajit Das and Ramesh Hariharasubramanian)
Credit: @marcusbuffett

A graph `G = (V, E)` is word-representable if there is a word `w` over the alphabet `V`
such that two letters `x` and `y` alternate in `w` if and only if `xy ∈ E`. Following
Kitaev and Lozin (Words and Graphs), the word contains every letter, and `x`, `y`
alternate when deleting all other letters from `w` leaves a word in which no two
consecutive letters are equal.

The paper's open question is to characterize word-representable co-bipartite graphs.
Among its results, Theorem 2.1 shows that the complement of an even-length path graph
is word-representable, and Corollary 2.1 extends this to odd-length paths. Together:
the complement of every path graph is word-representable. Mathlib's `pathGraph n` is
the path on the vertices `0, 1, ..., n - 1`.
-/

namespace OMA.S_arxiv_2501_10112

/-- `x` and `y` alternate in `w`: after deleting every other letter, no two consecutive
letters are equal. -/
def Alternate {V : Type*} [DecidableEq V] (w : List V) (x y : V) : Prop :=
  (w.filter (fun z => z = x ∨ z = y)).IsChain (· ≠ ·)

/-- A graph is word-representable when some word over its vertex set contains every vertex
and two distinct vertices alternate in it exactly when they are adjacent. -/
def IsWordRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ w : List V, (∀ v, v ∈ w) ∧ ∀ x y, x ≠ y → (G.Adj x y ↔ Alternate w x y)

/-- Theorem 2.1 and Corollary 2.1: the complement of every path graph is
word-representable. -/
theorem main : ∀ n : ℕ, IsWordRepresentable (SimpleGraph.pathGraph n)ᶜ := by
  sorry

end OMA.S_arxiv_2501_10112

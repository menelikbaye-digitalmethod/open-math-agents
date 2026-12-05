import Mathlib

/-!
# Erdős Problem 585

Source: https://www.erdosproblems.com/585 ([Er76b])
Credit: @ThomasRbr

## The problem

What is the maximum number of edges that a graph on n vertices can have if it does not contain two
edge-disjoint cycles with the same vertex set?

The source page records: Pyber, Rödl and Szemerédi [PRS95] constructed such a graph with
≫ n log log n edges. Chakraborti, Janzer, Methuku and Montgomery [CJMM24] showed that such a graph
can have at most n (log n)^O(1) edges; indeed there is a constant C > 0 such that for every k ≥ 2
there is c_k such that every graph with n vertices and at least c_k n (log n)^C edges contains k
pairwise edge-disjoint cycles with the same vertex set.

## Formalization notes

* Graphs are simple graphs on `Fin n`. A cycle is a closed walk `c : G.Walk u u` with
  `c.IsCycle` (Mathlib's notion: length at least 3, no repeated edge, no repeated vertex other
  than the base point). Its vertex set is `c.support.toFinset`, its edges are `c.edges`.
* Two cycles are edge-disjoint when their edge lists are disjoint (`List.Disjoint`). They may be
  based at different vertices; only their vertex sets must coincide.
* `maxEdges n` is the largest number of edges of such a graph on n vertices, as `sSup`. The set of
  admissible edge counts contains 0 (the empty graph) and is bounded by n(n-1)/2, so `sSup` is a
  genuine maximum. A brute-force computation with this reading gives
  maxEdges n = 0, 1, 3, 6, 9, 12 for n = 1, …, 6 (K_4 is admissible; K_5 is not, as it is the
  union of two edge-disjoint Hamiltonian cycles).
* The question is open-ended (the exact order of magnitude is open). As for other open-ended
  problems, `main` states the recorded bounds: c · n · log log n ≤ maxEdges n for all large n
  (some c > 0), and maxEdges n = O(n (log n)^C) for some constant C.
-/

namespace OMA.S_erdos_585

open Filter Asymptotics

/-- `G` contains two edge-disjoint cycles with the same vertex set. -/
def HasTwinCycles {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (u v : Fin n) (c₁ : G.Walk u u) (c₂ : G.Walk v v), c₁.IsCycle ∧ c₂.IsCycle ∧
    c₁.support.toFinset = c₂.support.toFinset ∧ c₁.edges.Disjoint c₂.edges

/-- The maximum number of edges of a graph on `n` vertices with no two edge-disjoint cycles with
the same vertex set. -/
noncomputable def maxEdges (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ ¬ HasTwinCycles G}

theorem main :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n * Real.log (Real.log n) ≤ (maxEdges n : ℝ)) ∧
    (∃ C : ℝ, (fun n : ℕ => (maxEdges n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log n ^ C)) := by
  sorry

end OMA.S_erdos_585

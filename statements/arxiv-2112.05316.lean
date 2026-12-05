import Mathlib

/-!
# The DP color function of clique-gluings of graphs

Source: https://arxiv.org/abs/2112.05316, Section 3, negative answers to Questions 2 and 3.

The six-vertex base graph is the join of one vertex with the complete bipartite
graph with sides of sizes two and three. Its triangles are indexed by their
bipartite edge. The graph at stage k adds one independent vertex adjacent to
each of the first k triangles. In a full cover, relabel the base fibers to make
the five matchings from the universal vertex identities. The remaining base
matchings and the matchings into the added vertices are arbitrary permutations.
Taking the minimum over full covers gives the DP color function since any
partial matching between two four-element fibers extends to a perfect matching.
-/

namespace OMA.S_arxiv_2112_05316

open scoped BigOperators

abbrev Color := Fin 4
abbrev Edge := Fin 2 × Fin 3
abbrev BaseMatching := Edge → Equiv.Perm Color
abbrev AddedMatching := Edge → Fin 3 → Equiv.Perm Color
abbrev BaseColoring := Color × (Fin 2 → Color) × (Fin 3 → Color)

def baseColorings (s : BaseMatching) : Finset BaseColoring :=
  Finset.univ.filter fun c =>
    (∀ i, c.2.1 i ≠ c.1) ∧ (∀ j, c.2.2 j ≠ c.1) ∧
    (∀ e : Edge, c.2.2 e.2 ≠ s e (c.2.1 e.1))

def extensionColors (a : AddedMatching) (e : Edge) (c : BaseColoring) : Finset Color :=
  Finset.univ.filter fun d =>
    d ≠ a e 0 c.1 ∧ d ≠ a e 1 (c.2.1 e.1) ∧ d ≠ a e 2 (c.2.2 e.2)

def stages (k : ℕ) : Finset Edge :=
  Finset.univ.filter fun e => e.1.val * 3 + e.2.val < k

def coverCount (k : ℕ) (s : BaseMatching) (a : AddedMatching) : ℕ :=
  ∑ c ∈ baseColorings s, ∏ e ∈ stages k, (extensionColors a e c).card

noncomputable def dpColorCount (k : ℕ) : ℕ :=
  sInf (Set.range fun p : BaseMatching × AddedMatching => coverCount k p.1 p.2)

/-- Some triangle gluing with a copy of the complete graph on four vertices
strictly increases the four-color DP function. The DP function of that complete
graph is 24 at four colors, so the factor on the right side in Question 2 is one. -/
theorem main : ∃ k : Fin 6, dpColorCount k.val < dpColorCount (k.val + 1) := by sorry

end OMA.S_arxiv_2112_05316

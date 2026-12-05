import Mathlib

/-!
# Proper minor-closed classes inside classes with bounded-degree minor witnesses

Source: https://mathoverflow.net/questions/434782
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (Agelos, MathOverflow 434782, 2022). For a minor-closed class `𝒞` of finite graphs let
`m(𝒞)` be the least cardinal such that every `G ∈ 𝒞` is a minor of some `H ∈ 𝒞` with maximum degree
`Δ(H) ≤ m(𝒞)`. Every planar graph is a minor of a planar graph of maximum degree `3` (replace each
vertex by a subcubic tree), and likewise for the graphs embeddable in a fixed surface, so `m(𝒞) = 3`
for these classes; for other classes, such as the stars, `m(𝒞)` is infinite. The asker proves
`m(𝒞) ≤ 9` for the `K₃,₃`-minor-free graphs and `m(𝒞) ≤ 22` for the `K₅`-minor-free graphs.
Question 3 of the source: is every proper minor-closed class of finite graphs contained in such a
class `𝒞` with finite `m(𝒞)`? Proper means that the class does not contain all finite graphs.

The containing class must itself be proper: the class of all finite graphs has `m = 3`, so without
this requirement the question would be trivial. The same statement for countable graphs is
Conjecture 6.1 of A. Georgakopoulos, On graph classes with minor-universal elements
(arXiv:2212.05498), the preprint cited by the asker. Questions 1 and 2 of the source ask for natural
classes with finite `m(𝒞)` and for conditions that force it; they are open-ended and not formalized.

`main` states the affirmative answer to Question 3. A disproof is a proper minor-closed class `𝒞` of
finite graphs such that `m(𝒟)` is infinite for every proper minor-closed class `𝒟 ⊇ 𝒞`.

Conventions:
* A finite graph is a pair `⟨n, G⟩` with `G : SimpleGraph (Fin n)`, and a class of finite graphs is
  a set of such pairs. A minor-closed class is closed under isomorphism, since isomorphic graphs are
  minors of each other.
* `G` is a minor of `H` when there are pairwise disjoint sets `B v` of vertices of `H`, one for each
  vertex `v` of `G`, each inducing a connected (hence nonempty) subgraph of `H`, with an edge of `H`
  between `B u` and `B v` whenever `u` and `v` are adjacent in `G`.
* The degree of a vertex is the number of its neighbours, `Set.ncard` of its neighbour set.
-/

namespace OMA.S_mo_434782

/-- `G` is a minor of `H`: there are pairwise disjoint branch sets `B v` of vertices of `H`, each
inducing a connected subgraph of `H`, with an edge of `H` between `B u` and `B v` for every edge
`uv` of `G`. -/
def IsMinor {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ B : V → Set W, (∀ v, (H.induce (B v)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
    ∀ u v, G.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, H.Adj x y

/-- A finite graph: a simple graph on `Fin n` for some `n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- The class `C` is closed under taking minors. -/
def MinorClosed (C : Set FinGraph) : Prop :=
  ∀ G H : FinGraph, H ∈ C → IsMinor G.2 H.2 → G ∈ C

/-- The class `C` is proper: some finite graph is not in `C`. -/
def IsProper (C : Set FinGraph) : Prop :=
  ∃ G : FinGraph, G ∉ C

/-- `m(C)` is finite: for some `d`, every `G ∈ C` is a minor of some `H ∈ C` whose vertices all
have degree at most `d`. -/
def FiniteM (C : Set FinGraph) : Prop :=
  ∃ d : ℕ, ∀ G ∈ C, ∃ H ∈ C, IsMinor G.2 H.2 ∧ ∀ v, (H.2.neighborSet v).ncard ≤ d

/-- Every proper minor-closed class of finite graphs is contained in a proper minor-closed class
`D` with finite `m(D)`. -/
theorem main :
    ∀ C : Set FinGraph, MinorClosed C → IsProper C →
      ∃ D : Set FinGraph, MinorClosed D ∧ IsProper D ∧ C ⊆ D ∧ FiniteM D := by
  sorry

end OMA.S_mo_434782

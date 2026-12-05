import FormalConjectures.Wikipedia.LinearArboricityConjecture

/-!
# The linear arboricity conjecture: split off forests

Credit: @mht77

Akiyama, Exoo and Harary (1980) proved the conjecture for forests; this is a known result.
In a forest of maximum degree `Δ` the edges can be coloured with `⌈Δ/2⌉` colours so that each
vertex meets at most two edges of every colour (remove a leaf edge, colour the rest, and give
the leaf edge a colour used at most once at its other end). Every colour class is acyclic with
degrees at most two, hence a linear forest.

* `H1`: the conjecture for acyclic graphs (the Akiyama–Exoo–Harary theorem for forests).
* `H2`: the remainder, graphs that contain a cycle.

`main` is a case split on whether `G` is acyclic.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3

open LinearArboricityConjecture

/-- Akiyama, Exoo and Harary (1980): the conjecture holds for forests. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsAcyclic → linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- The remainder: graphs with a cycle. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ G.IsAcyclic → linearArboricity G ≤ (G.maxDegree + 2) / 2

theorem main : H1 → H2 →
    type_of% @LinearArboricityConjecture.linear_arboricity_conjecture := by
  intro h1 h2 V _ G _
  by_cases h : G.IsAcyclic
  · exact h1 G h
  · exact h2 G h

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3

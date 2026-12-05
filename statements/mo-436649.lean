import Mathlib

/-!
# Behrend's construction vs. Triangle removal lemma

MathOverflow 436649 asks why Behrend's lower bound on 3-AP-free sets implies
that in the triangle removal lemma (for every epsilon > 0 there exists
delta > 0 such that every n-vertex graph with fewer than delta * n^3 triangles
can be made triangle-free by deleting fewer than epsilon * n^2 edges), one
cannot take delta(epsilon) = exp(-c * (log (1 / epsilon))^2) when c > 0 is
sufficiently small (Zhao, Graph Theory and Additive Combinatorics, Remark 2.5.4).

Formalized here: there exists c0 > 0 such that for every c with 0 < c < c0,
there exist epsilon in (0, 1) and a nonempty finite simple graph G on a finite
vertex type V such that
`#(G.cliqueFinset 3) < exp(-c * (Real.log (1 / epsilon))^2) * (Fintype.card V)^3`
while `G.FarFromTriangleFree epsilon` (so every triangle-free subgraph H <= G
deletes at least epsilon * (Fintype.card V)^2 edges).

Source: https://mathoverflow.net/questions/436649
-/

namespace OMA.S_mo_436649

theorem main :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (ε : ℝ),
        0 < ε ∧ ε < 1 ∧
        ((G.cliqueFinset 3).card : ℝ) <
          Real.exp (-c * (Real.log (1 / ε)) ^ 2) * (Fintype.card V : ℝ) ^ 3 ∧
        G.FarFromTriangleFree ε := by
  sorry

end OMA.S_mo_436649

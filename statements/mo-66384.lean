import Mathlib

/-!
# Minimal-edge graph with diameter two and bounded maximum degree

Source: https://mathoverflow.net/questions/66384
Credit: @Venkat-RJ

Given a vertex count and an upper bound on degree, find a simple undirected
graph of diameter exactly two with the fewest edges, if one exists. The
author specifically asks for degree bound four and reports a search up to
eight vertices. The table below gives the proposed answers through the
order-15 maximum mentioned in the question.

The general part requires a computable finder for all orders and degree
bounds. Its result is zero when no graph exists, or one plus a binary
adjacency code for an optimal graph. Each unordered pair of distinct
vertices uses the bit indexed by its increasing pair in row-major order.
-/

namespace OMA.S_mo_66384

def graphOfCode (n code : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => u < v ∧ code.testBit (u.val*n+v.val) = true)

def qualifies {n : ℕ} (D : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  (∀ v, (G.neighborSet v).ncard ≤ D) ∧
  (∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) ∧
  ∃ u v, u≠v ∧ ¬G.Adj u v

def degreeFourTable : List ℕ := [2,3,4,7,9,11,14,15,18,21,24,28,30]

/-- A finder for all degree bounds, with the complete practical table of
minimum edge counts at degree bound four for orders three through fifteen. -/
theorem main : ∃ findGraph : ℕ → ℕ → ℕ, Computable₂ findGraph ∧
    (∀ n D, (findGraph n D = 0 ↔ ¬∃ G : SimpleGraph (Fin n), qualifies D G) ∧
      ∀ code, findGraph n D = code+1 → qualifies D (graphOfCode n code) ∧
        ∀ G : SimpleGraph (Fin n), qualifies D G →
          (graphOfCode n code).edgeSet.ncard ≤ G.edgeSet.ncard) ∧
    ∀ i : Fin 13, ∃ code, findGraph (i.val+3) 4 = code+1 ∧
      (graphOfCode (i.val+3) code).edgeSet.ncard = degreeFourTable[i.val]! := by
  sorry

end OMA.S_mo_66384

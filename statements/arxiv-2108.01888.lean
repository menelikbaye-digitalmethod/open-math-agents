import Mathlib

/-!
# Haemers' conjecture: almost all graphs are determined by their spectra

Source: https://arxiv.org/abs/2108.01888
(Graphs with at most one generalized cospectral mate)
Credit: @faddat

From the abstract: the paper gives supporting evidence for Haemers' conjecture that
almost all graphs are determined by their spectra.

A graph G on n vertices is determined by its spectrum (DS) if every graph on n vertices
whose adjacency matrix has the same spectrum, that is, the same characteristic
polynomial, is isomorphic to G. Almost all graphs means that the proportion of DS graphs
among the 2^(n choose 2) labelled graphs on n vertices tends to 1 as n tends to infinity.
-/

namespace OMA.S_arxiv_2108_01888

open Classical in
/-- The characteristic polynomial of the adjacency matrix of a graph on `Fin n`. -/
noncomputable def specPoly {n : ℕ} (G : SimpleGraph (Fin n)) : Polynomial ℤ :=
  (G.adjMatrix ℤ).charpoly

/-- `G` is determined by its spectrum. -/
def IsDS {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ H : SimpleGraph (Fin n), specPoly H = specPoly G → Nonempty (G ≃g H)

/-- Haemers' conjecture: the proportion of labelled graphs on `n` vertices that are
determined by their spectrum tends to `1`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (Set.ncard {G : SimpleGraph (Fin n) | IsDS G} : ℝ) /
        (2 : ℝ) ^ (Nat.choose n 2))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2108_01888

import Mathlib
open Matrix

/-!
# Conditions for the graph Laplacian incidence identity

Source: https://mathoverflow.net/questions/335193
Credit: @jaredwilder

READING CHOICES:
- The source considers a finite, unweighted graph without loops or multiple edges; use Mathlib's SimpleGraph.
- Its symmetric adjacency is the adjacency matrix of the underlying undirected graph, not the one-sided directed adjacency matrix.
- One incidence column is indexed by each unordered pair; nonedges have zero columns.
- Each edge is given one of its two orientations by Quot.out; the source permits any orientation.
- Each oriented column has +1 at the first endpoint and -1 at the second, and zero elsewhere.
- Matrices have integer entries, hence the same identity over the reals by scalar extension.
- The conclusion identifies the product with the unnormalized Laplacian degree matrix minus symmetric adjacency.
- The source asks for assumptions under which the identity holds, not uniqueness of an orientation.
-/

namespace OMA.S_mo_335193

noncomputable def orientedIncidence {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V (Sym2 V) ℤ :=
  fun v e =>
    if e ∈ G.incidenceSet v then
      if v = e.out.1 then 1 else -1
    else 0

theorem main :
    ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      orientedIncidence G * (orientedIncidence G)ᵀ = G.lapMatrix ℤ := by
  sorry

end OMA.S_mo_335193

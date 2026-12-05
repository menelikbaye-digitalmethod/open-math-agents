import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic

/-!
# Subgraph counts as a linear statistic of adjacency-matrix powers

Source: https://mathoverflow.net/questions/324822

The source's clarified question requires coefficient matrices to be fixed
for a given pattern S, independently of the host graph G. Their dimensions
may depend on the host size n. The pattern has k vertices and is connected;
the permitted powers are exactly 1,...,k. The inner product is the ordinary
entrywise real inner product. Mathlib's copyCount counts unlabelled,
not necessarily induced, subgraphs isomorphic to S.
-/

namespace OMA.S_mo_324822

noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical exact G.adjMatrix ℝ

noncomputable def statistic {n k : ℕ}
    (coefficients : Fin k → Matrix (Fin n) (Fin n) ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin k, ∑ u : Fin n, ∑ v : Fin n,
    coefficients i u v * (adjacency G ^ (i.val + 1)) u v

theorem main :
    ∀ n k : ℕ, ∀ S : SimpleGraph (Fin k), S.Connected →
      ∃ coefficients : Fin k → Matrix (Fin n) (Fin n) ℝ,
        ∀ G : SimpleGraph (Fin n), (G.copyCount S : ℝ) = statistic coefficients G := by
  sorry

end OMA.S_mo_324822

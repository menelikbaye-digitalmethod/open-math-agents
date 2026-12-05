import Mathlib

/-!
# OEIS A182258: least number of vertices of a simple graph with exactly n spanning trees

Source: https://oeis.org/A182258
Credit: @max-otc

Claim: a(n) = o(log n), where a(n) is the least k such that some simple graph on k vertices has exactly n spanning trees.
Conventions: offset 3. Spanning trees of G on Fin k are the graphs H on Fin k with H ≤ G and H a tree. a is defined via sInf, and the set is nonempty for n ≥ 3 (the n-cycle works).
-/

namespace OMA.S_oeis_a182258

/-- Number of spanning trees of a simple graph on Fin k. -/
noncomputable def numTrees {k : ℕ} (G : SimpleGraph (Fin k)) : ℕ :=
  Set.ncard {H : SimpleGraph (Fin k) | H ≤ G ∧ H.IsTree}

/-- A182258: least k such that some simple graph on k vertices has exactly n spanning trees. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin k), numTrees G = n}

theorem main : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a182258

import Mathlib

/-!
# A060516: Number of series-reduced (or homeomorphically irreducible) graphs with loops on n labeled nodes.

Source: https://oeis.org/A060516
Credit: @jsnider3

R. J. Mathar, Apr 29 2019:
Conjecture: the number of connected graphs of this type is 1, 1, 4, 13, 203, 7754, ... (n>=0).

Conventions:
* Vertex labels are Fin n. Each unordered pair, including a pair with equal entries,
  is an optional edge. A loop contributes two to the degree. Series-reduced means
  that every vertex has degree different from two.
* Connectivity means that every nonempty proper vertex subset has a crossing edge.
  This includes the empty graph as required by the displayed term at n = 0.
* The conjecture specifies six values at n = 0 through 5. The ellipsis gives
  no rule or further value.
-/

namespace OMA.S_oeis_a060516

/-- All possible edges, with the smaller endpoint written first. -/
def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 ≤ e.2

def degree {n : ℕ} (g : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (g.filter fun e => e.1 = v).card + (g.filter fun e => e.2 = v).card

def reducedGraphs (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (edges n).powerset.filter fun g => ∀ v, degree g v ≠ 2

/-- Every nontrivial cut separates the endpoints of some edge. -/
def connectedCount (n : ℕ) : ℕ :=
  ((reducedGraphs n).filter fun g =>
    ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset, s.Nonempty → s ≠ Finset.univ →
      ∃ e ∈ g, ¬ (e.1 ∈ s ↔ e.2 ∈ s)).card

theorem main : (List.range 6).map connectedCount = [1, 1, 4, 13, 203, 7754] := by
  sorry

end OMA.S_oeis_a060516

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Conway–Sloane's covering multiplicity conjecture

Source — https://mathoverflow.net/questions/153777

This is the lattice conjecture in Question 1. A full-rank lattice is the
integer span of a real basis. Its covering radius is the supremum of the
distances to the lattice. The multiplicity counts the interiors of the
balls with that radius, using the convention of Conway and Sloane.
-/

namespace OMA.S_mo_153777

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def latticePoints {n : ℕ} (basis : Module.Basis (Fin n) ℝ (Space n)) : Set (Space n) :=
  Set.range fun a : Fin n → ℤ => ∑ i : Fin n, (a i : ℝ) • basis i

noncomputable def coveringRadius {n : ℕ} (L : Set (Space n)) : ℝ :=
  sSup (Set.range fun x : Space n => Metric.infDist x L)

theorem main :
    ∀ (n : ℕ), 9 ≤ n → ∀ basis : Module.Basis (Fin n) ℝ (Space n),
      let L := latticePoints basis
      ∃ center : Space n, n < (L ∩ Metric.ball center (coveringRadius L)).ncard := by
  sorry

end OMA.S_mo_153777

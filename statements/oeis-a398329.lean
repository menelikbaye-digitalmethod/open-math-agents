import Mathlib

/-!
# Asymptotic ratio for restricted distinct vector partitions

Source: https://oeis.org/A398329
Conjecture: Vaclav Kotesovec

A partition is a finite set of distinct nonzero vectors whose coordinate
sums both equal n. The unrestricted count A219554 permits the unit
vectors and the restricted count A398329 excludes them. Every part
is coordinatewise bounded by n, allowing finite enumeration.
Reference for the unrestricted count: https://oeis.org/A219554
-/

namespace OMA.S_oeis_a398329

open Asymptotics Filter Finset

def partitionCount (minWeight n : ℕ) : ℕ :=
  ((((range (n + 1) ×ˢ range (n + 1)).filter fun p =>
    minWeight ≤ p.1 + p.2).powerset).filter fun s =>
      (∑ p ∈ s, p.1) = n ∧ (∑ p ∈ s, p.2) = n).card

theorem main :
    (fun n : ℕ => (partitionCount 2 n : ℝ)) ~[atTop]
      (fun n : ℕ => (partitionCount 1 n : ℝ) / 4) := by
  sorry

end OMA.S_oeis_a398329

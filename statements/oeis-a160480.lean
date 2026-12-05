import Mathlib

/-!
# OEIS A160480: The Beta triangle read by rows.

Source: https://oeis.org/A160480

OEIS: "Some of our results are conjectures based on numerical evidence, see especially A160481."

Finite check: the first entry of each row is negative.
-/

namespace OMA.S_oeis_a160480

def terms : List ℤ := [-1,-11,1,-299,36,-1,-15371,2063,-85,1,-1285371,182474,-8948,166,-1,-159158691,23364725,-1265182,29034,-287,1,-27376820379,4107797216,-237180483,6171928,-77537,456,-1]

def a (n : ℕ) : ℤ := terms.getD (n - 2) 0

theorem main : ∀ r : ℕ, 2 ≤ r → r ≤ 8 → a ((r - 1) * (r - 2) / 2 + 2) < 0 := by
  sorry

end OMA.S_oeis_a160480

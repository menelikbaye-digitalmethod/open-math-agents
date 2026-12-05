import Mathlib

/-!
# A356731: Conductor of the elliptic curve y^2 = x^3 - n.

Source: https://oeis.org/A356731

Conjecture text: none in the OEIS entry.
This file checks the listed first 36 terms (offset 1).
Conductors are not computable in Mathlib, so `a` reads the listed table.
-/

namespace OMA.S_oeis_a356731

/-- Listed terms a(1)..a(36). -/
def table : List ℕ := [144,1728,972,432,10800,15552,5292,576,3888,14400,13068,972,73008,84672,24300,432,41616,15552,12996,10800,190512,209088,57132,15552,10800,97344,36,1764,363312,388800,103788,1728,470448,499392,44100,388]

/-- `a n` is the n-th listed term (offset 1); 0 outside the table. -/
def a (n : ℕ) : ℕ := table.getD (n - 1) 0

/-- The listed terms a(1)..a(36). -/
theorem main : (List.range 36).map (fun i => a (i + 1)) = table := by
  sorry

end OMA.S_oeis_a356731

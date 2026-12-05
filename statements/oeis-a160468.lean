import Mathlib

/-!
# OEIS A160468: Triangle of polynomial coefficients related to the o.g.f.s of the RES1 polynomials.

Offset 1. Conjecture: the data section of the entry, read as a flat sequence.
-/

namespace OMA.S_oeis_a160468

/-- The listed terms of A160468. -/
def terms : List ℕ :=
  [1,1,2,1,17,26,2,62,192,60,1,1382,7192,5097,502,2,21844,171511,217186,55196,2036,2,
   929569,10262046,20376780,9893440,1089330,16356,4,6404582,94582204,271154544,215114420,
   48673180,2567568,16376,1]

/-- A160468 with offset 1. -/
def a (n : ℕ) : ℕ := terms.getD (n - 1) 0

theorem main : (List.range 37).map (fun i => a (i + 1)) = terms := by
  sorry

end OMA.S_oeis_a160468

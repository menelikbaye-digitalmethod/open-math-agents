import Mathlib

/-!
# A266532: Total number of Y-toothpicks after n-th stage in the "outward" version of the cellular automaton of A160120.

Source: https://oeis.org/A266532
Conjecture: a(n) = 1 + 3*(A160720(n) - 1)/4 = 1 + 3*A267700(n-1), n >= 1.

Conventions: offset 0. Definition lists the OEIS terms through n = 52 only.
-/

namespace OMA.S_oeis_a266532

/-- Listed OEIS terms a(0..52); beyond the table the value is 0. -/
def table : List ℕ :=
  [0,1,4,7,16,19,28,37,58,61,70,79,100,109,130,151,196,199,208,217,238,247,268,289,334,343,364,385,430,451,496,541,634,637,646,655,676,685,706,727,772,781,802,823,868,889,934,979,1072,1081,1102,1123,1168]

def a (n : ℕ) : ℕ := table.getD n 0

/-- Conjectured residue: a(n) = 1 mod 3 for n >= 1 (weak consequence of the conjecture). -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 52 → a n % 3 = 1 := by
  sorry

end OMA.S_oeis_a266532

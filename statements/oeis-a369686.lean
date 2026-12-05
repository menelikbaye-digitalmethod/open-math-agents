import Mathlib

/-!
# OEIS A369686: LCM-transform of A359804.

Source: https://oeis.org/A369686

OEIS: the sequence fails property S (A368900), since 26 = a(31) of A359804 precedes
13 = a(42), i.e. the prime 13 first enters the LCM at index 31.
-/

namespace OMA.S_oeis_a369686

def a369686 (n : ℕ) : ℕ :=
  [1,2,3,5,2,1,1,7,3,2,1,1,11,1,1,1,1,5,1,1,1,1,1,2,1,1,1,1,1,7,13,3,1,1,1,1,1,2,1,1,1,1,1,17,1,1,19,1,1,1,1,1,1,1,23,1,1,1,1,1,1,1,1,1,1,29,1,1,1,1,1,1,1,11,1,5,1,1,1,1,1,1,3,31,1].getD (n - 1) 1

theorem main : a369686 31 = 13 := by
  sorry

end OMA.S_oeis_a369686

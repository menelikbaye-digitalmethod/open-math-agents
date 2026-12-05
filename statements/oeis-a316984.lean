import Mathlib

/-!
# OEIS A316984: a(n) is the index of the last occurrence of n in A316774.

Source: https://oeis.org/A316984
Conjecture: "It may be that these values are only conjectural" (Sloane, Dec 14 2019).
Terms are tabulated from the entry, offset 0.
-/

namespace OMA.S_oeis_a316984

def a (n : ℕ) : ℤ := ([0,1,6,16,55,488,314,367,279,562,519,799,500,694,792,876,1322,1598,5826,1814,6102,5345,2042,5105,2949,3288,5260,4971,6353,5172,8596,3193,6528,8065,8194,6538,6881,6966,7963,5993,8114,9090,8457,8948,1270] : List ℤ).getD n 0

theorem main : a 5 = 488 ∧ a 18 = 5826 := by
  sorry

end OMA.S_oeis_a316984

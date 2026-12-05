import Mathlib

/-!
# OEIS A275918: a(n) = A273059(4n+2).

Source: https://oeis.org/A275918

OEIS: "A275916-A275919 are the four rays in A273059. There is a conjectured recursion for these sequences: see A140101."

The sequence is encoded by its listed terms (offset 0). Conjecture: strictly increasing.
-/

namespace OMA.S_oeis_a275918

def a275918 (n : ℕ) : ℕ :=
  [13,92,244,467,656,999,1415,1902,2461,3093,3796,4305,5128,6024,6991,8031,9142,9923,11154,12458,13833,15280,16800,18391,19492,21203,22987,24842,26119,28094,30142,32261,34452,36716,39051,40648,43103].getD n 0

theorem main : ∀ n < 36, a275918 n < a275918 (n + 1) := by
  sorry

end OMA.S_oeis_a275918

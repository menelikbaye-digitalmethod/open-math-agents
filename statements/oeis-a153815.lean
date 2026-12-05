import Mathlib

/-!
# OEIS A153815

Conjecture: The first listed term is 127.
-/

namespace OMA.S_oeis_a153815

def a (n : ℕ) : ℕ :=
  [127, 136, 196, 213, 233, 256, 289, 368, 379, 380, 399, 401, 462, 509, 519, 531,
    568, 580, 596, 619, 627, 639, 655, 669, 693, 696, 705, 716, 729, 767, 779, 795,
    796, 809, 820, 849, 858, 871, 888, 965, 994, 996][n - 1]!

theorem main : a 1 = 127 := by
  sorry

end OMA.S_oeis_a153815

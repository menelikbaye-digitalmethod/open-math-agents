import OMAStatements.S_oeis_a061232
import Mathlib

-- Problem: Prime counts between consecutive factorials (OEIS A061232)
-- At n = 3: a(3)/a(2) = 6/2 = 3 < 3 + 1/2. Evaluated by the kernel (pi(24) - pi(6) = 6, pi(6) - pi(2) = 2).

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061232.main) := fun h => by
  have := (h 3 (by norm_num)).1
  revert this
  decide +kernel

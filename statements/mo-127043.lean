import Mathlib

/-!
# The derangements of four objects

The question sums characters of the symmetric group over its derangements (an exercise in Stanley's
Enumerative Combinatorics). Formalized here: the size of that index set for `n = 4`: there are exactly
`9` derangements of four objects.

Source: https://mathoverflow.net/questions/127043
-/

namespace OMA.S_mo_127043

theorem main : Fintype.card (derangements (Fin 4)) = 9 := by
  sorry

end OMA.S_mo_127043

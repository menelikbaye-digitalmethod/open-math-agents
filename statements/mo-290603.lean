import Mathlib

/-!
# The derangements of five objects

The question decomposes the span `Vₙ` of the derangements of `Sₙ` under conjugation. Formalized here: the
dimension of that span for `n = 5`: there are exactly `44` derangements of five objects.

Source: https://mathoverflow.net/questions/290603
-/

namespace OMA.S_mo_290603

theorem main : Fintype.card (derangements (Fin 5)) = 44 := by
  sorry

end OMA.S_mo_290603

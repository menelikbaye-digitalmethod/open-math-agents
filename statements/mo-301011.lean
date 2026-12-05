import Mathlib

/-!
# Lagrange's four squares

The question asks for faster algorithms that write a large `n` as a sum of four squares, starting
from Lagrange's theorem. Formalized here: the existence statement those algorithms compute: every
natural number is `a² + b² + c² + d²` for some naturals `a`, `b`, `c`, `d`.

Source: https://mathoverflow.net/questions/301011
-/

namespace OMA.S_mo_301011

theorem main : ∀ n : ℕ, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  sorry

end OMA.S_mo_301011

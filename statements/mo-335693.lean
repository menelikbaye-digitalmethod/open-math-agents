import Mathlib

/-!
# Primitive roots modulo a prime

The question asks when different powers of a primitive root can lie in a common subspace. Formalized
here: the existence of primitive roots that the question presupposes: for a prime `p` the unit group of
`ℤ/pℤ` is cyclic.

Source: https://mathoverflow.net/questions/335693
-/

namespace OMA.S_mo_335693

theorem main : ∀ (p : ℕ) [Fact p.Prime], IsCyclic (ZMod p)ˣ := by
  sorry

end OMA.S_mo_335693

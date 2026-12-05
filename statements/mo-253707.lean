import Mathlib

/-!
# Primitive roots modulo a prime

The question counts primes with constraints on the prime divisors of `p - 1`, in the setting of Artin's
conjecture on primitive roots. Formalized here: the existence of primitive roots that the conjecture is
about: for a prime `p` the unit group of `ℤ/pℤ` is cyclic.

Source: https://mathoverflow.net/questions/253707
-/

namespace OMA.S_mo_253707

theorem main : ∀ (p : ℕ) [Fact p.Prime], IsCyclic (ZMod p)ˣ := by
  sorry

end OMA.S_mo_253707

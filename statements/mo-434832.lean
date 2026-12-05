import Mathlib

/-!
The question asks for asymptotics of a sum of gcd(n, ord_n(a)) over n and a. This file states the
classical constraint on those orders, from Euler's theorem: the multiplicative order of a unit
modulo n divides φ(n).

Source: https://mathoverflow.net/questions/434832
-/

namespace OMA.S_mo_434832

/-- The order of a unit modulo n divides φ(n). -/
theorem main : ∀ (n : ℕ) (a : (ZMod n)ˣ), orderOf a ∣ Nat.totient n := by
  sorry

end OMA.S_mo_434832

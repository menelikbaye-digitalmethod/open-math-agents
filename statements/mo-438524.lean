import Mathlib

/-!
The question asks about a weak elliptic analogue of Artin's primitive root conjecture. Artin's
conjecture concerns how often a fixed integer is a primitive root modulo p; it rests on the classical
fact stated here: for every prime p, the unit group of ℤ/pℤ is cyclic, so a primitive root exists.

Source: https://mathoverflow.net/questions/438524
-/

namespace OMA.S_mo_438524

/-- Primitive roots exist modulo every prime. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := by
  sorry

end OMA.S_mo_438524

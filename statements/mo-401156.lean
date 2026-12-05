import Mathlib

/-!
The question asks for the best effective and unconditional upper bound for r(p), the smallest
prime r with (r/p) = 1. This file states the case r = 2: for an odd prime p, 2 is a square mod p
exactly when p ≡ ±1 (mod 8), so r(p) = 2 for those primes and r(p) ≥ 3 for the others.

Source: https://mathoverflow.net/questions/401156
-/

namespace OMA.S_mo_401156

/-- For an odd prime p, 2 is a square mod p exactly when p ≡ 1 or 7 (mod 8). -/
theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    (IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7) := by
  sorry

end OMA.S_mo_401156

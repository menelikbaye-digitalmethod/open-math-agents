import Mathlib

/-!
The question asks when the Miller-Rabin test becomes faster than trial division. Miller-Rabin
rests on Fermat's little theorem, which this file states: for a prime p and an integer a not
divisible by p, a^(p - 1) ≡ 1 (mod p).

Source: https://mathoverflow.net/questions/126366
-/

namespace OMA.S_mo_126366

/-- Fermat's little theorem. -/
theorem main : ∀ p a : ℕ, p.Prime → ¬ p ∣ a → a ^ (p - 1) ≡ 1 [MOD p] := by
  sorry

end OMA.S_mo_126366

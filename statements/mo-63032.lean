import Mathlib

/-!
The question asks for another simple formula for r₂(n), the number of ways to write n as a sum of
two squares, and quotes the classical one, which gives r₂(n) = 0 when some prime q ≡ 3 (mod 4)
divides n to an odd power. This file states that zero criterion: n is a sum of two squares exactly
when every prime factor q ≡ 3 (mod 4) of n has even exponent.

Source: https://mathoverflow.net/questions/63032
-/

namespace OMA.S_mo_63032

/-- r₂(n) > 0 exactly when every prime factor q ≡ 3 (mod 4) of n has even exponent. -/
theorem main : ∀ n : ℕ, (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔
    ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := by
  sorry

end OMA.S_mo_63032

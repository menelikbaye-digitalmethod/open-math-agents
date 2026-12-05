import Mathlib

/-!
# A three-prime example with least common shift six

For the three primes 5,7,11, every even d for which 5+d and 7+d are
both prime is divisible by 6: otherwise one of them would be a larger
multiple of 3. The shift d=6 works for all three primes, yielding 11,13,17.
Thus the least positive even common shift for this particular triple is 6.

Source: https://mathoverflow.net/questions/219550
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_219550

theorem main :
    (∀ d : ℕ, Even d → (5+d).Prime → (7+d).Prime → 6 ∣ d) ∧
    (5+6 : ℕ).Prime ∧ (7+6 : ℕ).Prime ∧ (11+6 : ℕ).Prime := by sorry

end OMA.S_mo_219550
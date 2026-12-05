import Mathlib

/-!
# A308324: Numbers which can be written in the form m^k - m with m an odd prime and k a positive integer.

Source: https://oeis.org/A308324
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A308324 (Craig J. Beisel, May 20 2019): Besides the
trivial example a(1)=0, the only known term which has two representations is a(24) = 2184 = 3^7 -
3 = 13^3 - 13. It is conjectured by Bennett to be the only term with this property.

Conventions:
* The sequence has offset 1 (data 0, 6, 20, 24, 42, 78, 110, 120, 156, 240, 272, 336, ...).
* A representation of a term is a pair (m, k) with m an odd prime and k a positive integer, the
  term being m^k - m (an exact subtraction). The statement says that if two different pairs give
  the same number, then this number is 0 (the trivial example, k = 1) or 2184.
-/

namespace OMA.S_oeis_a308324

/-- The conjecture recorded in A308324. -/
theorem main : ∀ m k m' k' : ℕ, m.Prime → Odd m → 0 < k → m'.Prime → Odd m' → 0 < k' → (m, k) ≠ (m', k') →
    m ^ k - m = m' ^ k' - m' → (m ^ k - m = 0 ∨ m ^ k - m = 2184) := by
  sorry

end OMA.S_oeis_a308324

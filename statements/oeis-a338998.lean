import Mathlib

/-!
# A338998: Composite numbers k such that phi(k) divides p*(k - 1) for some prime factor p of k - 1.

Source: https://oeis.org/A338998
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A338998 (Tomohiro Yamada, Nov 18 2020), Lehmer
conjecture quoted in the comment: Lehmer conjectured that no such numbers exist.

Conventions:
* The sequence has offset 1 (data 1729, 12801, 5079361, 34479361, 3069196417, 23915494401, ...).
* The numbers in question are the n satisfying y * phi(n) = n - 1 for some integer y > 1 (phi is
  `Nat.totient`); the conjecture says that this equation has no solution with y > 1.
-/

namespace OMA.S_oeis_a338998

/-- The conjecture recorded in A338998. -/
theorem main : ∀ n y : ℕ, 1 < y → y * Nat.totient n ≠ n - 1 := by
  sorry

end OMA.S_oeis_a338998

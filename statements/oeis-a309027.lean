import Mathlib

/-!
# A309027: Prime powers of the form 12*c^2 + 4*c + 3, where c is an arbitrary integer.

Source: https://oeis.org/A309027
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A309027 (Michel Marcus, Jul 08 2019): It is conjectured
that all terms are prime.

Conventions:
* The sequence has offset 1 (data 3, 11, 19, 43, 59, 179, 211, 283, 563, 619, 739, 1163, ...).
* The terms are the natural numbers v with v = 12*c^2 + 4*c + 3 for some integer c that are prime
  powers (`IsPrimePow`).
-/

namespace OMA.S_oeis_a309027

/-- The conjecture recorded in A309027. -/
theorem main : ∀ (c : ℤ) (v : ℕ), (v : ℤ) = 12 * c ^ 2 + 4 * c + 3 → IsPrimePow v → v.Prime := by
  sorry

end OMA.S_oeis_a309027

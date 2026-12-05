import Mathlib

/-!
# A131280: Sums of exactly 4 positive octahedral numbers A005900.

Source: https://oeis.org/A131280
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A131280 (Jonathan Vos Post, Oct 21 2007), Pollock
octahedral conjecture quoted in the comment: Pollock (1850) conjectured that every number is the
sum of at most 7 octahedral numbers.

Conventions:
* The sequence has offset 1 (data 4, 9, 14, 19, 22, 24, 27, 32, 37, 40, 45, 47, ...).
* The octahedral numbers (A005900) are k*(2*k^2+1)/3 for k >= 0 (the division is exact); allowing
  the value 0, `a sum of at most 7` is a sum of exactly 7, with x : Fin 7 -> ℕ. Every natural
  number n is meant.
-/

namespace OMA.S_oeis_a131280

/-- The conjecture recorded in A131280. -/
theorem main : ∀ n : ℕ, ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n := by
  sorry

end OMA.S_oeis_a131280

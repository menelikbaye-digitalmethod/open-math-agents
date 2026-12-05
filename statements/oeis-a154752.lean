import Mathlib

/-!
# A154752: Least prime p (or 0) such that n = p + T, where T is a triangular number (A000217), or -1 if there is no such representation.

Source: https://oeis.org/A154752
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A154752 (T. D. Noe, Jan 17 2009): Zhi-Wei Sun
conjectures that only n=216 has no such representation.

Conventions:
* The sequence has offset 1 (data 0, 2, 0, 3, 2, 0, 7, 2, 3, 0, 5, 2, ...).
* A representation of n is n = p + T with p prime and T = t*(t+1)/2 a triangular number (t >= 0),
  or, by the `(or 0)` of the definition (a(n) = 0 exactly when n is triangular), n = T itself. The
  conjecture says that every n >= 1 other than 216 has a representation (that 216 has none is a
  finite check, not part of the statement).
-/

namespace OMA.S_oeis_a154752

/-- The conjecture recorded in A154752. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 216 → (∃ t : ℕ, n = t * (t + 1) / 2) ∨
    ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2 := by
  sorry

end OMA.S_oeis_a154752

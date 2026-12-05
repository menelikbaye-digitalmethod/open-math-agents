import Mathlib

/-!
# A242444: Number of squares k^2 < n with k^2*p == 1 (mod n) for some prime p < n.

Source: https://oeis.org/A242444
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A242444 (Zhi-Wei Sun, May 14 2014): According to the
conjecture in A242441, a(n) > 0 for all n > 1848.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, ...).
* a(n) > 0 says that a square k^2 < n with k^2*p == 1 (mod n) for some prime p < n exists; the
  congruence is the Mathlib `Nat.ModEq`.
-/

namespace OMA.S_oeis_a242444

/-- The conjecture recorded in A242444. -/
theorem main : ∀ n : ℕ, 1848 < n → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  sorry

end OMA.S_oeis_a242444

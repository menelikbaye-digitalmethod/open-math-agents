import Mathlib

/-!
# A368161: a(n) = least perfect power m that is the sum of n consecutive perfect powers, or -1 if m does not exist.

Source: https://oeis.org/A368161
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A368161 (J. Stauduhar and Tim Peters, Dec 14 2023): It
is conjectured that m always exists.

Conventions:
* The sequence has offset 1 (data 1, 25, 441, 100, 169, 289, 121, 2395417249, ...).
* A perfect power (A001597) is 1 or b^e with b >= 2, e >= 2, i.e. b^e with b >= 1 and e >= 2
  (predicate `PPow`); `Nat.nth PPow i` is the (i+1)-st perfect power (0-indexed: 1, 4, 8, 9, ...).
  n consecutive perfect powers are Nat.nth PPow (i + k) for k < n. m always exists says that for
  every n >= 1 (the offset) some such sum is a perfect power.
-/

namespace OMA.S_oeis_a368161

/-- m is a perfect power (A001597): 1 or b^e with b, e >= 2. -/
def PPow (m : ℕ) : Prop := ∃ b e : ℕ, 1 ≤ b ∧ 2 ≤ e ∧ m = b ^ e

/-- The conjecture recorded in A368161. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ, PPow (∑ k ∈ Finset.range n, Nat.nth PPow (i + k)) := by
  sorry

end OMA.S_oeis_a368161

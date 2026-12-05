import Mathlib

/-!
# A109926: Least k such that k-2^r is prime for n values of r. Index of the first occurrence of n in A109925.

Source: https://oeis.org/A109926
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A109926 (Amarnath Murthy, Jul 17 2005), first
conjecture (Robert G. Wilson v): Conjecture: a(n)==0 (mod 3) for n > 2.

Conventions:
* The sequence has offset 0 (data 1, 3, 4, 15, 21, 45, 75, 465, 1095, 2145, 4935, 14955, ...).
* cnt m is the number of r >= 0 such that m - 2^r is prime (only r with 2^r < m matter; these
  satisfy r < m, so r ranges over `Finset.range m`).
* a(n) is the least k with cnt k = n; the conjecture is stated for every such least k (`IsLeast`),
  i.e. it claims 3 divides a(n) whenever a(n) exists, for every n > 2.
-/

namespace OMA.S_oeis_a109926

/-- The number of r such that m - 2^r is prime. -/
def cnt (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun r => 2 ^ r < m ∧ (m - 2 ^ r).Prime)).card

/-- The conjecture recorded in A109926. -/
theorem main : ∀ n : ℕ, 2 < n → ∀ k : ℕ, IsLeast {m : ℕ | cnt m = n} k → 3 ∣ k := by
  sorry

end OMA.S_oeis_a109926

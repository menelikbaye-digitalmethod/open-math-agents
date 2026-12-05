import Mathlib

/-!
# A382050: a(n) = least positive integer m such that when m*(m+1) is written in base n, it is zeroless and contains every single nonzero digit exactly once, or 0 if no such number exists.

Source: https://oeis.org/A382050
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A382050 (Chai Wah Wu, Mar 13 2025): Conjecture: a(n) >
0 if n > 5 and n <> 3 (mod 4).

Conventions:
* The sequence has offset 2 (data 0, 0, 5, 0, 79, 0, 650, 2716, 17846, 0, 277166, 1472993, ...).
* The base-n digits of m*(m+1) are `Nat.digits n (m * (m + 1))`; `zeroless and contains every
  single nonzero digit exactly once` says that this list is a permutation (`List.Perm`) of 1, ...,
  n-1 (`List.range' 1 (n - 1)`). a(n) > 0 says that a positive integer m with this property
  exists.
-/

namespace OMA.S_oeis_a382050

/-- The conjecture recorded in A382050. -/
theorem main : ∀ n : ℕ, 5 < n → n % 4 ≠ 3 → ∃ m : ℕ, 0 < m ∧
    (Nat.digits n (m * (m + 1))).Perm (List.range' 1 (n - 1)) := by
  sorry

end OMA.S_oeis_a382050

import Mathlib

/-!
# A119242: least k with exactly n powerful numbers between k^2 and (k+1)^2

Source: https://oeis.org/A119242
Credit: @jarrettbranch

A119242 is the least number `k` such that there are exactly `n` powerful numbers between `k^2` and
`(k+1)^2`: `1, 2, 5, 31, 234, ...` (offset 0). The entry records: *Pettigrew gives a(1)-a(6) in
table 14. He conjectures that k exists for every n.*

Conventions:
* A powerful number is a positive integer `m` such that `p^2 ∣ m` for every prime `p ∣ m`.
* "Between" is strict, as the data require: `a(0) = 1` because neither `2` nor `3` is powerful,
  and `a(1) = 2` because `8` is the only powerful number strictly between `4` and `9`.
* `main` states that for every `n ≥ 0` some `k ≥ 1` has exactly `n` powerful numbers strictly
  between `k^2` and `(k+1)^2`.
-/

namespace OMA.S_oeis_a119242

/-- `m` is powerful: `m ≥ 1` and every prime factor of `m` divides it at least twice. -/
def IsPowerful (m : ℕ) : Prop := 1 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

/-- Pettigrew's conjecture (OEIS A119242): for every `n` there is `k` with exactly `n` powerful
numbers strictly between `k^2` and `(k+1)^2`. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
    {m : ℕ | k ^ 2 < m ∧ m < (k + 1) ^ 2 ∧ IsPowerful m}.ncard = n := by
  sorry

end OMA.S_oeis_a119242

import Mathlib

/-!
# A119018: smallest unused number sharing a factor with n and with a(n-1)

Source: https://oeis.org/A119018
Credit: @jarrettbranch

A119018 is `a(1) = 1`; `a(n)` is the smallest number not yet used that is not relatively prime to
`n` nor relatively prime to `a(n-1)`: `1, 2, 6, 4, 10, 8, 14, 12, 3, 15, ...`. The entry records:
*Conjecture: this sequence includes every integer greater than 1.*

Conventions:
* "Number" means positive integer, as in the data. (`0` is not relatively prime to anything
  except `1`, but it never occurs.)
* `terms n` is the list `[a(1), ..., a(n+1)]`. The next term `a(n+2)` is the least positive `m`
  not in the list with `gcd(m, n+2) ≠ 1` and `gcd(m, a(n+1)) ≠ 1`. Such an `m` always exists
  (large multiples of `(n+2) * a(n+1)`; note `a(n+1) ≥ 2` once `n ≥ 1`), so `sInf` is the actual
  minimum.
-/

namespace OMA.S_oeis_a119018

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | 1 ≤ m ∧ m ∉ L ∧ Nat.gcd m (n + 2) ≠ 1 ∧ Nat.gcd m (L.getLast?.getD 1) ≠ 1}]

/-- OEIS A119018 conjecture: every integer greater than 1 occurs in the sequence. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, m ∈ terms n := by
  sorry

end OMA.S_oeis_a119018

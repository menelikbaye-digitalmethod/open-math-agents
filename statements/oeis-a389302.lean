import Mathlib

/-!
# OEIS A389302: positions of records in A389235

Source: https://oeis.org/A389302
Credit: @max-otc

Conjecture: a(n) = 1008*10^(n-2) for n > 7, where a lists the positions of records in A389235 (offset 1).
Conventions: A389235(n) counts the Harshad steps n -> n / digitsum(n), repeated until a non-Harshad number
or a power of 10 is reached (a power of 10 is exactly a number with digit sum 1). Records are strict
new maxima at positions k ≥ 2 (position 1, value 0, is not listed in the data). a(n) is the n-th such position (n ≥ 1).
The fuel argument is only a termination device; n steps always suffice, since each step strictly decreases the number.
-/

namespace OMA.S_oeis_a389302

/-- Decimal digit sum. -/
def ds (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- Step counter with fuel: stop at a power of 10 (digit sum 1) or a non-Harshad number, else divide by the digit sum. -/
def steps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if ds n = 1 then 0
    else if ds n ∣ n then 1 + steps fuel (n / ds n)
    else 0

/-- A389235(n). -/
def H (n : ℕ) : ℕ := steps n n

/-- k is a record position: k ≥ 2 and H k exceeds H m for all 1 ≤ m < k. -/
def isRecord (k : ℕ) : Prop := 2 ≤ k ∧ ∀ m, 1 ≤ m → m < k → H m < H k

/-- A389302(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth isRecord (n - 1)

theorem main : ∀ n : ℕ, 7 < n → a n = 1008 * 10 ^ (n - 2) := by
  sorry

end OMA.S_oeis_a389302

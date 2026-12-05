import Mathlib

/-!
# A402181 vs A095412 shifted index conjecture

Source: https://oeis.org/A402181
Credit: @max-otc

Claim: a(n) = A095412(n+5) for all n ≥ 2, where a = A402181 and A095412 are both of offset 1.
Conventions: a(n) is the n-th (1-indexed) k with the property, so it is `Nat.nth P (n-1)`. A095412(m) is `Nat.nth Q (m-1)`.
Concatenation of x and y is x * 10^(number of digits of y) + y, with '0' counted as one digit.
Not stated here: the comment about 2^86 being the largest zero-free power of 2.
-/

namespace OMA.S_oeis_a402181

/-- Decimal concatenation of the strings of `x` and `y`, where `0` has length one. -/
def cat (x y : ℕ) : ℕ := x * 10 ^ (max 1 (Nat.digits 10 y).length) + y

/-- k such that concatenating the digit sum and digit product of 2^k, in either order, gives a power of 2. -/
def P (k : ℕ) : Prop :=
  ∃ m : ℕ,
    (cat (Nat.digits 10 (2 ^ k)).sum (Nat.digits 10 (2 ^ k)).prod = 2 ^ m) ∨
    (cat (Nat.digits 10 (2 ^ k)).prod (Nat.digits 10 (2 ^ k)).sum = 2 ^ m)

/-- k such that the digit sum of 2^k is a power of 2 (A095412). -/
def Q (k : ℕ) : Prop := ∃ m : ℕ, (Nat.digits 10 (2 ^ k)).sum = 2 ^ m

theorem main : ∀ n : ℕ, 2 ≤ n → Nat.nth P (n - 1) = Nat.nth Q (n + 4) := by
  sorry

end OMA.S_oeis_a402181

import Mathlib

namespace OMA.S_oeis_a321137

open Function

def digitProduct (n : ℕ) : ℕ :=
  if n = 0 then 0 else (Nat.digits 14 n).prod

/-- A reduced number is the smallest integer with its base-14 digit product. -/
def Reduced (n : ℕ) : Prop :=
  ∀ m : ℕ, digitProduct m = digitProduct n → n ≤ m

def Persistence (n k : ℕ) : Prop :=
  IsLeast {i : ℕ | (digitProduct^[i]) n < 14} k

/-- The finiteness conjecture in A321137, with the stated exception for
multiplicative persistence two.
Source: https://oeis.org/A321137 -/
theorem main :
    ∀ k : ℕ, k ≠ 2 → {n : ℕ | Reduced n ∧ Persistence n k}.Finite := by
  sorry

end OMA.S_oeis_a321137

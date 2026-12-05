import Mathlib.Data.Nat.Digits.Defs

/-!
# OEIS A339752: decimal digit-count coincidences

Source: https://oeis.org/A339752
The count includes the standard decimal expansions of the positive integers,
with no leading zeros.
-/
namespace OMA.S_oeis_a339752

def digitCount (d n : ℕ) : ℕ := (Nat.digits 10 n).count d

def cumulative (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cumulative d n + digitCount d (n + 1)

/-- The n-th occurrence of at least one digit lies in the expansion of n. -/
def Coincidence (n : ℕ) : Prop :=
  0 < n ∧ ∃ d < 10, cumulative d (n - 1) < n ∧ n ≤ cumulative d n

theorem main : IsGreatest {n : ℕ | Coincidence n} 100559404366 := by
  sorry

end OMA.S_oeis_a339752

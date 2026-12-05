import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card

/-!
# Fibonacci numbers with their index as a base-five suffix

Source: https://oeis.org/A321170, Lars Blomberg.
Credit: @darylmartis
-/

namespace OMA.S_oeis_a321170

/-- The sequence starts with 1. A positive index has `log 5 n + 1` base-five digits. -/
abbrev IsTerm (n : ℕ) : Prop :=
  0 < n ∧ Nat.fib n % 5 ^ (Nat.log 5 n + 1) = n

def gapPattern (m : ℕ) : List ℕ :=
  let x := 5 ^ (m - 2) - 5
  let y := 2 * (5 ^ (m - 2) + 5)
  let triple := [x, y, x]
  (List.replicate 6 triple).flatten ++ [x, 4, y - 4, x] ++
    (List.replicate 11 triple).flatten ++ [x, y - 4, 4, x] ++
    (List.replicate 6 triple).flatten

/-- The OEIS index starts at 1. Count the terms strictly before the anchor.
The partial sums beginning there list every term through the next anchor,
in increasing order since every prescribed difference is positive. -/
theorem main : ∀ m : ℕ, 4 ≤ m →
    ((Finset.range (5 ^ m)).filter IsTerm).card + 1 = 39 + (m - 4) * 77 ∧
    ∀ n : ℕ, 5 ^ m ≤ n → n ≤ 5 ^ (m + 1) →
      (IsTerm n ↔ n ∈ (gapPattern m).scanl (· + ·) (5 ^ m)) := by
  sorry

end OMA.S_oeis_a321170

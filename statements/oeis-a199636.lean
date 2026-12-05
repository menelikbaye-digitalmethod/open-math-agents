import Mathlib

/-!
# A199636: Irregular rows of odd numbers that produce n even numbers in their Collatz iteration

Source: https://oeis.org/A199636 (T. D. Noe, Nov 14 2011). Offset 4: row n (n >= 4) lists the
odd numbers whose Collatz iteration (x -> x/2 for even x, x -> 3x+1 for odd x, run until 1 is
reached) contains exactly n even numbers. Example rows: 4: 5; 5: 3; 6: 21; 7: 13; 8: 85;
9: 17, 53; 10: 11, 35, 113, 341.

Comment in the entry: it is conjectured that every odd number greater than 1 eventually
appears in this sequence.

Formalization. `inRow n m` says that `m` is odd, its iteration reaches 1 for the first time
after `k` steps, and exactly `n` of the terms `m, c(m), ..., c^k(m)` are even. The conjecture
states that every odd `m > 1` lies in some row `n >= 4`.
-/

namespace OMA.S_oeis_a199636

/-- The Collatz map: `x / 2` for even `x`, `3x + 1` for odd `x`. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- `m` belongs to row `n` of A199636. -/
def inRow (n m : ℕ) : Prop :=
  m % 2 = 1 ∧
    ∃ k : ℕ, collatz^[k] m = 1 ∧ (∀ j < k, collatz^[j] m ≠ 1) ∧
      ((Finset.range (k + 1)).filter (fun j => collatz^[j] m % 2 = 0)).card = n

theorem main : ∀ m : ℕ, m % 2 = 1 → 1 < m → ∃ n : ℕ, 4 ≤ n ∧ inRow n m := by
  sorry

end OMA.S_oeis_a199636

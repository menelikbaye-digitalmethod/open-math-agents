import Mathlib

/-!
# A118739: Let L_n be the infinite sequence formed by starting with 1 and repeatedly placing the first digit at the end of the number and adding n to get the next term. If L_n eventually reaches a cycle, sequence gives length of that cycle, otherwise -1.

Source: https://oeis.org/A118739
Credit: @sobrien032

Definition (Luc Stevens, 2006; OEIS revision 11, December 26, 2017). The offset
`1,1` means the increment `n` starts at 1 and the first listed term has absolute
value greater than 1. Within each orbit, step `0` is the initial value `L_n(0) = 1`,
as in the entry's Maple program. The next step takes the ordinary decimal
expansion of the current value, moves its first digit to the end, reads the
result as a natural number, and adds `n`. Thus one digit rotates to itself,
and any leading zeros in the rotated string are discarded. For example,
`104` rotates to `41` before adding `5` in the orbit `L_5`.

For a positive value `x`, the highest decimal place is `w = 10^(Nat.log 10 x)`.
The first digit is `x / w` and the remaining digits have value `x % w`, so
rotation gives `10 * (x % w) + x / w`. This formula also sends `0` to `0`.
All orbit states are positive for the allowed increments.

"It is conjectured that L_n always reaches a cycle."

For each `n ≥ 1`, having two equal states at times `i < j` is equivalent to
eventually reaching a cycle, since each state determines its successor.
A118739 lists the least positive period of that eventual cycle, or `-1` if
there is no cycle. The conjecture concerns existence of a cycle. The five
separate empirical period formulas in the entry concern `a(10^k)`,
`a(2*10^k)`, `a(2*10^k-1)`, `a(10^k+1)` for `k ≥ 2`, and
`a(2*10^k+1)` for `k ≥ 1`.
-/

namespace OMA.S_oeis_a118739

/-- Move the leading decimal digit of `x` to the units place. -/
def rotateLeft (x : ℕ) : ℕ :=
  let w := 10 ^ Nat.log 10 x
  10 * (x % w) + x / w

/-- `L n k` is the state after `k` steps with increment `n`. -/
def L (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => rotateLeft (L n k) + n

/-- Every orbit with a positive increment eventually reaches a cycle. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i j : ℕ, i < j ∧ L n i = L n j := by
  sorry

end OMA.S_oeis_a118739

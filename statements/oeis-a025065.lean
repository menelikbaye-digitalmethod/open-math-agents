import Mathlib

/-!
# A025065: Number of palindromic partitions of n.

Source: https://oeis.org/A025065
Credit: @jsnider3

Conjecture: a(n) is the length of maximal initial segment of A308355(n-1) that is identical to row n of A128628, for n >= 2. - Clark Kimberling, May 24 2019

Conventions:
* A025065 starts at n = 0. A partition admits a palindromic ordering precisely when at most one part size occurs with odd multiplicity.
* Rows of A128628 start at n = 1. Each row lists the partition lengths in decreasing lexicographic order of their nonincreasing part lists.
* A308355 is a single limiting row. The expression A308355(n-1) denotes a scalar if read literally. We compare row n with the prefix of the limiting row, as the adjacent entry describes. Since row n is finite, its common-prefix length with the limit is its eventual common-prefix length with row m.
* We retain the indices printed in A025065. The formula printed in A308355 and used in statements/oeis-a308355.lean instead compares row n with the partition count at n+1. At n = 3 the distinction matters: row 3 begins 1, 2, 3 and the limit begins 1, 2, 2. Their common prefix has length A025065(3) = 2, whereas A025065(4) = 4.
-/

namespace OMA.S_oeis_a025065

/-- Partitions of the remaining total with a part-size cap and a length cap.
    For total n, an initial length cap n includes every positive-part partition. -/
def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, total, _ => if total = 0 then [[]] else []
  | fuel+1, total, cap =>
    if total = 0 then [[]] else
      (List.range (min total cap)).reverse.flatMap fun j =>
        (parts fuel (total-(j+1)) (j+1)).map (fun tail => (j+1)::tail)

def row (n : ℕ) : List ℕ := (parts n n n).map List.length

def palCount (n : ℕ) : ℕ :=
  ((parts n n n).filter fun xs =>
    (xs.eraseDups.filter fun d => xs.count d % 2 == 1).length ≤ 1).length

def common : List ℕ → List ℕ → ℕ
  | a::xs, b::ys => if a = b then 1 + common xs ys else 0
  | _, _ => 0

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ M : ℕ, ∀ m ≥ M,
    common (row n) (row m) = palCount n := by
  sorry

end OMA.S_oeis_a025065

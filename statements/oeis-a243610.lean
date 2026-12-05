import Mathlib

/-!
# A243610: irregular triangle of all the integers built by x -> 2x and x -> 1 - 2x

Source: https://oeis.org/A243610

Conjecture (comment in A243610, Clark Kimberling, Jun 08 2014):
"Let F = A000045 (the Fibonacci numbers). To construct the array, decree the first 4 rows as
in the Example. Thereafter, row n consists of F(n) numbers in increasing order, generated as
follows: the F(n-1) numbers 2*x from x in row n-1, together with the F(n-2) numbers 1 - 2*x
from numbers x in row n-2. [...] Conjecture: Every row contains F(k) or -F(k) for some k."

Formalization notes.
* Rows are numbered from 1 (offset 1). The first four rows are decreed by the Example:
  `1`; `0, 2`; `-1, 4`; `-3, -2, 8`. For `n ≥ 5`, row `n` is
  `{2x : x ∈ row (n-1)} ∪ {1 - 2x : x ∈ row (n-2)}`, as in the comment.
* A row is stored as a `Finset ℤ`; the order of a row (increasing) does not matter for the
  membership claim.
* `F = A000045` is Mathlib's `Nat.fib` (`F(0) = 0`, `F(1) = 1`), and `k` ranges over all `k ≥ 0`.
* The conjecture: for every row index `n ≥ 1` there is `k` with `F(k)` or `-F(k)` in row `n`.
-/

namespace OMA.S_oeis_a243610

/-- Row `n` (for `n ≥ 1`) of the triangle A243610. -/
def row : ℕ → Finset ℤ
  | 0 => ∅
  | 1 => {1}
  | 2 => {0, 2}
  | 3 => {-1, 4}
  | 4 => {-3, -2, 8}
  | n + 5 => (row (n + 4)).image (fun x => 2 * x) ∪ (row (n + 3)).image (fun x => 1 - 2 * x)

theorem main : ∀ n, 1 ≤ n → ∃ k, (Nat.fib k : ℤ) ∈ row n ∨ -(Nat.fib k : ℤ) ∈ row n := by
  sorry

end OMA.S_oeis_a243610

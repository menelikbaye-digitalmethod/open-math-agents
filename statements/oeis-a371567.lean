import Mathlib

/-!
# A371567: the array A(n,k) = A(n-1,k+1) + (k+1)*Sum_{j=0..k} A(n-1,j), A(0,k) = k+1

Source: https://oeis.org/A371567 (the other side: https://oeis.org/A258173)

Conjecture (Mikhail Kurkov, Oct 27 2024, formula section of A371567):
"Conjecture: A(n,0) = A258173(n+1)."

A258173 is "Sum over all Dyck paths of semilength n of products over all peaks p
of y_p, where y_p is the y-coordinate of peak p" (offset 0).

Conventions and interpretation choices.
* `table n k` is A(n,k) for n >= 0, k >= 0, defined literally by the recurrence in
  the NAME of A371567 (initial row A(0,k) = k+1).
* `a n` is A258173(n). It is NOT a new definition: `walk` and `a` are copied
  unchanged from the merged statement `statements/oeis-a258173.lean`, which states
  the same conjecture as it is recorded in the A258173 entry
  ("a(n) = A371567(n-1,0) for n > 0"). `walk u h b` is the total weight of all
  completions of a Dyck path from height `h` with `u` up-steps still to come,
  `b` telling whether the previous step was an up-step: a down-step taken right
  after an up-step closes a peak at the current height `h + 1` and multiplies the
  weight by it; the path has to end at height 0. So `a n = walk n 0 false` is the
  sum over all Dyck paths of semilength n of the product of the peak heights.
* The statement is the conjecture for every n >= 0, read from the A371567 side.
  No subtraction occurs.

Data checks (all by `#eval`): the first 36 terms of A371567 read by descending
antidiagonals (`table i (d - i)`, d = 0..7, i = 0..d) agree with the 22 DATA terms
and the example array; `a 0 .. a 11` = 1, 1, 3, 12, 58, 321, 1975, 13265, 96073,
743753, 6113769, 53086314 agree with the DATA of A258173; and `a 0 .. a 7` agree
with an independent brute-force sum of the product of peak heights over all
2^(2n) up/down words that are Dyck paths.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a371567

/-- A371567: `table n k = A(n,k)`, by the recurrence in the name of the entry. -/
def table : ℕ → ℕ → ℕ
  | 0, k => k + 1
  | n + 1, k => table n (k + 1) + (k + 1) * ∑ j ∈ Finset.range (k + 1), table n j

/-- Total weight (product of peak heights) of all ways to finish a Dyck path that
is at height `h`, has `u` up-steps left, and whose previous step was an up-step
iff `b`. -/
def walk : ℕ → ℕ → Bool → ℕ
  | 0, 0, _ => 1
  | u + 1, 0, _ => walk u 1 true
  | 0, h + 1, b => (if b then h + 1 else 1) * walk 0 h false
  | u + 1, h + 1, b => walk u (h + 2) true + (if b then h + 1 else 1) * walk (u + 1) h false
termination_by u h _ => 2 * u + h
decreasing_by all_goals omega

/-- A258173: sum over all Dyck paths of semilength `n` of the product of the
heights of the peaks. -/
def a (n : ℕ) : ℕ := walk n 0 false

theorem main : ∀ n : ℕ, table n 0 = a (n + 1) := by
  sorry

end OMA.S_oeis_a371567

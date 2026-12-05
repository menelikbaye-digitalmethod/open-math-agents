import Mathlib

/-!
# A245942: Irregular triangle read by rows of a variation of the Collatz iteration with signature (2,3)

Source: https://oeis.org/A245942
Credit: @trnorga

Row `r` of the triangle (offset 1) is the trajectory of the Collatz-like map of signature (2,3)
starting at `r + 4`, i.e. at `5, 6, 7, ...`, and it is printed up to the point where the halting
value `16` appears. The map is, verbatim from the entry: divide by 2 and add 2 if even, or multiply
by 3 and subtract 5 if odd. This is the OEIS program

  for(n=5, 17, x=n; print1(x, sep); until(x==16, if(x%2, x=x*3-5, x=x/2+2); print1(x, sep)))

with `sep` the term separator; `step` below is exactly its update rule.

The conjecture recorded in the entry is: the trajectory of this Collatz-like iteration arrives at
`16` in a finite number of steps for any initial value `x` with `x > 4`. That is `main`. The bound
`x > 4` is not cosmetic: `step 4 = 4` is a fixed point, and for `x <= 1` the odd branch `3*x - 5`
leaves the natural numbers, so `step` (defined on `Nat`) reproduces the entry's arithmetic exactly
for `x >= 2`.

Remarks from the entry that are not part of `main`:
* The entry's own rows are printed until the halting value recurs, so row 1 is `5, 10, 7, 16`
  while row 12 is `16, 10, 7, 16`: the halting value `16` lies on the 3-cycle
  `16 -> 10 -> 7 -> 16`. Hence `main` is stated with `k = 0` allowed, which is what makes it true
  at `x = 16` and, more generally, states arrival at `16` rather than first arrival.
* For any odd initial value `x > 6` the number of steps equals the number of steps of the Collatz
  trajectory starting at `(x - 3) / 2`; that comparison is not formalized here.
* A second conjecture of the entry (equal row lengths for variations in the same subset of
  parameters) concerns the whole two-parameter family, not this single signature, and is not
  stated here.

The triangle itself cannot be packaged as a total function of `n` without presupposing `main`:
truncating a row requires knowing that the trajectory reaches `16`.
-/

namespace OMA.S_oeis_a245942

/-- The update rule of the Collatz-like iteration of signature (2,3), as in the OEIS program:
divide by 2 and add 2 if even, multiply by 3 and subtract 5 if odd. -/
def step (x : ℕ) : ℕ := if Even x then x / 2 + 2 else 3 * x - 5

/-- Conjecture of OEIS A245942: for every initial value `x > 4` the trajectory of `step` arrives
at `16` in a finite number of steps. -/
theorem main : ∀ x : ℕ, 4 < x → ∃ k : ℕ, step^[k] x = 16 := by
  sorry

end OMA.S_oeis_a245942

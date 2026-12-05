import Mathlib

/-!
# A320487: Double the previous term and delete any digits appearing more than once

Source: https://oeis.org/A320487
Entry by N. J. A. Sloane, Oct 24 2018, following a suggestion from Eric Angelini.

Conjecture (from the entry): "Conjecture: If we start with any nonnegative integer and
repeatedly double and apply the 'delete multiple digits' map m -> A320485(m), we eventually
reach 0 or 1 (see A323835). - N. J. A. Sloane, Feb 03 2019"

Formalization notes.
* `keep n` is the "delete multiple digits" map A320485: keep exactly the decimal digits of n
  that occur once in n, in their original order, and read the result as a number.
  `Nat.digits 10` lists the digits from the least significant one; filtering keeps the order,
  and `Nat.ofDigits` discards the leading zeros of the result, as A320485 does.
  If every digit is erased, A320485 writes -1; here, as in the variant A320486 and in the
  program of A323835, the empty result is read as 0.
* `step m = keep (2 * m)` is one application of "double, then delete multiple digits", and
  the n-th term of A320487 is `step^[n] 1` (checked against the data).
* The conjecture: for every nonnegative integer m some iterate of `step` at m equals 0 or 1.
-/

namespace OMA.S_oeis_a320487

/-- A320485 (with the empty result read as 0): keep only the digits of n appearing once. -/
def keep (n : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 n).filter (fun d => (Nat.digits 10 n).count d = 1))

/-- Double, then delete the multiple digits. -/
def step (m : ℕ) : ℕ := keep (2 * m)

theorem main : ∀ m : ℕ, ∃ k : ℕ, step^[k] m = 0 ∨ step^[k] m = 1 := by
  sorry

end OMA.S_oeis_a320487

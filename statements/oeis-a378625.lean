import Mathlib

/-!
# A378625: The first subsequence starting at the first digit after the decimal point in
the decimal expansion of Pi that is divisible by n.

Source: https://oeis.org/A378625
Credit: @Mingjaam

The source conjectures: for every positive integer n there exists a contiguous
subsequence of the decimal expansion of Pi that is divisible by n.

Reading used here: the decimal expansion of Pi is 3.1415926535... and its digits after
the decimal point are piDigit k = floor(10^k * pi) % 10 for k >= 1 (pi is not a
terminating decimal, so these are its usual digits); a contiguous subsequence is the
integer read off from L >= 1 consecutive digits starting at some position j >= 1, and
"divisible by n" means that integer is 0 modulo n.
-/

namespace OMA.S_oeis_a378625

/-- The k-th digit after the decimal point of pi (k >= 1): pi = 3.1415926535... -/
noncomputable def piDigit (k : ℕ) : ℕ := Nat.floor (10 ^ k * Real.pi) % 10

/-- The integer read off from L consecutive digits of pi starting at position j
(j >= 1, L >= 1), most significant digit first. -/
noncomputable def piBlock (j L : ℕ) : ℕ :=
  (Finset.range L).sum (fun t => piDigit (j + t) * 10 ^ (L - 1 - t))

theorem main : ∀ n : ℕ, 0 < n →
    ∃ j L : ℕ, 0 < j ∧ 0 < L ∧ piBlock j L % n = 0 := by
  sorry

end OMA.S_oeis_a378625

import Mathlib

/-!
# OEIS A086667: greatest k-digit window in the first n digits of Pi

Source: https://oeis.org/A086667
Credit: @max-otc

Conjecture: T(n,k) -> 10^k - 1 as n -> infinity, for each fixed k >= 1.
Here T(n,k) is the greatest number formed by k consecutive decimal digits among
the first n digits of Pi (the digits are 3,1,4,1,5,9,..., with 3 at position 1).
Conventions: offset 1, 1 <= k <= n. A window is read as a number, so leading zeros are allowed
(they never affect the maximum).
The statement is that for each k >= 1 the sequence n -> T(n,k) tends to 10^k - 1 in ℕ,
i.e. it is eventually equal to 10^k - 1.
-/

namespace OMA.S_oeis_a086667

/-- The k-digit number formed by the digits of Pi at positions i+1, ..., i+k
(position 1 is the digit 3), for k ≥ 1. -/
noncomputable def window (i k : ℕ) : ℕ := ⌊Real.pi * 10 ^ (i + k - 1)⌋₊ % 10 ^ k

/-- T n k: the greatest k-digit window among the first n digits of Pi. -/
noncomputable def T (n k : ℕ) : ℕ := (Finset.range (n - k + 1)).sup (fun i => window i k)

theorem main : ∀ k : ℕ, 1 ≤ k →
    Filter.Tendsto (fun n => T n k) Filter.atTop (nhds (10 ^ k - 1)) := by
  sorry

end OMA.S_oeis_a086667

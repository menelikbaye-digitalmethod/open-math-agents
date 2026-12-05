import Mathlib

/-!
# A171884: Lexicographically earliest injective nonnegative sequence a(n) satisfying |a(n+1) - a(n)| = n for all n.

Source: https://oeis.org/A171884
Credit: @sobrien032

The entry records the conjecture as follows.
"A correspondent, Dennis Reichard, conjectures that (i) a(n) <= 3.5*n for all n
and (ii) the sequence covers 2/3 of all natural numbers." — N. J. A. Sloane,
June 30, 2018.

The board also reproduces Jianing Song's October 7, 2022 editorial annotation.
"[(i) is true: the indices of records for a(n)/n are n = 1, 2, 3, 4, 6, 7,
and 2*3^k+2 for k >= 1, with record values 0, 1/2, 1, 1, 3/2, 7/6, 13/7,
and (7*3^k-1)/(2*3^k+2) for k >= 1, so a(n) <= 3.5*n. (ii) needs further
justification: the lower natural density is lim{k->+oo} #{terms <= 7*3^k-2}/(7*3^k-2)
= lim{k->+oo} (4*3^k-1)/(7*3^k-2) = 4/7, and the upper natural density is
lim{k->+oo} #{terms <= 5*3^k-2}/(5*3^k-2) = lim{k->+oo} (4*3^k-1)/(5*3^k-2)
= 4/5. - Jianing Song, Oct 07 2022]"

The OEIS offset is 1. Among infinite injective sequences of nonnegative integers
whose adjacent terms at indices n and n+1 differ by n in absolute value for each
n ≥ 1, A171884 is lexicographically earliest in the usual order on ℕ. The listed
initial values are a(1) = 0 and a(2) = 1. The definition uses Song's explicit
formula in revision 57. For each k ≥ 0, put t = 3^k. For 1 ≤ r ≤ 2t the terms at
2t+2r−1 and 2t+2r are 5t−1−r and 7t−2+r respectively. For n ≥ 3 the unique block
is selected by the floor base-3 logarithm of floor((n−1)/2), as in the entry's
PARI program. The extension to index 0 is unused.

Part (i) clears the denominator 2 in 3.5. In part (ii), coverage is ordinary natural
density of the set of attained values, counting positive integers up to N and
dividing by N in ℝ, as in Song's annotation. The set uses indices n ≥ 1 throughout.

Earlier comments in the entry also discuss Raff's apparent omission pattern and
Hasler's apparent formulas for gap endpoints and signs of first differences.
-/

namespace OMA.S_oeis_a171884

/-- The terms of A171884, indexed from 1. -/
def a (n : ℕ) : ℕ :=
  if n ≤ 2 then n - 1
  else
    let t := 3 ^ Nat.log 3 ((n - 1) / 2)
    let j := n - 2 * t
    if j % 2 = 1 then 5 * t - 1 - (j + 1) / 2
    else 7 * t - 2 + j / 2

/-- The nonnegative integers attained at positive indices. -/
def values : Set ℕ := {m | ∃ n : ℕ, 1 ≤ n ∧ a n = m}

open Classical in
/-- The fraction of positive integers up to the cutoff that are attained. -/
noncomputable def coverage (N : ℕ) : ℝ :=
  ((Finset.Icc 1 N).filter (· ∈ values)).card / (N : ℝ)

/-- Reichard's growth bound and natural density conjecture. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → 2 * a n ≤ 7 * n) ∧
    Filter.Tendsto coverage Filter.atTop (nhds (2 / 3 : ℝ)) := by
  sorry

end OMA.S_oeis_a171884

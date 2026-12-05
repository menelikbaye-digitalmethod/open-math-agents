import Mathlib

/-!
# A243977: a(n) is the largest run of identical digits that n^k can end with for some k, or 0 if there is no limit to such runs.

Source: https://oeis.org/A243977
Credit: @sobrien032

Definition (Derek Orr, 2014; OEIS offset 2,1). The first term is a(2) = 3.
The second offset records that the first term already exceeds 1. The base is
the argument n itself, with n ≥ 2 in the sequence. The example's a(1) labels
the first listed term, which is about powers of 2.

Use ordinary base-10 digits without leading zero padding. A positive-length
suffix of n^k may consist of any digit from 0 through 9. Require k ≥ 1, as in
the PARI suffix search. Allowing k = 0 would add only the length 1, which already
occurs for each base n ≥ 2. For m ≥ 1 the power must be at least 10^(m-1),
and its remainder modulo 10^m must be the m-digit repeated block, interpreted
numerically even when the block is all zeros.

Take the largest attainable length when the lengths are bounded. The set is
nonempty on the sequence domain because k = 1 gives a suffix of length 1.
The entry encodes unbounded lengths by a(n) = 0, the value of the natural
supremum for an unbounded set.

Conjecture:
"a(53), a(71) and a(77) are conjectured to be infinite. See A244187."
Each base has its own set of attainable lengths.
The separate comment a(54) > 30 or a(54) = 0 is outside this conjecture.
-/

namespace OMA.S_oeis_a243977

/-- The value of a block of `m` ones in decimal. -/
def repunit : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 + 10 * repunit m

/-- Some positive power of `n` has a decimal suffix consisting of `m` copies of one digit. -/
def HasRun (n m : ℕ) : Prop :=
  0 < m ∧ ∃ k d : ℕ, 0 < k ∧ d < 10 ∧ 10 ^ (m - 1) ≤ n ^ k ∧
    n ^ k % 10 ^ m = d * repunit m

/-- A243977 on its domain `n ≥ 2`, with 0 representing unbounded suffix lengths. -/
noncomputable def a (n : ℕ) : ℕ := sSup {m | HasRun n m}

/-- Each of the three bases has attainable suffix lengths with no upper bound. -/
theorem main : a 53 = 0 ∧ a 71 = 0 ∧ a 77 = 0 := by
  sorry

end OMA.S_oeis_a243977

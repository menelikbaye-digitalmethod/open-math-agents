import OMAStatements.S_oeis_a202940
import Mathlib

/-! # Reduction oeis-a202940.R1 - cubes with few distinct digits, verified vs tail

The conjecture: every positive `n`, not a multiple of `10`, whose cube has at
most three distinct decimal digits is either a listed exceptional term or of
the form `10^k + 1`. The statement's own controls certify the terms below
`3 * 10^6`. Split there:

* `H1` : `0 < n ≤ 3000000`, discharged by the finite verification recorded in
  the entry (the terms in this range are exactly the listed exceptions plus
  `1, 2, 11, 101, 1001, 10001, 100001, 1000001`, all covered by the
  conclusion: `2 = 10^0 + 1`, `11 = 10^1 + 1`, `101 = 10^2 + 1`, and so on).
* `H2` : `n > 3000000`, the open tail: no more terms other than `10^k + 1`. -/

namespace OMA.R_oeis_a202940_R1

/-- Verified range: below `3 * 10^6` every term is listed or a `10^k + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 3000000 → ¬ 10 ∣ n →
    (Nat.digits 10 (n ^ 3)).toFinset.card ≤ 3 →
    n ∈ ({1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 36, 62, 92, 173, 192, 211, 888, 3543,
          110011, 146796} : Finset ℕ) ∨ ∃ k : ℕ, n = 10 ^ k + 1

/-- Tail: above `3 * 10^6` the only terms are the `10^k + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000000 < n → ¬ 10 ∣ n →
    (Nat.digits 10 (n ^ 3)).toFinset.card ≤ 3 →
    n ∈ ({1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 36, 62, 92, 173, 192, 211, 888, 3543,
          110011, 146796} : Finset ℕ) ∨ ∃ k : ℕ, n = 10 ^ k + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a202940.main := by
  intro h1 h2 n hn h10 hcard
  rcases Nat.lt_or_ge n 3000001 with hb | hb
  · exact h1 n hn (by omega) h10 hcard
  · exact h2 n (by omega) h10 hcard

end OMA.R_oeis_a202940_R1

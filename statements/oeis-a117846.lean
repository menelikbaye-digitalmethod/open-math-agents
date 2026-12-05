import Mathlib
/-
# A117846: eventual arithmetic progressions from b(k+1) = b(k) + b(k) mod k

Source: https://oeis.org/A117846

For `n >= 1` set `b(1) = 2n - 1` and
`b(k + 1) = b(k) + b(k) mod k`, where `b(k) mod k` is the least
nonnegative residue.  The entry defines `a(n)` to be the common
difference of `b` once it becomes an arithmetic progression, or `0`
when no such common difference exists, and records the conjecture that
`a(n)` is never `0`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize that conjecture: every such sequence is eventually an
arithmetic progression.  We reproduced all 68 terms of the b-file
exactly and found no exception for `n` up to `1000`.  The body remains
`sorry` pending human review.
-/
namespace OMA.S_oeis_a117846

def seqB (n : ℕ) : ℕ → ℕ
  | 0 => 2 * n - 1
  | k + 1 =>
      let b := seqB n k
      b + b % (k + 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ m d : ℕ,
      ∀ k : ℕ, m ≤ k → seqB n (k + 1) = seqB n k + d := by
  sorry

end OMA.S_oeis_a117846

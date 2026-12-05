import Mathlib

namespace OMA.S_oeis_a364166

/-- A002375 counts unordered representations of `2 * k` as a sum of
two odd primes. The smaller prime may equal the larger one. -/
def goldbachCount (k : ℕ) : ℕ :=
  ((Finset.Icc 3 k).filter (fun p => p.Prime ∧ (2 * k - p).Prime)).card

/-- The existence question in the comments to A364166. Two successive
indices in A364166 correspond to three equal A002375 values.
Source: https://oeis.org/A364166 -/
theorem main :
    ∃ k : ℕ, 11 < k ∧ goldbachCount k = goldbachCount (k + 1) ∧
      goldbachCount (k + 1) = goldbachCount (k + 2) := by
  sorry

end OMA.S_oeis_a364166

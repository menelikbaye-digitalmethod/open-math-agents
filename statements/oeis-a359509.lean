import Mathlib

/-!
# Counting zero-XOR subsets at the first possible endpoint

Sources: https://oeis.org/A359509, https://oeis.org/A359506,
https://oeis.org/A359507, https://oeis.org/A359508, https://oeis.org/A000295.
-/
namespace OMA.S_oeis_a359509

/-- Number of subsets of the consecutive integers from `a` through
`a+l-1` with bitwise XOR equal to `x`. Either omit or take the last
integer; including it toggles its bits in the remaining target. -/
def ways (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x = 0 then 1 else 0
  | l+1, x => ways a l x + ways a l (x ^^^ (a+l))

/-- After fixing the first element n, the remaining subset must have XOR n.
The first count excludes any solution through n+2^k. The positive second
count gives exactly all solutions through n+2^k+1, so that is the least
endpoint A359506(n) and k is A359508(n). The Eulerian number A000295(k)
for one descent is 2^k-k-1 (also zero at k=0). -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ,
    ways (n+1) (2^k) n = 0 ∧ ways (n+1) (2^k+1) n = 2^(2^k-k-1) := by
  sorry

end OMA.S_oeis_a359509

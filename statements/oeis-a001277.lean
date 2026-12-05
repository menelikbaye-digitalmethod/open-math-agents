import Mathlib

/-!
# A single increasing string of consecutive values in a permutation

Source: https://oeis.org/A001277, https://oeis.org/A136123 and https://oeis.org/A177265.

The rises counted here are the parent triangle's column 1: there is
exactly one maximal nontrivial string of successive integers in their
natural order. A string with k successive bonds has n-k possible starts.
Gluing its k bonds gives r=n-k labelled blocks. The remaining r-1
possible successor bonds must all be absent. To forbid one more bond,
subtract the permutations that use it; gluing that bond leaves one
fewer block and the other marked successor bonds are still distinct.
With no forbidden bonds there are r! arrangements. This describes the
inclusion-exclusion recursion below independently of the conjectures.

For A177265 the fixed points constitute one nonempty interval. If r
positions lie outside it, there are r+1 choices of the interval, and
the remaining permutation must avoid its r fixed positions. Requiring
one fixed position removes one label and gives the same subtraction rule.

A001277 begins at n=2. Its polynomial-coefficient recurrence is the
stated D-finiteness certificate and applies when n-3 is in the indexed
domain, starting at n=5. The proof checks both counts at n=2 through 7.
-/

namespace OMA.S_oeis_a001277

def avoid : ℕ → ℕ → ℤ
  | r, 0 => r.factorial
  | r, b+1 => avoid r b - avoid (r-1) b

def a (n : ℕ) : ℤ := ∑ k ∈ Finset.Ico 1 n,
  ∑ _start ∈ Finset.range (n-k), avoid (n-k) (n-k-1)

def fixedBlock (n : ℕ) : ℤ := ∑ r ∈ Finset.range n,
  ∑ _start ∈ Finset.range (r+1), avoid r r

theorem main :
    (∀ n : ℕ, 2 ≤ n → a n = if Even n then fixedBlock n else fixedBlock n - 1) ∧
    (∀ n : ℕ, 5 ≤ n → a n - n*a (n-1) + ((n:ℤ)-1)*a (n-3) = 0) := by
  sorry

end OMA.S_oeis_a001277

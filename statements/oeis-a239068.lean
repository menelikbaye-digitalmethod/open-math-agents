import Mathlib

/-!
# Explicit ideal non-symmetric multigrades (OEIS A239068)

Source: https://oeis.org/A239068
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

The sequence records small ideal non-symmetric solutions of the Prouhet--Tarry--Escott problem.
Its rows for degrees `2` through `7` give equal power sums for two lists of length one more than
the degree. The row entries are positive and nondecreasing in the source.

Formalized: all six displayed ideal multigrade rows for degrees `2` through `7`, together with an
explicit unequal pair sum witnessing non-symmetry for each row. For odd size this is a cross-pair
sum; for even size it is a pair sum inside the first list. NOT formalized: minimality of the rows,
nondecreasing order, or the open question of whether the degree `5`, `6`, and `7` rows are smallest.
-/

namespace OMA.S_oeis_a239068

/-- Sum of the `k`-th powers of a list of natural numbers. -/
def powsum (xs : List ℕ) (k : ℕ) : ℕ := (xs.map fun x => x ^ k).sum

/-- The displayed rows for degrees `2` through `7` are ideal non-symmetric multigrades. -/
theorem main :
    (∀ k ∈ Finset.Icc 1 2, powsum [1, 6, 9] k = powsum [3, 3, 10] k) ∧
    1 + 10 ≠ 6 + 3 ∧
    (∀ k ∈ Finset.Icc 1 3, powsum [1, 10, 12, 23] k = powsum [3, 5, 16, 22] k) ∧
    1 + 23 ≠ 10 + 12 ∧
    (∀ k ∈ Finset.Icc 1 4, powsum [1, 7, 17, 26, 30] k = powsum [2, 5, 21, 22, 31] k) ∧
    1 + 31 ≠ 7 + 22 ∧
    (∀ k ∈ Finset.Icc 1 5, powsum [1, 10, 18, 35, 37, 47] k = powsum [2, 7, 25, 26, 43, 45] k) ∧
    1 + 47 ≠ 10 + 37 ∧
    (∀ k ∈ Finset.Icc 1 6, powsum [1, 19, 20, 51, 57, 80, 82] k = powsum [2, 12, 31, 40, 69, 71, 85] k) ∧
    1 + 85 ≠ 19 + 71 ∧
    (∀ k ∈ Finset.Icc 1 7, powsum [1, 8, 24, 51, 54, 82, 83, 97] k = powsum [2, 6, 27, 43, 64, 73, 89, 96] k) ∧
    1 + 97 ≠ 8 + 83 := by
  sorry

end OMA.S_oeis_a239068

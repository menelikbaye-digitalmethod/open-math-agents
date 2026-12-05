import Mathlib

/-!
# A357409: a(n) is the maximum number of positive numbers in a set of n consecutive positive or negative odd numbers such that the number of pairs that add to a power of 2 is maximal

Source: https://oeis.org/A357409
Credit: @timlantin

The entry (Thomas Scheuerle, Sep 26 2022; offset 1) defines `a(n)` as in the title, and its
comment section fixes the meaning of a pair: `we check the sums for all possible pairs between
two distinct members of a set of consecutive odd numbers, we count as valid results of the form
2^m`. Its formula section has the line

  Conjecture: a(n) = A274089(n) + 2^t - 1, where t is the number of solutions k > 0 to the
  inequality n >= 2^(2*(k+1) + 1) - 2^(k+1) - 1. For n < 27, (2^t - 1) is 0, it is 1 for
  27 <= n < 119, and it is 3 for 119 <= n < 495.

The first sentence is the conjecture stated here, for every `n >= 1` (the offset of both
entries). The second sentence only evaluates `2^t - 1` on three ranges of `n`; it follows from
the definition of `t` and is not a separate claim.

Reading of the definition. A set of `n` consecutive odd numbers is `{s, s+2, ..., s+2(n-1)}`
with `s` an odd integer of either sign. Among all such sets (all odd `s`), those whose number of
pairs summing to a power of 2 is the largest possible are the optimal ones, and `a(n)` is the
largest number of positive members of an optimal set. This is what the MATLAB program of the
entry computes (it scans the windows from the all-positive one downwards and keeps the first
one that reaches the maximum), and it agrees with the example `a(5) = 4`, where `{-1,1,3,5,7}`
(five pairs, four positive members) beats `{1,3,5,7,9}` (four pairs).

A274089 (N. J. A. Sloane; offset 1) is `Numbers repeated except that powers of 2 only appear
once`: 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, ...

The term `2^t - 1` is a natural-number subtraction; nothing is lost, since `2^t >= 1`.
-/

namespace OMA.S_oeis_a357409

/-- The number of pairs of distinct members of `{s, s+2, ..., s+2(n-1)}` whose sum is a power
of 2 (`2^m` with `m` a natural number). The members are indexed by `i < n`, and a pair is a pair
of indices `i < j`. -/
noncomputable def pairCount (s : ℤ) (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < n ∧
    ∃ m : ℕ, (s + 2 * (p.1 : ℤ)) + (s + 2 * (p.2 : ℤ)) = 2 ^ m}

/-- The number of positive members of `{s, s+2, ..., s+2(n-1)}`. -/
noncomputable def posCount (s : ℤ) (n : ℕ) : ℕ :=
  Set.ncard {i : ℕ | i < n ∧ 0 < s + 2 * (i : ℤ)}

/-- A357409: the largest number of positive members of a set of `n` consecutive odd numbers
whose number of pairs summing to a power of 2 is maximal among all sets of `n` consecutive odd
numbers. (The set of candidate values is nonempty and bounded by `n`, so the supremum is a
maximum.) -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ s : ℤ, Odd s ∧ (∀ s' : ℤ, Odd s' → pairCount s' n ≤ pairCount s n) ∧
    posCount s n = c}

open scoped Classical in
/-- How many times `j` appears in A274089: once if it is a power of 2, twice otherwise. -/
noncomputable def mult (j : ℕ) : ℕ :=
  if ∃ k : ℕ, j = 2 ^ k then 1 else 2

/-- A274089, offset 1: the sequence 1, 2, 3, 3, 4, 5, 5, ... in which every positive integer
appears twice, except the powers of 2, which appear once. Its `n`-th term is the least `m` such
that the copies of `1, ..., m` are at least `n` terms. -/
noncomputable def A274089 (n : ℕ) : ℕ :=
  sInf {m : ℕ | n ≤ ∑ j ∈ Finset.Icc 1 m, mult j}

/-- The number of solutions `k > 0` of `n >= 2^(2*(k+1) + 1) - 2^(k+1) - 1`. -/
noncomputable def t (n : ℕ) : ℕ :=
  Set.ncard {k : ℕ | 0 < k ∧ (2 : ℤ) ^ (2 * (k + 1) + 1) - 2 ^ (k + 1) - 1 ≤ (n : ℤ)}

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A274089 n + 2 ^ t n - 1 := by
  sorry

end OMA.S_oeis_a357409

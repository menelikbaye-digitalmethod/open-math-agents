import Mathlib

/-!
# OEIS A300059: numbers k such that k and k+1 are terms of A279767

Source: https://oeis.org/A300059
Credit: Sudharsan Rajendiran

A279767 lists the numbers `m ≥ 1` such that `m` and `m + 2` have the same prime signature, and
A300059 lists the numbers `k` such that both `k` and `k + 1` are in A279767
(17, 54, 247, 339, 347, ...). Torlach Rush conjectured (Feb 2018): if a run of consecutive terms of
A300059 that are also consecutive numbers of length `m` exists, then there also exists a run of
length `m + 1`.

Conventions: the prime signature of `n` is the multiset of exponents in its prime factorization
(equality of multisets is equality of the sorted exponent lists). A run of length `m` of consecutive
terms that are consecutive numbers is `m` consecutive integers `k, k+1, ..., k+m-1` (with `k ≥ 1`)
that all belong to A300059; consecutive integers in an increasing sequence are automatically
consecutive terms. We state the claim for every `m ≥ 1`.
-/

namespace OMA.S_oeis_a300059

/-- The prime signature of `n`: the multiset of exponents of its prime factorization. -/
def sig (n : ℕ) : Multiset ℕ := n.primeFactors.val.map fun p => n.factorization p

/-- Membership in A279767: `m ≥ 1` and `m`, `m + 2` have the same prime signature. -/
def InA279767 (m : ℕ) : Prop := 1 ≤ m ∧ sig m = sig (m + 2)

/-- Membership in A300059: `k` and `k + 1` are both in A279767. -/
def InA300059 (k : ℕ) : Prop := InA279767 k ∧ InA279767 (k + 1)

/-- There is a run of `m` consecutive numbers in A300059. -/
def HasRun (m : ℕ) : Prop := ∃ k : ℕ, ∀ i : ℕ, i < m → InA300059 (k + i)

theorem main : ∀ m : ℕ, 1 ≤ m → HasRun m → HasRun (m + 1) := by
  sorry

end OMA.S_oeis_a300059
